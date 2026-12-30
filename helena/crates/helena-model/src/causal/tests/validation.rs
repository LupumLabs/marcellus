use super::*;

#[test]
fn rejects_zero_channels() {
    assert!(CausalConv1dConfig::new(0, 4, 3).validate().is_err());
    assert!(CausalConv1dConfig::new(4, 0, 3).validate().is_err());
}

#[test]
fn rejects_zero_kernel_or_dilation() {
    assert!(CausalConv1dConfig::new(4, 4, 0).validate().is_err());
    assert!(
        CausalConv1dConfig::new(4, 4, 3)
            .with_dilation(0)
            .validate()
            .is_err()
    );
}

#[test]
fn rejects_over_cap_kernel_and_dilation() {
    assert!(
        CausalConv1dConfig::new(4, 4, MAX_KERNEL + 1)
            .validate()
            .is_err()
    );
    assert!(
        CausalConv1dConfig::new(4, 4, 3)
            .with_dilation(MAX_DILATION + 1)
            .validate()
            .is_err()
    );
}

#[test]
fn accepts_pointwise_and_dilated() {
    assert!(CausalConv1dConfig::new(4, 8, 1).validate().is_ok());
    assert!(
        CausalConv1dConfig::new(4, 8, 3)
            .with_dilation(4)
            .validate()
            .is_ok()
    );
}

#[test]
fn left_context_is_kernel_minus_one_times_dilation() {
    assert_eq!(CausalConv1dConfig::new(2, 2, 1).left_context(), 0);
    assert_eq!(
        CausalConv1dConfig::new(2, 2, 5)
            .with_dilation(3)
            .left_context(),
        12
    );
}

#[test]
fn rejects_zero_or_over_cap_stride() {
    assert!(
        CausalConv1dConfig::new(4, 4, 3)
            .with_stride(0)
            .validate()
            .is_err()
    );
    assert!(
        CausalConv1dConfig::new(4, 4, 3)
            .with_stride(MAX_STRIDE + 1)
            .validate()
            .is_err()
    );
}

#[test]
fn accepts_strided_downsampling() {
    assert!(
        CausalConv1dConfig::new(4, 8, 3)
            .with_stride(2)
            .validate()
            .is_ok()
    );
}

#[test]
fn up_conv_rejects_degenerate_configs() {
    assert!(CausalConvUp1dConfig::new(0, 4, 3, 2).validate().is_err());
    assert!(CausalConvUp1dConfig::new(4, 0, 3, 2).validate().is_err());
    assert!(CausalConvUp1dConfig::new(4, 4, 0, 2).validate().is_err());
    assert!(CausalConvUp1dConfig::new(4, 4, 3, 0).validate().is_err());
    assert!(
        CausalConvUp1dConfig::new(4, 4, 3, MAX_STRIDE + 1)
            .validate()
            .is_err()
    );
}

#[test]
fn up_conv_rejects_fanned_out_width_over_cap() {
    // channels_out within the cap, but channels_out * stride exceeds it: the
    // inner fanned-out convolution would breach the channel ceiling.
    assert!(
        CausalConvUp1dConfig::new(8, MAX_CHANNELS, 3, 2)
            .validate()
            .is_err()
    );
}

#[test]
fn up_conv_accepts_valid() {
    assert!(CausalConvUp1dConfig::new(8, 16, 3, 2).validate().is_ok());
    assert!(
        CausalConvUp1dConfig::new(8, 16, 4, 4)
            .with_dilation(2)
            .validate()
            .is_ok()
    );
}

#[test]
fn causal_parameter_admission_covers_precision_gain_and_fanout() {
    use burn::tensor::FloatDType::{F32, F64};

    // Raw Burn weights stay lazy even if admission regresses. Never inspect the module.
    let width = 16_384;
    let huge = CausalConv1dConfig::new(width, width, 256)
        .with_weight_normalization(CausalWeightNormalization::None);
    huge.validate().unwrap();
    assert!(matches!(
        huge.try_init(&crate::cpu_device()),
        Err(helena::Error::Validation(msg)) if msg.contains("weight capacity")
    ));

    let up = CausalConvUp1dConfig::new(width, width / 8, 8, 8);
    let inner = up.inner_config().unwrap();
    assert!(inner.validate_initialization(F32).is_err());

    // Exactly 4 GiB of raw kernel, before a bias or gain vector.
    for (dtype, taps) in [(F32, 4), (F64, 2)] {
        let exact = CausalConv1dConfig::new(width, width, taps).with_bias(false);
        assert_eq!(
            exact.validate_initialization(dtype).is_ok(),
            usize::BITS == 64
        );
        let biased = exact.clone().with_bias(true);
        let normalized =
            exact.with_weight_normalization(CausalWeightNormalization::PerOutputChannel);
        assert!(biased.validate_initialization(dtype).is_err());
        assert!(normalized.validate_initialization(dtype).is_err());
    }
}

#[cfg(all(target_pointer_width = "64", not(target_family = "wasm")))]
mod precision {
    use super::*;
    use crate::{
        CausalResBlockConfig, CausalResidualDecoderConfig, CausalResidualDecoderStageConfig,
        ResidualMaximumAmplitude,
    };
    use burn::tensor::{DeviceError, FloatDType};

    fn raw(taps: usize) -> CausalConv1dConfig {
        CausalConv1dConfig::new(16_384, 16_384, taps).with_bias(false)
    }

    #[test]
    fn lazy_causal_weights_pin_admitted_precision() {
        crate::testutil::with_fresh_device(|mut device| {
            // Three GiB at F32, six at F64. Never inspect the lazy module.
            let _conv = raw(3).try_init(&device).unwrap();
            assert!(matches!(
                device.configure(FloatDType::F64),
                Err(DeviceError::AlreadyInitialized { .. })
            ));
        });
    }

    #[test]
    fn causal_admission_rechecks_precision_before_initialization() {
        crate::testutil::with_fresh_device(|mut device| {
            let block = CausalResBlockConfig::new(16_384).with_bias(false);
            let decoder = CausalResidualDecoderConfig::new(
                2,
                vec![CausalResidualDecoderStageConfig::new(8192, 2)],
                1,
                2,
                ResidualMaximumAmplitude::new(0.5).unwrap(),
            )
            .with_base_channels(8192)
            .with_kernel_size(2)
            .with_stage_dilations(vec![1, 2, 4]);

            assert!(raw(0).try_init(&device).is_err());
            assert!(raw(5).try_init(&device).is_err());
            assert!(block.clone().with_kernel_size(4).try_init(&device).is_err());
            assert!(decoder.try_init(&device).is_err());

            // Reproduce configure winning between the preflight and commit.
            let admission = raw(3)
                .validate_initialization(device.settings().float_dtype)
                .unwrap();
            device.configure(FloatDType::F64).unwrap();
            assert!(admission.commit(&device).is_err());
            assert!(raw(3).try_init(&device).is_err());
            assert!(raw(2).try_init(&device).is_ok());

            // Each child fits at F64, but the combined parameters do not.
            assert!(block.with_kernel_size(2).try_init(&device).is_err());
            let decoder = decoder.with_stage_dilations(vec![1]);
            assert!(decoder.try_init(&device).is_err());
        });
    }
}

mod normalization {
    use super::*;
    use burn::module::{ModuleMapper, Param};
    use burn::tensor::{DType, FloatDType};

    fn normalized() -> CausalConv1dConfig {
        CausalConv1dConfig::new(1, 1, 3)
            .with_weight_normalization(CausalWeightNormalization::PerOutputChannel)
    }

    fn rejects_floor<T>(result: helena::Result<T>) {
        assert!(
            matches!(result, Err(helena::Error::Validation(e)) if e.contains("normalization floor"))
        );
    }

    #[test]
    fn normalized_initialization_requires_a_normal_floor() {
        for dtype in [FloatDType::F16, FloatDType::Flex32] {
            rejects_floor(normalized().validate_initialization(dtype));
            assert!(
                CausalConv1dConfig::new(1, 1, 3)
                    .validate_initialization(dtype)
                    .is_ok()
            );
        }
        for dtype in [FloatDType::BF16, FloatDType::F32, FloatDType::F64] {
            assert!(normalized().validate_initialization(dtype).is_ok());
        }
    }

    #[cfg(not(target_family = "wasm"))]
    #[test]
    fn normalized_admission_rechecks_committed_precision() {
        crate::testutil::with_fresh_device(|mut device| {
            let admission = normalized()
                .validate_initialization(FloatDType::F32)
                .unwrap();
            device.configure(FloatDType::Flex32).unwrap();
            rejects_floor(admission.commit(&device));
            rejects_floor(normalized().try_init(&device));
        });
    }

    #[test]
    fn normalized_stack_preflights_subpixel_precision() {
        let device = crate::cpu_device();
        let up = seeded_weight_norm_up_conv(1, 1, 3, 2, 1);
        let stack = CausalStack::new(vec![StackLayer::Up(up)]);
        for dtype in [DType::F16, DType::Flex32] {
            rejects_floor(stack.validate_placement(&device, dtype));
        }
        stack.validate_placement(&device, DType::F32).unwrap();
    }

    struct Fill<'a>(&'a Device, DType, f32);

    impl ModuleMapper for Fill<'_> {
        fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
            p.map(|t| Tensor::full(t.dims(), self.2, (self.0, self.1)))
        }
    }

    #[test]
    fn mapped_zero_channels_stay_finite() {
        let device = crate::cpu_device();
        for dtype in [DType::F32, DType::F64] {
            let conv = normalized()
                .try_init(&device)
                .unwrap()
                .map(&mut Fill(&device, dtype, 0.0));
            let input = Tensor::ones([1, 1, 4], (&device, dtype));
            let mut cache = conv.empty_cache(1, &device);
            for output in [
                conv.forward(input.clone()).unwrap(),
                conv.forward_streaming(&mut cache, input).unwrap(),
            ] {
                assert_eq!(output.dtype(), dtype);
                assert_eq!(output.abs().max().into_scalar::<f64>(), 0.0);
            }
        }
    }

    #[cfg(feature = "wgpu")]
    #[test]
    #[ignore = "requires an F16-capable Metal GPU"]
    fn metal_mapped_f16_normalization_rejects_before_cache_update() {
        let mut gpu = crate::metal_device().unwrap();
        gpu.configure(FloatDType::F16).unwrap();
        rejects_floor(normalized().try_init(&gpu));
        let raw = CausalConv1dConfig::new(1, 1, 3)
            .with_bias(false)
            .try_init(&gpu)
            .unwrap()
            .map(&mut Fill(&gpu, DType::F16, 1.0));
        let mut zeros = Fill(&gpu, DType::F16, 0.0);
        let conv = normalized()
            .try_init(&crate::cpu_device())
            .unwrap()
            .map(&mut zeros);
        let up = seeded_weight_norm_up_conv(1, 1, 3, 2, 1).map(&mut zeros);
        let mut cache = conv.empty_cache(1, &gpu);
        let x = Tensor::ones([1, 1, 4], &gpu);
        rejects_floor(conv.forward(x.clone()));
        rejects_floor(conv.forward_streaming(&mut cache, x.clone()));
        rejects_floor(up.forward(x.clone()));
        rejects_floor(up.forward_streaming(&mut cache, x.clone()));
        // A raw unit kernel sees any history the rejected blocks left behind.
        let retry = raw.forward_streaming(&mut cache, x.zeros_like()).unwrap();
        assert_eq!(retry.cast(DType::F32).abs().max().into_scalar::<f32>(), 0.0);
        let stack = CausalStack::new(vec![StackLayer::Conv(raw), StackLayer::Up(up)]);
        let mut cache = stack.empty_cache(1, &gpu);
        rejects_floor(stack.forward(x.clone()));
        rejects_floor(stack.forward_streaming(&mut cache, x));
    }
}
