//! Shared CPU test fixtures.

use burn::prelude::*;
use burn::tensor::TensorData;
use std::num::NonZeroU32;

use helena::{
    ClipDuration, Conditioning, GenerationParams, GlobalLatent, GuidanceScale, SampleRate, Seed,
    SeedPolicy, Temperature, TemporalLatent, TimeBase,
};

#[cfg(not(target_family = "wasm"))]
pub(crate) fn with_f32_i8_device(test: impl FnOnce(Device)) {
    with_ndarray_i8(burn::tensor::IntDType::I8, test);
}

#[cfg(not(target_family = "wasm"))]
pub(crate) fn with_native_i8_device(test: impl FnOnce(Device)) {
    with_ndarray_i8(burn::tensor::IntDType::I64, test);
}

/// Burn fixes device defaults process-wide on first use.
#[cfg(not(target_family = "wasm"))]
fn with_ndarray_i8(dispatch_int: burn::tensor::IntDType, test: impl FnOnce(Device)) {
    use burn::tensor::{FloatDType, IntDType};

    with_fresh_device(|mut device| {
        device.configure((FloatDType::F32, dispatch_int)).unwrap();
        // Dispatch and the native backend keep separate device settings.
        #[allow(deprecated)] // Exercise the same NdArray runtime as cpu_device().
        burn::backend::set_default_dtypes::<burn::backend::NdArray>(
            &burn::backend::NdArrayDevice::Cpu,
            FloatDType::F32,
            IntDType::I8,
            device.settings().bool_dtype,
        )
        .unwrap();
        assert_eq!(
            Tensor::<1, Int>::zeros([1], &device).dtype(),
            burn::tensor::DType::from(dispatch_int)
        );
        assert_eq!(
            Tensor::<1>::zeros([1], &device).dtype(),
            burn::tensor::DType::F32
        );
        test(device);
    });
}

#[cfg(not(target_family = "wasm"))]
pub(crate) fn with_fresh_device(test: impl FnOnce(Device)) {
    const CHILD: &str = "HELENA_MODEL_DEVICE_TEST";
    let thread = std::thread::current();
    let name = thread.name().unwrap();
    if std::env::var(CHILD).as_deref() == Ok(name) {
        test(crate::cpu_device());
        return;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", name])
        .env(CHILD, name)
        .output()
        .unwrap();
    assert!(
        output.status.success() && String::from_utf8_lossy(&output.stdout).contains("1 passed"),
        "{output:?}"
    );
}

pub(crate) struct WiderWeights;

impl burn::module::ModuleMapper for WiderWeights {
    fn map_float<const D: usize>(
        &mut self,
        p: burn::module::Param<Tensor<D>>,
    ) -> burn::module::Param<Tensor<D>> {
        p.map(|t| t.cast(burn::tensor::DType::F64))
    }
}

/// A deterministic, non-trivial multichannel signal `[batch, channels, time]`.
pub fn signal(batch: usize, channels: usize, time: usize) -> Tensor<3> {
    let data: Vec<f32> = (0..batch * channels * time)
        .map(|i| ((i as f32) * 0.37).sin())
        .collect();
    Tensor::<3>::from_data(
        TensorData::new(data, [batch, channels, time]),
        &crate::cpu_device(),
    )
}

/// Maximum absolute elementwise difference between two rank-3 tensors.
pub fn max_abs_diff(a: Tensor<3>, b: Tensor<3>) -> f32 {
    (a - b).abs().max().into_scalar::<f32>()
}

/// A latent clock at 48 kHz with the given stride (frames tick at `48000/stride`).
pub fn time_base(stride: u32) -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(stride).unwrap(),
    )
}

/// A clock whose frames-per-second equals `hz` at 48 kHz (so `frame_count`
/// arithmetic matches the old `latent_hz` tests). `48000 / stride == hz`.
pub fn time_base_hz(hz: u32) -> TimeBase {
    assert!(48_000 % hz == 0, "test latent rate must divide 48 kHz");
    time_base(48_000 / hz)
}

/// A single-item `z_global` conditioning bundle from a row of values.
pub fn conditioning(values: impl Into<Vec<f32>>) -> Conditioning {
    let values = values.into();
    let dim = values.len();
    let global = GlobalLatent::new(helena::Tensor::new([1, dim], values).unwrap()).unwrap();
    Conditioning::new().with_global(global)
}

/// A conditioning bundle carrying only a `[steps, dim]` temporal sequence (no
/// clip-level slot) — for the cond_dim==0 / cross-attention paths.
pub fn temporal_conditioning(steps: usize, dim: usize) -> Conditioning {
    let features = helena::Tensor::new([steps, dim], vec![0.1_f32; steps * dim]).unwrap();
    Conditioning::new().with_temporal(TemporalLatent::new(features).unwrap())
}

/// Deterministic (replayable, neutral-guidance) params for `duration` seconds.
pub fn deterministic(duration: f32) -> GenerationParams {
    GenerationParams::deterministic(ClipDuration::new(duration).unwrap())
}

/// Seeded stochastic params: `seed` and `temperature`, at neutral guidance.
pub fn seeded(duration: f32, seed: u64, temperature: f32) -> GenerationParams {
    GenerationParams {
        duration: ClipDuration::new(duration).unwrap(),
        seed: SeedPolicy::Seeded {
            seed: Seed(seed),
            temperature: Temperature::new(temperature).unwrap(),
        },
        guidance: GuidanceScale::NEUTRAL,
    }
}

/// OS-entropy stochastic params at neutral guidance.
pub fn entropy(duration: f32, temperature: f32) -> GenerationParams {
    GenerationParams {
        duration: ClipDuration::new(duration).unwrap(),
        seed: SeedPolicy::Entropy {
            temperature: Temperature::new(temperature).unwrap(),
        },
        guidance: GuidanceScale::NEUTRAL,
    }
}

/// Seeded params at a chosen guidance scale (the CFG-mixing tests' knob).
pub fn seeded_guided(
    duration: f32,
    seed: u64,
    temperature: f32,
    guidance: f32,
) -> GenerationParams {
    GenerationParams {
        duration: ClipDuration::new(duration).unwrap(),
        seed: SeedPolicy::Seeded {
            seed: Seed(seed),
            temperature: Temperature::new(temperature).unwrap(),
        },
        guidance: GuidanceScale::new(guidance).unwrap(),
    }
}
