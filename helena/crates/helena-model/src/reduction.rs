use burn::tensor::{Device, IntDType, Tensor};

pub(crate) fn device_max_int_index(device: &Device) -> usize {
    max_index(device.settings().int_dtype)
}

pub(crate) fn native_index_dtype(_device: &Device) -> Option<IntDType> {
    #[cfg(feature = "ndarray")]
    if _device == &crate::cpu_device() {
        #[allow(deprecated)] // Match the native backend selected by cpu_device().
        let native = burn::backend::get_or_init_device_settings::<burn::backend::NdArray>(
            &burn::backend::NdArrayDevice::Cpu,
        );
        return Some(native.int_dtype);
    }
    None
}

// Dispatch controls explicit tensors. Native argmax indices saved for backward
// can be narrower, so an unknown backend must fit the smallest signed index.
pub(crate) fn reduction_max_int_index(native: Option<IntDType>) -> usize {
    max_index(native.unwrap_or(IntDType::I8))
}

fn max_index(dtype: IntDType) -> usize {
    match dtype {
        IntDType::I8 => i8::MAX as usize,
        IntDType::I16 => i16::MAX as usize,
        IntDType::I32 => i32::MAX as usize,
        IntDType::U8 => u8::MAX as usize,
        IntDType::U16 => u16::MAX as usize,
        IntDType::U32 => u32::MAX as usize,
        _ => usize::MAX,
    }
}

/// Burn's detached softmax shift still gathers with the default integer dtype.
pub(crate) fn index_safe_softmax<const D: usize>(x: Tensor<D>, dim: usize) -> Tensor<D> {
    let mut width = x.dims()[dim];
    if width <= 128 {
        return burn::tensor::activation::softmax(x, dim);
    }
    let capacity = reduction_max_int_index(native_index_dtype(&x.device())).saturating_add(1);
    if width <= capacity {
        return burn::tensor::activation::softmax(x, dim);
    }

    // Fold the two halves until the maximum has a representable index.
    // For odd widths the shared middle element leaves the maximum unchanged.
    let mut peaks = x.clone().detach();
    while width > capacity {
        let half = width.div_ceil(2);
        peaks = peaks
            .clone()
            .narrow(dim, 0, half)
            .max_pair(peaks.narrow(dim, width - half, half));
        width = half;
    }
    let exp = (x - peaks.max_dim(dim)).exp();
    exp.clone() / exp.sum_dim(dim)
}

#[test]
fn reduction_index_bound_widens_only_for_known_native_dtypes() {
    assert_eq!(reduction_max_int_index(Some(IntDType::I8)), 127);
    assert_eq!(reduction_max_int_index(Some(IntDType::U8)), 255);
    assert_eq!(
        reduction_max_int_index(Some(IntDType::I32)),
        i32::MAX as usize
    );
    assert_eq!(reduction_max_int_index(None), 127);
}

#[cfg(all(test, not(target_family = "wasm")))]
#[test]
fn narrow_index_reductions_respect_native_only_i8_settings() {
    crate::testutil::with_native_i8_device(|device| {
        let mut logits = [0.0f32; 129];
        logits[128] = 200.0;
        let scores = Tensor::<1>::from_floats(logits.as_slice(), &device);
        let peak = index_safe_softmax(scores, 0)
            .narrow(0, 128, 1)
            .into_scalar::<f32>();
        assert_eq!(peak, 1.0);
    });
}
