//! Burn fixes device defaults per process, so this regression has its own binary.

use burn::prelude::*;
use burn::tensor::{DType, FloatDType, IntDType};
use futures_lite::future::block_on;
use helena_dsp::{HaarBands, HaarNormalizationFitter};
use helena_model::{
    HAAR_PHYSICAL_FACTOR_FRAMES as FRAMES, HaarPhysicalGainBounds, HaarPhysicalGainSet,
    HaarPhysicalShapeLogits, OwnedBandTensor,
};

#[test]
fn explicit_f32_shapes_preserve_canonical_and_normalized_values_on_f64_default() {
    #[allow(deprecated)]
    let mut device = Device::ndarray();
    device.configure((FloatDType::F64, IntDType::I64)).unwrap();
    assert_eq!(Tensor::<1>::zeros([1], &device).dtype(), DType::F64);
    let raw = |value: f32| Tensor::<3>::full([1, 1, FRAMES], value, (&device, DType::F32));
    let shape = block_on(HaarPhysicalShapeLogits::new(
        OwnedBandTensor::new(raw(0.0)),
        OwnedBandTensor::new(raw(-4.0)),
        OwnedBandTensor::new(raw(2.0)),
        OwnedBandTensor::new(raw(0.0)),
    ))
    .unwrap()
    .unit_rms();

    // Scale 1/4 gives a gain ceiling of 2. Zero logits give exactly unit gain.
    let bands = HaarBands::new(8, std::array::from_fn(|_| vec![-0.25, 0.25])).unwrap();
    let mut fitter = HaarNormalizationFitter::new(bands.frames()).unwrap();
    fitter.push(&bands).unwrap();
    let bounds = HaarPhysicalGainBounds::from_normalization(&fitter.finish().unwrap()).unwrap();
    let logits = Tensor::zeros([1, 4], (&device, DType::F32));
    let token = block_on(HaarPhysicalGainSet::from_lane_logits(&bounds, logits))
        .unwrap()
        .compose(shape)
        .unwrap();

    let mut canonical = [0.0f32; FRAMES];
    canonical[0] = 16.0;
    for (band, expected) in [
        (token.low().tensor(), canonical),
        (token.low_mid().tensor(), [-1.0; FRAMES]),
        (token.high_mid().tensor(), [1.0; FRAMES]),
        (token.high().tensor(), canonical),
    ] {
        assert_eq!(band.dtype(), DType::F32);
        assert_eq!(
            band.clone().into_data().try_to_vec::<f32>().unwrap(),
            expected
        );
    }
}
