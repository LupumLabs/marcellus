use futures_lite::future::block_on;
use helena_dsp::{HaarBands, HaarNormalizationFitter};

use super::*;

fn shape_logits(
    low: OwnedBandTensor<LowBand>,
    low_mid: OwnedBandTensor<LowMidBand>,
    high_mid: OwnedBandTensor<HighMidBand>,
    high: OwnedBandTensor<HighBand>,
) -> Result<HaarPhysicalShapeLogits> {
    block_on(HaarPhysicalShapeLogits::new(low, low_mid, high_mid, high))
}

fn gain_set(bounds: &HaarPhysicalGainBounds, logits: Tensor<2>) -> Result<HaarPhysicalGainSet> {
    block_on(HaarPhysicalGainSet::from_lane_logits(bounds, logits))
}

fn normalization() -> HaarNormalization {
    let bands = HaarBands::new(
        8,
        [
            vec![-1.0, 3.0],
            vec![-2.0, 2.0],
            vec![-3.0, 1.0],
            vec![-4.0, 0.0],
        ],
    )
    .unwrap();
    let mut fitter = HaarNormalizationFitter::new(bands.frames()).unwrap();
    fitter.push(&bands).unwrap();
    fitter.finish().unwrap()
}

#[test]
fn gain_bounds_are_training_normalization_owned() {
    let normalization = normalization();
    let bounds = HaarPhysicalGainBounds::from_normalization(&normalization).unwrap();

    assert_eq!(bounds.normalization(), normalization.fingerprint());
    for band in BANDS {
        let stats = normalization.band(band);
        assert_eq!(
            bounds.maximum(band).get(),
            (stats.mean().abs() + HAAR_PHYSICAL_GAIN_STANDARD_DEVIATIONS * stats.scale()) as f32
        );
    }
}

#[test]
fn target_rms_validation_matches_the_inset_model_range() {
    let bounds = HaarPhysicalGainBounds::from_normalization(&normalization()).unwrap();
    let range = bounds.maximum(HaarBand::Low);
    let minimum = range.minimum_representable();
    let maximum = range.maximum_representable();

    assert!(bounds.validate_target_rms(HaarBand::Low, 0.0).is_err());
    bounds
        .validate_target_rms(HaarBand::Low, f64::from(minimum))
        .unwrap();
    bounds
        .validate_target_rms(HaarBand::Low, f64::from(maximum))
        .unwrap();
    assert!(
        bounds
            .validate_target_rms(
                HaarBand::Low,
                f64::from(f32::from_bits(maximum.to_bits() + 1)),
            )
            .is_err()
    );
    for invalid in [f64::NAN, f64::INFINITY, -1.0] {
        assert!(bounds.validate_target_rms(HaarBand::Low, invalid).is_err());
    }
    assert!(
        bounds
            .validate_target_rms(
                HaarBand::Low,
                f64::from(f32::from_bits(minimum.to_bits() - 1)),
            )
            .is_err()
    );
}

#[test]
fn gain_bounds_reject_composition_overflow() {
    let bands = HaarBands::new(8, std::array::from_fn(|_| vec![-1e37, 1e37])).unwrap();
    let mut fitter = HaarNormalizationFitter::new(bands.frames()).unwrap();
    fitter.push(&bands).unwrap();
    let normalization = fitter.finish().unwrap();

    let error = HaarPhysicalGainBounds::from_normalization(&normalization).unwrap_err();

    assert!(error.to_string().contains("shape coefficient finite"));
}

#[test]
fn gain_bounds_reject_normalized_feedback_overflow() {
    let band = serde_json::json!({
        "mean_bits": 1e30_f64.to_bits(),
        "scale_bits": 1e-12_f64.to_bits(),
    });
    let normalization: HaarNormalization = serde_json::from_value(serde_json::json!({
        "observations": 2,
        "bands": [band.clone(), band.clone(), band.clone(), band],
    }))
    .unwrap();

    let error = HaarPhysicalGainBounds::from_normalization(&normalization).unwrap_err();

    assert!(
        error
            .to_string()
            .contains("normalized shape coefficient finite")
    );
}

#[test]
fn zero_raw_shape_uses_the_lane_symmetric_unit_rms_fallback() {
    let device = crate::cpu_device();
    let raw = || Tensor::<3>::zeros([2, 1, HAAR_PHYSICAL_FACTOR_FRAMES], &device);
    let shape = shape_logits(
        OwnedBandTensor::new(raw()),
        OwnedBandTensor::new(raw()),
        OwnedBandTensor::new(raw()),
        OwnedBandTensor::new(raw()),
    )
    .unwrap()
    .unit_rms();

    for tensor in [
        shape.low.tensor(),
        shape.low_mid.tensor(),
        shape.high_mid.tensor(),
        shape.high.tensor(),
    ] {
        let values = tensor.clone().into_data().try_to_vec::<f32>().unwrap();
        assert_eq!(values[0], 16.0);
        assert_eq!(values[HAAR_PHYSICAL_FACTOR_FRAMES], 16.0);
        assert_eq!(values.iter().filter(|&&value| value != 0.0).count(), 2);
        assert_eq!(
            tensor.clone().square().mean().sqrt().into_scalar::<f32>(),
            1.0
        );
    }
}

#[test]
fn zero_raw_shape_has_finite_autodiff_gradients() {
    let device = crate::cpu_device().autodiff();
    let tracked = Tensor::<3>::zeros([1, 1, HAAR_PHYSICAL_FACTOR_FRAMES], &device).require_grad();
    let zero = || Tensor::<3>::zeros([1, 1, HAAR_PHYSICAL_FACTOR_FRAMES], &device);
    let shape = shape_logits(
        OwnedBandTensor::new(tracked.clone()),
        OwnedBandTensor::new(zero()),
        OwnedBandTensor::new(zero()),
        OwnedBandTensor::new(zero()),
    )
    .unwrap()
    .unit_rms();

    let grads = shape.low.tensor().clone().sum().backward();
    let gradient = tracked.grad(&grads).expect("raw shape gradient exists");
    let values = gradient.into_data().try_to_vec::<f32>().unwrap();
    assert!(values.iter().all(|value| value.is_finite()));
}

#[test]
fn finite_extreme_raw_shape_normalizes_without_overflow() {
    let device = crate::cpu_device();
    let mut values = vec![0.0; 2 * HAAR_PHYSICAL_FACTOR_FRAMES];
    values[HAAR_PHYSICAL_FACTOR_FRAMES + 7] = f32::MAX;
    let raw = || {
        Tensor::<3>::from_data(
            TensorData::new(values.clone(), [2, 1, HAAR_PHYSICAL_FACTOR_FRAMES]),
            &device,
        )
    };
    let shape = shape_logits(
        OwnedBandTensor::new(raw()),
        OwnedBandTensor::new(raw()),
        OwnedBandTensor::new(raw()),
        OwnedBandTensor::new(raw()),
    )
    .unwrap()
    .unit_rms();

    for tensor in [
        shape.low.tensor(),
        shape.low_mid.tensor(),
        shape.high_mid.tensor(),
        shape.high.tensor(),
    ] {
        let values = tensor.clone().into_data().try_to_vec::<f32>().unwrap();
        assert!(values.iter().all(|value| value.is_finite()));
        assert!((tensor.clone().square().mean().sqrt().into_scalar::<f32>() - 1.0).abs() < 1e-6);
    }
}

#[test]
fn public_factor_inputs_reject_non_finite_values() {
    let normalization = normalization();
    let bounds = HaarPhysicalGainBounds::from_normalization(&normalization).unwrap();
    let device = crate::cpu_device();
    let finite = || Tensor::<3>::zeros([1, 1, HAAR_PHYSICAL_FACTOR_FRAMES], &device);
    let mut values = vec![0.0; HAAR_PHYSICAL_FACTOR_FRAMES];
    values[7] = f32::NAN;
    let invalid = Tensor::<3>::from_data(
        TensorData::new(values, [1, 1, HAAR_PHYSICAL_FACTOR_FRAMES]),
        &device,
    );

    assert!(
        shape_logits(
            OwnedBandTensor::new(invalid),
            OwnedBandTensor::new(finite()),
            OwnedBandTensor::new(finite()),
            OwnedBandTensor::new(finite()),
        )
        .is_err()
    );
    assert!(
        gain_set(
            &bounds,
            Tensor::<2>::from_floats([[f32::INFINITY, 0.0, 0.0, 0.0]], &device),
        )
        .is_err()
    );
}

#[test]
fn public_factor_inputs_reject_uniform_and_mixed_f64_before_operations() {
    let normalization = normalization();
    let bounds = HaarPhysicalGainBounds::from_normalization(&normalization).unwrap();
    let device = crate::cpu_device();
    let f32_shape = || Tensor::<3>::zeros([1, 1, HAAR_PHYSICAL_FACTOR_FRAMES], &device);
    let f64_shape = || f32_shape().cast(DType::F64);

    assert!(
        shape_logits(
            OwnedBandTensor::new(f64_shape()),
            OwnedBandTensor::new(f64_shape()),
            OwnedBandTensor::new(f64_shape()),
            OwnedBandTensor::new(f64_shape()),
        )
        .is_err()
    );
    assert!(
        shape_logits(
            OwnedBandTensor::new(f32_shape()),
            OwnedBandTensor::new(f64_shape()),
            OwnedBandTensor::new(f32_shape()),
            OwnedBandTensor::new(f32_shape()),
        )
        .is_err()
    );
    assert!(
        gain_set(
            &bounds,
            Tensor::<2>::zeros([1, HAAR_BANDS], &device).cast(DType::F64),
        )
        .is_err()
    );
}

#[test]
fn lane_pooled_gain_composes_in_physical_space_then_normalizes() {
    let normalization = normalization();
    let bounds = HaarPhysicalGainBounds::from_normalization(&normalization).unwrap();
    let device = crate::cpu_device();
    let raw = || Tensor::<3>::ones([2, 1, HAAR_PHYSICAL_FACTOR_FRAMES], &device);
    let shape = shape_logits(
        OwnedBandTensor::new(raw()),
        OwnedBandTensor::new(raw()),
        OwnedBandTensor::new(raw()),
        OwnedBandTensor::new(raw()),
    )
    .unwrap()
    .unit_rms();
    let logits =
        Tensor::<2>::from_floats([[-2.0, -2.0, -2.0, -2.0], [2.0, 2.0, 2.0, 2.0]], &device);
    let token = gain_set(&bounds, logits).unwrap().compose(shape).unwrap();
    let expected = bounds.maximum(HaarBand::Low).get() * 0.5;
    assert_eq!(
        token.low().tensor().clone().mean().into_scalar::<f32>(),
        expected
    );

    let normalized = token.into_normalized(&normalization).unwrap();
    let stats = normalization.band(HaarBand::Low);
    let expected_normalized = (f64::from(expected) - stats.mean()) / stats.scale();
    assert!(
        (f64::from(
            normalized
                .low()
                .tensor()
                .clone()
                .mean()
                .into_scalar::<f32>()
        ) - expected_normalized)
            .abs()
            < 1e-5
    );
}

#[test]
fn extreme_finite_lane_logits_stay_inside_the_gain_range() {
    let normalization = normalization();
    let bounds = HaarPhysicalGainBounds::from_normalization(&normalization).unwrap();
    let device = crate::cpu_device();
    for logits in [
        vec![f32::MAX; MAX_HAAR_MACRO_PRIOR_LANES * HAAR_BANDS],
        vec![-f32::MAX; MAX_HAAR_MACRO_PRIOR_LANES * HAAR_BANDS],
        (0..MAX_HAAR_MACRO_PRIOR_LANES * HAAR_BANDS)
            .map(|index| {
                if (index / HAAR_BANDS).is_multiple_of(2) {
                    f32::MAX
                } else {
                    -f32::MAX
                }
            })
            .collect(),
    ] {
        let gains = gain_set(
            &bounds,
            Tensor::<2>::from_data(
                TensorData::new(logits, [MAX_HAAR_MACRO_PRIOR_LANES, HAAR_BANDS]),
                &device,
            ),
        )
        .unwrap();
        for (index, gain) in gains.gains.iter().enumerate() {
            let value = gain.clone().into_scalar::<f32>();
            let range = bounds.maximum[index];
            assert!(value.is_finite());
            assert!(value >= range.minimum_representable());
            assert!(value <= range.maximum_representable());
        }
    }
}

#[test]
fn max_abs_scaled_lane_pooling_stays_finite_for_ten_extreme_lanes() {
    let device = crate::cpu_device();
    let pooled = pooled_lane_logits(
        Tensor::<2>::from_data(
            TensorData::new(vec![f32::MAX; 10 * HAAR_BANDS], [10, HAAR_BANDS]),
            &device,
        ),
        10,
    );
    let values = pooled.into_data().try_to_vec::<f32>().unwrap();
    assert!(values.iter().all(|value| value.is_finite()));
}
