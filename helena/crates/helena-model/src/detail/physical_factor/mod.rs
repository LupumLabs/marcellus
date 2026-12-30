use burn::prelude::*;
use burn::tensor::{DType, IntDType, activation::sigmoid};
use helena::{Error, Result};
use helena_dsp::{HAAR_BANDS, HaarBand, HaarNormalization, HaarNormalizationFingerprint};

use crate::reduction::{native_index_dtype, reduction_max_int_index};

use super::{
    BandSignalSet, HighBand, HighMidBand, LowBand, LowMidBand, MAX_HAAR_MACRO_PRIOR_LANES,
    OwnedBandTensor,
};

/// Training-standard-deviation radius of every factorized physical gain.
pub const HAAR_PHYSICAL_GAIN_STANDARD_DEVIATIONS: f64 = 8.0;
/// Quarter-rate coefficient frames in one factorized macro token.
pub const HAAR_PHYSICAL_FACTOR_FRAMES: usize = 256;
const MAX_UNIT_RMS_SHAPE_ABS_WITH_ROUNDING_MARGIN: f64 = 129.0;
const MIN_RAW_SHAPE_RMS: f64 = 1e-6;
const GAIN_FRACTION_MARGIN: f64 = f32::EPSILON as f64;
const _: () = assert!(MAX_HAAR_MACRO_PRIOR_LANES * HAAR_PHYSICAL_FACTOR_FRAMES == 128 * 128);

#[cfg(test)]
const BANDS: [HaarBand; HAAR_BANDS] = [
    HaarBand::Low,
    HaarBand::LowMid,
    HaarBand::HighMid,
    HaarBand::High,
];

/// Finite positive physical RMS ceiling for one Haar-band token.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HaarPhysicalBandGainMaximum(f32);

impl HaarPhysicalBandGainMaximum {
    /// Ceiling in denormalized Haar-coefficient units.
    pub const fn get(self) -> f32 {
        self.0
    }

    /// Smallest gain emitted by the finite model-scalar mapping.
    pub fn minimum_representable(self) -> f32 {
        (f64::from(self.0) * GAIN_FRACTION_MARGIN) as f32
    }

    /// Largest gain emitted by the finite model-scalar mapping.
    pub fn maximum_representable(self) -> f32 {
        (f64::from(self.0) * (1.0 - GAIN_FRACTION_MARGIN)) as f32
    }
}

/// Per-band physical gain ceilings derived from one training-only normalization.
///
/// The fixed radius is part of the topology rather than a fitted artifact. A
/// training corpus must validate every target token against these ceilings
/// before optimization.
#[derive(Clone, Debug, PartialEq)]
pub struct HaarPhysicalGainBounds {
    normalization: HaarNormalizationFingerprint,
    maximum: [HaarPhysicalBandGainMaximum; HAAR_BANDS],
    initial_logits: [f32; HAAR_BANDS],
}

impl HaarPhysicalGainBounds {
    /// Derive the fixed topology bounds from authenticated training statistics.
    pub fn from_normalization(normalization: &HaarNormalization) -> Result<Self> {
        let maximum = |band: HaarBand| {
            let stats = normalization.band(band);
            let derived = stats
                .scale()
                .mul_add(HAAR_PHYSICAL_GAIN_STANDARD_DEVIATIONS, stats.mean().abs());
            let maximum = derived as f32;
            let maximum_composed_coefficient =
                f64::from(maximum) * MAX_UNIT_RMS_SHAPE_ABS_WITH_ROUNDING_MARGIN;
            let maximum_normalized_coefficient =
                (maximum_composed_coefficient + stats.mean().abs()) / stats.scale();
            if !maximum.is_finite()
                || maximum <= 0.0
                || maximum_composed_coefficient > f64::from(f32::MAX)
                || maximum_normalized_coefficient > f64::from(f32::MAX)
            {
                return Err(Error::validation(format!(
                    "physical Haar gain maximum for band {} must keep every supported physical and normalized shape coefficient finite",
                    band.index()
                )));
            }
            Ok(HaarPhysicalBandGainMaximum(maximum))
        };
        let maximum = [
            maximum(HaarBand::Low)?,
            maximum(HaarBand::LowMid)?,
            maximum(HaarBand::HighMid)?,
            maximum(HaarBand::High)?,
        ];
        let initial_logits = [
            initial_gain_logit(
                normalization.band(HaarBand::Low).scale(),
                maximum[HaarBand::Low.index()].get(),
            )?,
            initial_gain_logit(
                normalization.band(HaarBand::LowMid).scale(),
                maximum[HaarBand::LowMid.index()].get(),
            )?,
            initial_gain_logit(
                normalization.band(HaarBand::HighMid).scale(),
                maximum[HaarBand::HighMid.index()].get(),
            )?,
            initial_gain_logit(
                normalization.band(HaarBand::High).scale(),
                maximum[HaarBand::High.index()].get(),
            )?,
        ];
        Ok(Self {
            normalization: normalization.fingerprint(),
            maximum,
            initial_logits,
        })
    }

    /// Exact normalization artifact from which these bounds were derived.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Physical gain ceiling owned by `band`.
    pub const fn maximum(&self, band: HaarBand) -> HaarPhysicalBandGainMaximum {
        self.maximum[band.index()]
    }

    pub(crate) const fn initial_logits(&self) -> [f32; HAAR_BANDS] {
        self.initial_logits
    }

    /// Reject a target token whose pooled physical RMS cannot be represented.
    pub fn validate_target_rms(&self, band: HaarBand, rms: f64) -> Result<()> {
        if !rms.is_finite() {
            return Err(Error::validation(format!(
                "physical Haar target RMS for band {} must be finite",
                band.index()
            )));
        }
        let range = self.maximum(band);
        let minimum = f64::from(range.minimum_representable());
        let maximum = f64::from(range.maximum_representable());
        if rms < minimum || rms > maximum {
            return Err(Error::validation(format!(
                "physical Haar target RMS {rms} for band {} lies outside representable range [{minimum}, {maximum}]",
                band.index()
            )));
        }
        Ok(())
    }
}

fn initial_gain_logit(scale: f64, maximum: f32) -> Result<f32> {
    let fraction = scale / f64::from(maximum);
    let sigmoid_fraction = (fraction - GAIN_FRACTION_MARGIN) / (1.0 - 2.0 * GAIN_FRACTION_MARGIN);
    let logit = (sigmoid_fraction / (1.0 - sigmoid_fraction)).ln();
    let logit = logit as f32;
    if !logit.is_finite() {
        return Err(Error::validation(
            "physical Haar gain bounds cannot initialize at one training scale",
        ));
    }
    Ok(logit)
}

/// Unconstrained physical-shape outputs for one complete macro token.
pub struct HaarPhysicalShapeLogits {
    low: OwnedBandTensor<LowBand>,
    low_mid: OwnedBandTensor<LowMidBand>,
    high_mid: OwnedBandTensor<HighMidBand>,
    high: OwnedBandTensor<HighBand>,
}

impl HaarPhysicalShapeLogits {
    /// Validate four band-owned `[lanes, 1, 256]` raw shape tensors.
    pub async fn new(
        low: OwnedBandTensor<LowBand>,
        low_mid: OwnedBandTensor<LowMidBand>,
        high_mid: OwnedBandTensor<HighMidBand>,
        high: OwnedBandTensor<HighBand>,
    ) -> Result<Self> {
        let expected = low.tensor().dims();
        if !(1..=MAX_HAAR_MACRO_PRIOR_LANES).contains(&expected[0])
            || expected[1] != 1
            || expected[2] != HAAR_PHYSICAL_FACTOR_FRAMES
        {
            return Err(Error::shape(
                vec![1, 1, HAAR_PHYSICAL_FACTOR_FRAMES],
                expected.to_vec(),
            ));
        }
        validate_f32_tensor(low.tensor(), "physical Haar shape logits")?;
        let device = low.tensor().device();
        for tensor in [low_mid.tensor(), high_mid.tensor(), high.tensor()] {
            if tensor.dims() != expected {
                return Err(Error::shape(expected.to_vec(), tensor.dims().to_vec()));
            }
            if !crate::same_execution_device(&tensor.device(), &device) {
                return Err(Error::validation(
                    "physical Haar shape bands must share one device",
                ));
            }
            validate_f32_tensor(tensor, "physical Haar shape logits")?;
        }
        validate_finite_tensor(
            &Tensor::cat(
                vec![
                    low.tensor().clone(),
                    low_mid.tensor().clone(),
                    high_mid.tensor().clone(),
                    high.tensor().clone(),
                ],
                1,
            ),
            "physical Haar shape logits",
        )
        .await?;
        Ok(Self {
            low,
            low_mid,
            high_mid,
            high,
        })
    }

    /// Normalize every band over all lanes and frames with a total zero policy.
    pub fn unit_rms(self) -> HaarUnitRmsPhysicalShape {
        let lanes = self.low.tensor().dims()[0];
        let native = native_index_dtype(&self.low.tensor().device());
        let normalize = |raw| unit_rms_shape(raw, lanes, native);
        HaarUnitRmsPhysicalShape {
            lanes,
            low: OwnedBandTensor::new(normalize(self.low.into_tensor())),
            low_mid: OwnedBandTensor::new(normalize(self.low_mid.into_tensor())),
            high_mid: OwnedBandTensor::new(normalize(self.high_mid.into_tensor())),
            high: OwnedBandTensor::new(normalize(self.high.into_tensor())),
        }
    }

    pub(crate) fn from_model_outputs(
        low: Tensor<3>,
        low_mid: Tensor<3>,
        high_mid: Tensor<3>,
        high: Tensor<3>,
    ) -> Self {
        let lanes = low.dims()[0];
        debug_assert_eq!(low.dims(), [lanes, 1, HAAR_PHYSICAL_FACTOR_FRAMES]);
        debug_assert_eq!(low_mid.dims(), low.dims());
        debug_assert_eq!(high_mid.dims(), low.dims());
        debug_assert_eq!(high.dims(), low.dims());
        Self {
            low: OwnedBandTensor::new(low),
            low_mid: OwnedBandTensor::new(low_mid),
            high_mid: OwnedBandTensor::new(high_mid),
            high: OwnedBandTensor::new(high),
        }
    }
}

fn validate_f32_tensor<const D: usize>(tensor: &Tensor<D>, context: &str) -> Result<()> {
    if tensor.dtype() != DType::F32 {
        return Err(Error::validation(format!(
            "{context} must use F32 tensors, got {:?}",
            tensor.dtype()
        )));
    }
    Ok(())
}

async fn validate_finite_tensor<const D: usize>(
    tensor: &Tensor<D>,
    context: &'static str,
) -> Result<()> {
    let values = tensor
        .clone()
        .into_data_async()
        .await
        .map_err(|error| Error::validation(format!("cannot read {context}: {error}")))?
        .try_to_vec::<f32>()
        .map_err(|error| Error::validation(format!("invalid {context}: {error}")))?;
    if values.iter().any(|value| !value.is_finite()) {
        return Err(Error::NonFinite { context });
    }
    Ok(())
}

fn unit_rms_shape(raw: Tensor<3>, lanes: usize, native: Option<IntDType>) -> Tensor<3> {
    let device = raw.device();
    // Tracked max saves argmax indices. Each of these axes fits even I8.
    let magnitudes = raw.clone().abs();
    let maximum = if lanes * HAAR_PHYSICAL_FACTOR_FRAMES - 1 > reduction_max_int_index(native) {
        magnitudes.reshape([2 * lanes, 128]).max_dim(1).max()
    } else {
        magnitudes.max()
    }
    .reshape([1, 1, 1]);
    let scaled = raw / maximum.clone().clamp_min(MIN_RAW_SHAPE_RMS);
    let scaled_mean_square = scaled.clone().square().mean().reshape([1, 1, 1]);
    let scaled_rms = scaled_mean_square
        .clone()
        .clamp_min(MIN_RAW_SHAPE_RMS.powi(2))
        .sqrt();
    let rms = maximum.detach() * scaled_mean_square.detach().sqrt();
    let normalized = scaled / scaled_rms;
    let mut values = vec![0.0; lanes * HAAR_PHYSICAL_FACTOR_FRAMES];
    for lane in 0..lanes {
        values[lane * HAAR_PHYSICAL_FACTOR_FRAMES] = (HAAR_PHYSICAL_FACTOR_FRAMES as f32).sqrt();
    }
    let canonical = Tensor::from_data(
        TensorData::new(values, [lanes, 1, HAAR_PHYSICAL_FACTOR_FRAMES]),
        (&device, normalized.dtype()),
    );
    let fallback = rms
        .lower_equal_elem(MIN_RAW_SHAPE_RMS)
        .repeat_dim(0, lanes)
        .repeat_dim(2, HAAR_PHYSICAL_FACTOR_FRAMES);
    normalized.mask_where(fallback, canonical)
}

/// Four signed physical shapes with exact pooled unit RMS.
pub struct HaarUnitRmsPhysicalShape {
    lanes: usize,
    low: OwnedBandTensor<LowBand>,
    low_mid: OwnedBandTensor<LowMidBand>,
    high_mid: OwnedBandTensor<HighMidBand>,
    high: OwnedBandTensor<HighBand>,
}

/// Four positive bounded gains shared across every audio lane.
pub struct HaarPhysicalGainSet {
    lanes: usize,
    normalization: HaarNormalizationFingerprint,
    gains: [Tensor<1>; HAAR_BANDS],
}

impl HaarPhysicalGainSet {
    /// Pool `[lanes, 4]` logits and map them into the normalization-owned bounds.
    pub async fn from_lane_logits(
        bounds: &HaarPhysicalGainBounds,
        logits: Tensor<2>,
    ) -> Result<Self> {
        let [lanes, bands] = logits.dims();
        if !(1..=MAX_HAAR_MACRO_PRIOR_LANES).contains(&lanes) {
            return Err(Error::validation(format!(
                "physical Haar gain logits need 1..={MAX_HAAR_MACRO_PRIOR_LANES} lanes"
            )));
        }
        if bands != HAAR_BANDS {
            return Err(Error::shape(vec![lanes, HAAR_BANDS], vec![lanes, bands]));
        }
        validate_f32_tensor(&logits, "physical Haar gain logits")?;
        validate_finite_tensor(&logits, "physical Haar gain logits").await?;
        Ok(Self::from_model_lane_logits(bounds, logits))
    }

    pub(crate) fn from_model_lane_logits(
        bounds: &HaarPhysicalGainBounds,
        logits: Tensor<2>,
    ) -> Self {
        let [lanes, bands] = logits.dims();
        debug_assert!((1..=MAX_HAAR_MACRO_PRIOR_LANES).contains(&lanes));
        debug_assert_eq!(bands, HAAR_BANDS);
        let pooled = pooled_lane_logits(logits, lanes);
        let fractions = sigmoid(pooled)
            .mul_scalar(1.0 - 2.0 * GAIN_FRACTION_MARGIN)
            .add_scalar(GAIN_FRACTION_MARGIN);
        let gains = std::array::from_fn(|index| {
            fractions
                .clone()
                .narrow(1, index, 1)
                .reshape([1])
                .mul_scalar(f64::from(bounds.maximum[index].get()))
        });
        Self {
            lanes,
            normalization: bounds.normalization(),
            gains,
        }
    }

    /// Compose the only legal factorized physical token.
    pub fn compose(self, shape: HaarUnitRmsPhysicalShape) -> Result<FactorizedPhysicalHaarToken> {
        if self.lanes != shape.lanes {
            return Err(Error::validation(
                "physical Haar gain and shape lane counts differ",
            ));
        }
        let device = shape.low.tensor().device();
        if self
            .gains
            .iter()
            .any(|gain| !crate::same_execution_device(&gain.device(), &device))
        {
            return Err(Error::validation(
                "physical Haar gain and shape tensors must share one device",
            ));
        }
        let scale = |shape: Tensor<3>, gain: Tensor<1>| shape * gain.reshape([1, 1, 1]);
        let [low_gain, low_mid_gain, high_mid_gain, high_gain] = self.gains;
        Ok(FactorizedPhysicalHaarToken {
            normalization: self.normalization,
            low: OwnedBandTensor::new(scale(shape.low.into_tensor(), low_gain)),
            low_mid: OwnedBandTensor::new(scale(shape.low_mid.into_tensor(), low_mid_gain)),
            high_mid: OwnedBandTensor::new(scale(shape.high_mid.into_tensor(), high_mid_gain)),
            high: OwnedBandTensor::new(scale(shape.high.into_tensor(), high_gain)),
        })
    }
}

fn pooled_lane_logits(logits: Tensor<2>, lanes: usize) -> Tensor<2> {
    let maximum = logits.clone().abs().max_dim(0);
    let scaled_mean = logits / maximum.clone().clamp_min(f64::from(f32::MIN_POSITIVE));
    scaled_mean
        .sum_dim(0)
        .div_scalar(lanes as f64)
        .clamp(-1.0, 1.0)
        * maximum
}

/// One composed physical Haar token before feedback normalization.
pub struct FactorizedPhysicalHaarToken {
    normalization: HaarNormalizationFingerprint,
    low: OwnedBandTensor<LowBand>,
    low_mid: OwnedBandTensor<LowMidBand>,
    high_mid: OwnedBandTensor<HighMidBand>,
    high: OwnedBandTensor<HighBand>,
}

impl FactorizedPhysicalHaarToken {
    /// Training normalization that owns this token's gain bounds.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Convert physical coefficients for source-matched encoder feedback.
    pub fn into_normalized(self, normalization: &HaarNormalization) -> Result<BandSignalSet> {
        self.normalized(normalization)
    }

    /// Derive normalized feedback without consuming the physical synthesis token.
    pub fn normalized(&self, normalization: &HaarNormalization) -> Result<BandSignalSet> {
        if self.normalization != normalization.fingerprint() {
            return Err(Error::validation(
                "factorized physical token and normalization artifact differ",
            ));
        }
        let normalize = |tensor: Tensor<3>, band: HaarBand| {
            let stats = normalization.band(band);
            tensor.sub_scalar(stats.mean()).div_scalar(stats.scale())
        };
        let low = normalize(self.low.tensor().clone(), HaarBand::Low);
        let low_mid = normalize(self.low_mid.tensor().clone(), HaarBand::LowMid);
        let high_mid = normalize(self.high_mid.tensor().clone(), HaarBand::HighMid);
        let high = normalize(self.high.tensor().clone(), HaarBand::High);
        BandSignalSet::new(
            HAAR_PHYSICAL_FACTOR_FRAMES * helena_dsp::HAAR_DECIMATION,
            self.normalization,
            OwnedBandTensor::new(low),
            OwnedBandTensor::new(low_mid),
            OwnedBandTensor::new(high_mid),
            OwnedBandTensor::new(high),
        )
    }

    /// Lowest-sequency physical coefficients.
    pub const fn low(&self) -> &OwnedBandTensor<LowBand> {
        &self.low
    }

    /// Low-mid physical coefficients.
    pub const fn low_mid(&self) -> &OwnedBandTensor<LowMidBand> {
        &self.low_mid
    }

    /// High-mid physical coefficients.
    pub const fn high_mid(&self) -> &OwnedBandTensor<HighMidBand> {
        &self.high_mid
    }

    /// Highest-sequency physical coefficients.
    pub const fn high(&self) -> &OwnedBandTensor<HighBand> {
        &self.high
    }
}

#[cfg(all(test, not(target_family = "wasm")))]
#[test]
fn narrow_index_reductions_unit_rms_keeps_late_maximum_differentiable() {
    crate::testutil::with_f32_i8_device(assert_late_haar_gradient);
}

#[cfg(all(test, not(target_family = "wasm")))]
#[test]
fn narrow_index_reductions_unit_rms_native_i8_with_wide_dispatch() {
    crate::testutil::with_native_i8_device(|device| {
        assert!(crate::reduction::device_max_int_index(&device) >= 255);
        assert_late_haar_gradient(device);
    });
}

#[cfg(all(test, not(target_family = "wasm")))]
#[test]
fn narrow_index_reductions_unknown_native_width_keeps_late_haar_gradient() {
    crate::testutil::with_native_i8_device(|device| {
        assert!(crate::reduction::device_max_int_index(&device) >= 255);
        // Hide the native capability even when this build recognizes NdArray.
        assert_late_haar_gradient_with_native(device, None);
    });
}

#[cfg(all(test, not(target_family = "wasm")))]
fn assert_late_haar_gradient(device: Device) {
    let native = native_index_dtype(&device);
    assert_late_haar_gradient_with_native(device, native);
}

#[cfg(all(test, not(target_family = "wasm")))]
fn assert_late_haar_gradient_with_native(device: Device, native: Option<IntDType>) {
    let mut values = [1.0f32; HAAR_PHYSICAL_FACTOR_FRAMES];
    values[255] = 8.0;
    let input = Tensor::<1>::from_floats(values.as_slice(), &device.autodiff())
        .reshape([1, 1, HAAR_PHYSICAL_FACTOR_FRAMES])
        .require_grad();
    let shape = unit_rms_shape(input.clone(), 1, native);
    let rms = (319.0f32 / 256.0).sqrt();
    let peak = shape.clone().narrow(2, 255, 1).into_scalar::<f32>();
    assert!((peak - 8.0 / rms).abs() < 1e-5);
    let gradient = input.grad(&shape.sum().backward()).unwrap().into_data();
    // For sum(x / rms), each derivative is (1 - x_i * sum(x) / sum(x^2)) / rms.
    let gradient = gradient.as_slice::<f32>().unwrap();
    assert_eq!(gradient.len(), values.len());
    for (&actual, x) in gradient.iter().zip(values) {
        let expected = (1.0 - x * 263.0 / 319.0) / rms;
        assert!((actual - expected).abs() < 1e-5, "{actual} vs {expected}");
    }
    assert_eq!(reduction_max_int_index(native), 127);
}

#[cfg(test)]
mod tests;
