use std::marker::PhantomData;
use std::num::{NonZeroU16, NonZeroUsize};

use burn::prelude::*;
use helena::{Error, Result};
use helena_dsp::HaarNormalizationFingerprint;

use super::HaarDetailProbeConfig;

const MAX_INNOVATION_GAIN_PER_MILLE: u16 = 1_000;

fn validate_device(expected: &Device, actual: &Device, subject: &str) -> Result<()> {
    if !crate::same_execution_device(actual, expected) {
        return Err(Error::validation(format!(
            "{subject} must share one device"
        )));
    }
    Ok(())
}

pub(super) fn validate_placement<const D: usize, const N: usize>(
    expected: &Tensor<D>,
    actual: &Tensor<N>,
    subject: &str,
) -> Result<()> {
    crate::validate_tensor_placement(actual, &expected.device(), expected.dtype(), subject)
}

// Check all four branches before advancing the first. Module::map can move
// a single weight without changing the stack's cache brand.
pub(super) fn validate_stacks(
    stacks: [&crate::causal::CausalStack; helena_dsp::HAAR_BANDS],
    input: &Tensor<3>,
) -> Result<()> {
    let device = input.device();
    let dtype = input.dtype();
    for stack in stacks {
        stack.validate_placement(&device, dtype)?;
    }
    Ok(())
}

/// Positive bounded gain for additive Haar-code innovation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HaarInnovationGain(NonZeroU16);

impl HaarInnovationGain {
    /// Bind a gain in thousandths, up to unity.
    pub fn from_per_mille(per_mille: u16) -> Result<Self> {
        let per_mille = NonZeroU16::new(per_mille)
            .ok_or_else(|| Error::validation("Haar innovation gain must be positive"))?;
        if per_mille.get() > MAX_INNOVATION_GAIN_PER_MILLE {
            return Err(Error::validation(format!(
                "Haar innovation gain must not exceed {MAX_INNOVATION_GAIN_PER_MILLE} per mille"
            )));
        }
        Ok(Self(per_mille))
    }

    /// Integer thousandths used for stable configuration and reporting.
    pub const fn per_mille(self) -> u16 {
        self.0.get()
    }

    fn scalar(self) -> f64 {
        f64::from(self.per_mille()) / f64::from(MAX_INNOVATION_GAIN_PER_MILLE)
    }
}

/// Positive Haar-code block extent aligned to the accepted carrier clock.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HaarCodeBlockFrames(NonZeroUsize);

impl HaarCodeBlockFrames {
    /// Bind a non-zero block extent containing whole carrier frames.
    pub fn new(frames: usize) -> Result<Self> {
        let frames = NonZeroUsize::new(frames)
            .ok_or_else(|| Error::validation("Haar code block extent must be positive"))?;
        if !frames
            .get()
            .is_multiple_of(super::DETAIL_ADAPTER_CLOCK_EXPANSION)
        {
            return Err(Error::validation(format!(
                "Haar code block extent must be a multiple of {} code frames",
                super::DETAIL_ADAPTER_CLOCK_EXPANSION
            )));
        }
        Ok(Self(frames))
    }

    /// Number of code frames in one block.
    pub const fn get(self) -> usize {
        self.0.get()
    }
}

/// Non-empty set of Haar bands selected for one atomic code operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HaarBandMask(u8);

impl HaarBandMask {
    /// Lowest-sequency band only.
    pub const LOW: Self = Self(1 << 0);
    /// Low-mid band only.
    pub const LOW_MID: Self = Self(1 << 1);
    /// High-mid band only.
    pub const HIGH_MID: Self = Self(1 << 2);
    /// Highest-sequency band only.
    pub const HIGH: Self = Self(1 << 3);
    /// Every band.
    pub const ALL: Self = Self((1 << helena_dsp::HAAR_BANDS) - 1);

    /// Union of two non-empty masks.
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Whether this mask contains `band`.
    pub const fn contains(self, band: helena_dsp::HaarBand) -> bool {
        self.0 & (1 << band.index()) != 0
    }
}

/// Marker for the lowest-sequency Haar band.
#[derive(Clone, Copy, Debug)]
pub enum LowBand {}
/// Marker for the low-mid Haar band.
#[derive(Clone, Copy, Debug)]
pub enum LowMidBand {}
/// Marker for the high-mid Haar band.
#[derive(Clone, Copy, Debug)]
pub enum HighMidBand {}
/// Marker for the highest-sequency Haar band.
#[derive(Clone, Copy, Debug)]
pub enum HighBand {}

/// A tensor branded with its exclusively owned Haar band.
#[derive(Debug)]
pub struct OwnedBandTensor<Band> {
    tensor: Tensor<3>,
    band: PhantomData<Band>,
}

impl<Band> Clone for OwnedBandTensor<Band> {
    fn clone(&self) -> Self {
        Self::new(self.tensor.clone())
    }
}

impl<Band> OwnedBandTensor<Band> {
    /// Brand a `[batch, channels, frames]` tensor with its band.
    pub const fn new(tensor: Tensor<3>) -> Self {
        Self {
            tensor,
            band: PhantomData,
        }
    }

    /// Borrow the backend tensor.
    pub const fn tensor(&self) -> &Tensor<3> {
        &self.tensor
    }

    /// Consume the band wrapper.
    pub fn into_tensor(self) -> Tensor<3> {
        self.tensor
    }
}

/// Four complete band tensors for one fixed-length batch.
///
/// Explicit marker types make missing, duplicate, and reordered band groups
/// unrepresentable at this boundary. Construction additionally checks the shared
/// batch, channel, frame, device, and original-length invariants before model
/// execution.
#[derive(Debug, Clone)]
pub struct BandSignalSet {
    pub(super) original_len: usize,
    pub(super) normalization: HaarNormalizationFingerprint,
    pub(super) low: OwnedBandTensor<LowBand>,
    pub(super) low_mid: OwnedBandTensor<LowMidBand>,
    pub(super) high_mid: OwnedBandTensor<HighMidBand>,
    pub(super) high: OwnedBandTensor<HighBand>,
}

impl BandSignalSet {
    /// Validate a complete single-channel Haar-band batch.
    pub fn new(
        original_len: usize,
        normalization: HaarNormalizationFingerprint,
        low: OwnedBandTensor<LowBand>,
        low_mid: OwnedBandTensor<LowMidBand>,
        high_mid: OwnedBandTensor<HighMidBand>,
        high: OwnedBandTensor<HighBand>,
    ) -> Result<Self> {
        let expected_frames = original_len.div_ceil(helena_dsp::HAAR_DECIMATION);
        let expected = low.tensor.dims();
        if original_len == 0 || expected[0] == 0 || expected[2] == 0 {
            return Err(Error::validation(
                "detail probe batches and represented signals must be non-empty",
            ));
        }
        if expected[1] != 1 || expected[2] != expected_frames {
            return Err(Error::shape(
                vec![expected[0], 1, expected_frames],
                expected.to_vec(),
            ));
        }
        for actual in [
            low_mid.tensor.dims(),
            high_mid.tensor.dims(),
            high.tensor.dims(),
        ] {
            if actual != expected {
                return Err(Error::shape(expected.to_vec(), actual.to_vec()));
            }
        }
        for other in [low_mid.tensor(), high_mid.tensor(), high.tensor()] {
            validate_placement(low.tensor(), other, "detail signal bands")?;
        }
        Ok(Self {
            original_len,
            normalization,
            low,
            low_mid,
            high_mid,
            high,
        })
    }

    /// Exact unpadded waveform length represented by every band.
    pub const fn original_len(&self) -> usize {
        self.original_len
    }

    /// Identity of the per-band statistics that produced these coefficients.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Shared batch size.
    pub fn batch(&self) -> usize {
        self.low.tensor.dims()[0]
    }

    /// Shared quarter-rate frame count.
    pub fn frames(&self) -> usize {
        self.low.tensor.dims()[2]
    }

    /// Device shared by all four band tensors.
    pub fn device(&self) -> Device {
        self.low.tensor.device()
    }

    /// Reject a capability on another device before tensor execution.
    pub fn validate_device(&self, expected: &Device) -> Result<()> {
        validate_device(expected, &self.device(), "detail signal and capability")
    }

    /// Lowest-sequency coefficients.
    pub const fn low(&self) -> &OwnedBandTensor<LowBand> {
        &self.low
    }

    /// Low-mid coefficients.
    pub const fn low_mid(&self) -> &OwnedBandTensor<LowMidBand> {
        &self.low_mid
    }

    /// High-mid coefficients.
    pub const fn high_mid(&self) -> &OwnedBandTensor<HighMidBand> {
        &self.high_mid
    }

    /// Highest-sequency coefficients.
    pub const fn high(&self) -> &OwnedBandTensor<HighBand> {
        &self.high
    }
}

/// Complete band-local code groups emitted by [`crate::detail::HaarDetailProbe::encode`].
///
/// Construction enforces shared shape, device, probe, normalization, and signal
/// identity before the groups can cross a model boundary.
#[derive(Debug, Clone)]
pub struct BandCodeSet {
    pub(super) config: HaarDetailProbeConfig,
    pub(super) original_len: usize,
    pub(super) normalization: HaarNormalizationFingerprint,
    pub(super) low: OwnedBandTensor<LowBand>,
    pub(super) low_mid: OwnedBandTensor<LowMidBand>,
    pub(super) high_mid: OwnedBandTensor<HighMidBand>,
    pub(super) high: OwnedBandTensor<HighBand>,
}

impl BandCodeSet {
    pub(super) fn new(
        config: HaarDetailProbeConfig,
        original_len: usize,
        normalization: HaarNormalizationFingerprint,
        low: Tensor<3>,
        low_mid: Tensor<3>,
        high_mid: Tensor<3>,
        high: Tensor<3>,
    ) -> Result<Self> {
        Self::from_bands(
            config,
            original_len,
            normalization,
            OwnedBandTensor::new(low),
            OwnedBandTensor::new(low_mid),
            OwnedBandTensor::new(high_mid),
            OwnedBandTensor::new(high),
        )
    }

    /// Validate and bind four independently produced code groups.
    pub fn from_bands(
        config: HaarDetailProbeConfig,
        original_len: usize,
        normalization: HaarNormalizationFingerprint,
        low: OwnedBandTensor<LowBand>,
        low_mid: OwnedBandTensor<LowMidBand>,
        high_mid: OwnedBandTensor<HighMidBand>,
        high: OwnedBandTensor<HighBand>,
    ) -> Result<Self> {
        let expected = low.tensor().dims();
        let expected_frames = config.code_frames(original_len)?;
        if expected[0] == 0 || expected[1] != config.code_channels() || expected[2] == 0 {
            return Err(Error::validation(
                "detail codes must be non-empty with the declared per-band width",
            ));
        }
        if expected[2] != expected_frames {
            return Err(Error::shape(
                vec![expected[0], config.code_channels(), expected_frames],
                expected.to_vec(),
            ));
        }
        for actual in [
            low_mid.tensor().dims(),
            high_mid.tensor().dims(),
            high.tensor().dims(),
        ] {
            if actual != expected {
                return Err(Error::shape(expected.to_vec(), actual.to_vec()));
            }
        }
        for other in [low_mid.tensor(), high_mid.tensor(), high.tensor()] {
            validate_placement(low.tensor(), other, "detail code bands")?;
        }
        Ok(Self {
            config,
            original_len,
            normalization,
            low,
            low_mid,
            high_mid,
            high,
        })
    }

    /// Exact waveform length carried from the encoded signal.
    pub const fn original_len(&self) -> usize {
        self.original_len
    }

    /// Identity of the normalization required to interpret these codes.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Exact probe topology required to decode these codes.
    pub const fn config(&self) -> HaarDetailProbeConfig {
        self.config
    }

    /// Code frames per band.
    pub fn frames(&self) -> usize {
        self.low.tensor.dims()[2]
    }

    /// Shared batch size.
    pub fn batch(&self) -> usize {
        self.low.tensor.dims()[0]
    }

    /// Device shared by all four code tensors.
    pub fn device(&self) -> Device {
        self.low.tensor.device()
    }

    /// Reject a capability on another device before tensor execution.
    pub fn validate_device(&self, expected: &Device) -> Result<()> {
        validate_device(expected, &self.device(), "detail codes and capability")
    }

    /// Lowest-sequency code group.
    pub const fn low(&self) -> &OwnedBandTensor<LowBand> {
        &self.low
    }

    /// Low-mid code group.
    pub const fn low_mid(&self) -> &OwnedBandTensor<LowMidBand> {
        &self.low_mid
    }

    /// High-mid code group.
    pub const fn high_mid(&self) -> &OwnedBandTensor<HighMidBand> {
        &self.high_mid
    }

    /// Highest-sequency code group.
    pub const fn high(&self) -> &OwnedBandTensor<HighBand> {
        &self.high
    }

    /// Replace every code coordinate with zero while preserving all identities.
    pub fn zeroed(self) -> Self {
        Self {
            config: self.config,
            original_len: self.original_len,
            normalization: self.normalization,
            low: OwnedBandTensor::new(self.low.into_tensor().zeros_like()),
            low_mid: OwnedBandTensor::new(self.low_mid.into_tensor().zeros_like()),
            high_mid: OwnedBandTensor::new(self.high_mid.into_tensor().zeros_like()),
            high: OwnedBandTensor::new(self.high.into_tensor().zeros_like()),
        }
    }

    /// Replace every code trajectory with its within-window temporal mean.
    pub fn temporal_mean(self) -> Self {
        let frames = self.frames();
        let mean = |tensor: Tensor<3>| tensor.mean_dim(2).repeat_dim(2, frames);
        Self {
            config: self.config,
            original_len: self.original_len,
            normalization: self.normalization,
            low: OwnedBandTensor::new(mean(self.low.into_tensor())),
            low_mid: OwnedBandTensor::new(mean(self.low_mid.into_tensor())),
            high_mid: OwnedBandTensor::new(mean(self.high_mid.into_tensor())),
            high: OwnedBandTensor::new(mean(self.high.into_tensor())),
        }
    }

    /// Zero exactly one owned code group.
    pub fn ablate(mut self, band: helena_dsp::HaarBand) -> Result<Self> {
        if band == helena_dsp::HaarBand::Low {
            self.low = OwnedBandTensor::new(self.low.into_tensor().zeros_like());
        } else if band == helena_dsp::HaarBand::LowMid {
            self.low_mid = OwnedBandTensor::new(self.low_mid.into_tensor().zeros_like());
        } else if band == helena_dsp::HaarBand::HighMid {
            self.high_mid = OwnedBandTensor::new(self.high_mid.into_tensor().zeros_like());
        } else if band == helena_dsp::HaarBand::High {
            self.high = OwnedBandTensor::new(self.high.into_tensor().zeros_like());
        } else {
            return Err(Error::validation("unsupported Haar code band ablation"));
        }
        Ok(self)
    }

    /// Replace selected target bands with bands from one compatible donor.
    pub fn transplant_from(mut self, donor: &Self, mask: HaarBandMask) -> Result<Self> {
        self.validate_donor(donor)?;
        if mask.contains(helena_dsp::HaarBand::Low) {
            self.low = donor.low.clone();
        }
        if mask.contains(helena_dsp::HaarBand::LowMid) {
            self.low_mid = donor.low_mid.clone();
        }
        if mask.contains(helena_dsp::HaarBand::HighMid) {
            self.high_mid = donor.high_mid.clone();
        }
        if mask.contains(helena_dsp::HaarBand::High) {
            self.high = donor.high.clone();
        }
        Ok(self)
    }

    /// Preserve each target block mean while borrowing selected donor fluctuations.
    pub fn transplant_block_innovation_from(
        mut self,
        donor: &Self,
        mask: HaarBandMask,
        block_frames: HaarCodeBlockFrames,
    ) -> Result<Self> {
        self.validate_donor(donor)?;
        let frames = self.frames();
        if !frames.is_multiple_of(block_frames.get()) {
            return Err(Error::validation(format!(
                "Haar code block extent {} must partition the {frames}-frame trajectory",
                block_frames.get()
            )));
        }
        if mask.contains(helena_dsp::HaarBand::Low) {
            self.low = OwnedBandTensor::new(block_innovation(
                self.low.into_tensor(),
                donor.low.tensor(),
                block_frames,
            ));
        }
        if mask.contains(helena_dsp::HaarBand::LowMid) {
            self.low_mid = OwnedBandTensor::new(block_innovation(
                self.low_mid.into_tensor(),
                donor.low_mid.tensor(),
                block_frames,
            ));
        }
        if mask.contains(helena_dsp::HaarBand::HighMid) {
            self.high_mid = OwnedBandTensor::new(block_innovation(
                self.high_mid.into_tensor(),
                donor.high_mid.tensor(),
                block_frames,
            ));
        }
        if mask.contains(helena_dsp::HaarBand::High) {
            self.high = OwnedBandTensor::new(block_innovation(
                self.high.into_tensor(),
                donor.high.tensor(),
                block_frames,
            ));
        }
        Ok(self)
    }

    /// Add selected passage-centered donor trajectories to complete target codes.
    pub fn add_centered_innovation_from(
        mut self,
        donor: &Self,
        mask: HaarBandMask,
        gain: HaarInnovationGain,
    ) -> Result<Self> {
        self.validate_donor(donor)?;
        if mask.contains(helena_dsp::HaarBand::Low) {
            self.low = OwnedBandTensor::new(add_centered_innovation(
                self.low.into_tensor(),
                donor.low.tensor(),
                gain,
            ));
        }
        if mask.contains(helena_dsp::HaarBand::LowMid) {
            self.low_mid = OwnedBandTensor::new(add_centered_innovation(
                self.low_mid.into_tensor(),
                donor.low_mid.tensor(),
                gain,
            ));
        }
        if mask.contains(helena_dsp::HaarBand::HighMid) {
            self.high_mid = OwnedBandTensor::new(add_centered_innovation(
                self.high_mid.into_tensor(),
                donor.high_mid.tensor(),
                gain,
            ));
        }
        if mask.contains(helena_dsp::HaarBand::High) {
            self.high = OwnedBandTensor::new(add_centered_innovation(
                self.high.into_tensor(),
                donor.high.tensor(),
                gain,
            ));
        }
        Ok(self)
    }

    fn validate_donor(&self, donor: &Self) -> Result<()> {
        if self.config != donor.config
            || self.original_len != donor.original_len
            || self.normalization != donor.normalization
        {
            return Err(Error::validation(
                "detail code transplantation requires equal topology, waveform extent, and normalization",
            ));
        }
        validate_placement(self.low.tensor(), donor.low.tensor(), "detail code donors")?;
        let target_shape = self.low.tensor().dims();
        for donor_shape in [
            donor.low.tensor().dims(),
            donor.low_mid.tensor().dims(),
            donor.high_mid.tensor().dims(),
            donor.high.tensor().dims(),
        ] {
            if donor_shape != target_shape {
                return Err(Error::shape(target_shape.to_vec(), donor_shape.to_vec()));
            }
        }
        Ok(())
    }
}

fn add_centered_innovation(
    target: Tensor<3>,
    donor: &Tensor<3>,
    gain: HaarInnovationGain,
) -> Tensor<3> {
    let frames = target.dims()[2];
    let donor_mean = donor.clone().mean_dim(2).repeat_dim(2, frames);
    target + (donor.clone() - donor_mean).mul_scalar(gain.scalar())
}

fn block_innovation(
    target: Tensor<3>,
    donor: &Tensor<3>,
    block_frames: HaarCodeBlockFrames,
) -> Tensor<3> {
    let frames = target.dims()[2];
    let block_frames = block_frames.get();
    let mut blocks = Vec::with_capacity(frames / block_frames);
    for offset in (0..frames).step_by(block_frames) {
        let target_block = target.clone().narrow(2, offset, block_frames);
        let donor_block = donor.clone().narrow(2, offset, block_frames);
        let target_mean = target_block.mean_dim(2).repeat_dim(2, block_frames);
        let donor_mean = donor_block.clone().mean_dim(2).repeat_dim(2, block_frames);
        blocks.push(target_mean + donor_block - donor_mean);
    }
    Tensor::cat(blocks, 2)
}

#[cfg(test)]
mod device_tests {
    use super::validate_device;

    #[test]
    fn shared_device_guard_rejects_distinct_devices() {
        let device = crate::cpu_device();
        assert!(validate_device(&device, &device, "bands").is_ok());
        assert!(validate_device(&device, &device.clone().autodiff(), "bands").is_err());
    }
}
