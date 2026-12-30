use std::num::NonZeroUsize;

use burn::tensor::Tensor;
use helena::{Error, Pcm, Result};
use helena_dsp::HaarBand;
use helena_model::{
    BandCodeSet, DETAIL_ADAPTER_INPUT_STRIDE, HaarBandMask, HaarCodeBlockFrames, HaarInnovationGain,
};

use super::HaarDetailProbeCodec;

const MAX_DONORS: usize = 16;
const MAX_INTERVENTIONS: usize = 4;
const CODE_DISTANCE_ROUNDING_ULPS: f64 = 64.0;

/// One complete, typed transformation applied to target Haar codes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HaarDetailDonorArrayIntervention {
    /// Replace selected target bands with complete donor trajectories.
    BandTransplant(HaarBandMask),
    /// Preserve target block means and borrow only donor fluctuations.
    BlockInnovation {
        /// Bands whose within-block fluctuations come from the donor.
        mask: HaarBandMask,
        /// Target-anchor block extent on the Haar-code clock.
        block_frames: HaarCodeBlockFrames,
    },
    /// Add a passage-centered donor trajectory to the complete target.
    CenteredInnovation {
        /// Bands receiving additive donor innovation.
        mask: HaarBandMask,
        /// Bounded additive gain.
        gain: HaarInnovationGain,
    },
}

impl HaarDetailDonorArrayIntervention {
    /// Bands modified by this intervention.
    pub const fn mask(self) -> HaarBandMask {
        match self {
            Self::BandTransplant(mask)
            | Self::BlockInnovation { mask, .. }
            | Self::CenteredInnovation { mask, .. } => mask,
        }
    }

    fn apply(self, target: BandCodeSet, donor: &BandCodeSet) -> Result<BandCodeSet> {
        match self {
            Self::BandTransplant(mask) => target.transplant_from(donor, mask),
            Self::BlockInnovation { mask, block_frames } => {
                target.transplant_block_innovation_from(donor, mask, block_frames)
            }
            Self::CenteredInnovation { mask, gain } => {
                target.add_centered_innovation_from(donor, mask, gain)
            }
        }
    }
}

/// Bounded controls for one continuous donor-array diagnostic.
#[derive(Clone, Copy, Debug)]
pub struct HaarDetailDonorArraySpec<'a> {
    masks: &'a [HaarBandMask],
    max_donors: NonZeroUsize,
}

impl<'a> HaarDetailDonorArraySpec<'a> {
    /// Bind a non-empty band-transplant set and an explicit donor resource bound.
    pub fn new(masks: &'a [HaarBandMask], max_donors: NonZeroUsize) -> Result<Self> {
        validate_variation_count(masks.len())?;
        if masks
            .iter()
            .enumerate()
            .any(|(index, mask)| masks[..index].contains(mask))
        {
            return Err(Error::validation(
                "Haar detail donor array band masks must be unique",
            ));
        }
        validate_max_donors(max_donors)?;
        Ok(Self { masks, max_donors })
    }

    /// Ordered band transplants rendered for every donor.
    pub const fn masks(self) -> &'a [HaarBandMask] {
        self.masks
    }

    /// Maximum donor count admitted by the caller.
    pub const fn max_donors(self) -> NonZeroUsize {
        self.max_donors
    }
}

/// Bounded controls for typed continuous donor-array interventions.
#[derive(Clone, Copy, Debug)]
pub struct HaarDetailDonorArrayInterventionSpec<'a> {
    interventions: &'a [HaarDetailDonorArrayIntervention],
    max_donors: NonZeroUsize,
}

impl<'a> HaarDetailDonorArrayInterventionSpec<'a> {
    /// Bind non-empty interventions and an explicit donor resource bound.
    pub fn new(
        interventions: &'a [HaarDetailDonorArrayIntervention],
        max_donors: NonZeroUsize,
    ) -> Result<Self> {
        validate_variation_count(interventions.len())?;
        if interventions
            .iter()
            .enumerate()
            .any(|(index, intervention)| interventions[..index].contains(intervention))
        {
            return Err(Error::validation(
                "Haar detail donor array interventions must be unique",
            ));
        }
        validate_max_donors(max_donors)?;
        Ok(Self {
            interventions,
            max_donors,
        })
    }

    /// Ordered interventions rendered for every donor.
    pub const fn interventions(self) -> &'a [HaarDetailDonorArrayIntervention] {
        self.interventions
    }

    /// Maximum donor count admitted by the caller.
    pub const fn max_donors(self) -> NonZeroUsize {
        self.max_donors
    }
}

/// One intervention rendered against every donor in source order.
pub struct HaarDetailDonorArrayVariation {
    intervention: HaarDetailDonorArrayIntervention,
    donor_code_rms_distances: Vec<f64>,
    candidate_code_rms_distances: Vec<f64>,
    candidate_code_rms_distance_floors: Vec<f64>,
    candidates: Vec<Pcm>,
}

impl HaarDetailDonorArrayVariation {
    /// Transformation used for every donor candidate.
    pub const fn intervention(&self) -> HaarDetailDonorArrayIntervention {
        self.intervention
    }

    /// Bands modified by the intervention.
    pub const fn mask(&self) -> HaarBandMask {
        self.intervention.mask()
    }

    /// RMS target-to-donor code distance over the modified bands.
    pub fn donor_code_rms_distances(&self) -> &[f64] {
        &self.donor_code_rms_distances
    }

    /// RMS target-to-donor code distance over the modified bands.
    pub fn code_rms_distances(&self) -> &[f64] {
        self.donor_code_rms_distances()
    }

    /// RMS target-to-candidate code distance over the modified bands.
    pub fn candidate_code_rms_distances(&self) -> &[f64] {
        &self.candidate_code_rms_distances
    }

    /// Scale-aware f32 rounding floor for each candidate distance.
    pub fn candidate_code_rms_distance_floors(&self) -> &[f64] {
        &self.candidate_code_rms_distance_floors
    }

    /// Decoded candidates in donor order.
    pub fn candidates(&self) -> &[Pcm] {
        &self.candidates
    }

    /// Consume the variation and return candidates in donor order.
    pub fn into_candidates(self) -> Vec<Pcm> {
        self.candidates
    }
}

/// Identity detail and bounded donor variations for one continuous target.
pub struct HaarDetailDonorArrayEvaluation {
    identity: Pcm,
    donor_identities: Vec<Pcm>,
    variations: Vec<HaarDetailDonorArrayVariation>,
}

impl HaarDetailDonorArrayEvaluation {
    /// Target detail decoded without transplantation.
    pub const fn identity(&self) -> &Pcm {
        &self.identity
    }

    /// Each donor detail decoded from its own complete code trajectory.
    pub fn donor_identities(&self) -> &[Pcm] {
        &self.donor_identities
    }

    /// Variations in requested intervention order.
    pub fn variations(&self) -> &[HaarDetailDonorArrayVariation] {
        &self.variations
    }
}

impl HaarDetailProbeCodec {
    /// Encode each long donor once and transplant complete band trajectories.
    pub fn evaluate_donor_array(
        &self,
        target: &Pcm,
        donors: &[Pcm],
        spec: HaarDetailDonorArraySpec<'_>,
    ) -> Result<HaarDetailDonorArrayEvaluation> {
        let interventions = spec
            .masks()
            .iter()
            .copied()
            .map(HaarDetailDonorArrayIntervention::BandTransplant)
            .collect::<Vec<_>>();
        self.evaluate_donor_intervention_array(
            target,
            donors,
            HaarDetailDonorArrayInterventionSpec::new(&interventions, spec.max_donors())?,
        )
    }

    /// Encode each long donor once and apply each typed intervention.
    pub fn evaluate_donor_intervention_array(
        &self,
        target: &Pcm,
        donors: &[Pcm],
        spec: HaarDetailDonorArrayInterventionSpec<'_>,
    ) -> Result<HaarDetailDonorArrayEvaluation> {
        validate_inputs(target, donors, spec.max_donors())?;
        let target_codes = self.encode(target)?;
        let donor_codes = donors
            .iter()
            .map(|donor| self.encode(donor))
            .collect::<Result<Vec<_>>>()?;
        let identity = self.decode(target_codes.clone())?;
        let donor_identities = donor_codes
            .iter()
            .cloned()
            .map(|codes| self.decode(codes))
            .collect::<Result<Vec<_>>>()?;
        let mut variations = Vec::with_capacity(spec.interventions().len());
        for &intervention in spec.interventions() {
            let mut donor_code_rms_distances = Vec::with_capacity(donor_codes.len());
            let mut candidate_code_rms_distances = Vec::with_capacity(donor_codes.len());
            let mut candidate_code_rms_distance_floors = Vec::with_capacity(donor_codes.len());
            let mut candidates = Vec::with_capacity(donor_codes.len());
            for donor in &donor_codes {
                donor_code_rms_distances.push(masked_code_rms_distance(
                    &target_codes,
                    donor,
                    intervention.mask(),
                )?);
                let candidate_codes = intervention.apply(target_codes.clone(), donor)?;
                candidate_code_rms_distances.push(masked_code_rms_distance(
                    &target_codes,
                    &candidate_codes,
                    intervention.mask(),
                )?);
                candidate_code_rms_distance_floors.push(masked_code_rms_distance_floor(
                    &target_codes,
                    donor,
                    intervention.mask(),
                )?);
                candidates.push(self.decode(candidate_codes)?);
            }
            variations.push(HaarDetailDonorArrayVariation {
                intervention,
                donor_code_rms_distances,
                candidate_code_rms_distances,
                candidate_code_rms_distance_floors,
                candidates,
            });
        }
        Ok(HaarDetailDonorArrayEvaluation {
            identity,
            donor_identities,
            variations,
        })
    }
}

fn validate_variation_count(count: usize) -> Result<()> {
    if count == 0 || count > MAX_INTERVENTIONS {
        return Err(Error::validation(format!(
            "Haar detail donor array needs 1..={MAX_INTERVENTIONS} interventions"
        )));
    }
    Ok(())
}

fn validate_max_donors(max_donors: NonZeroUsize) -> Result<()> {
    if max_donors.get() > MAX_DONORS {
        return Err(Error::validation(format!(
            "Haar detail donor array supports at most {MAX_DONORS} donors"
        )));
    }
    Ok(())
}

fn masked_code_rms_distance(
    target: &BandCodeSet,
    donor: &BandCodeSet,
    mask: HaarBandMask,
) -> Result<f64> {
    if target.original_len() != donor.original_len()
        || target.normalization() != donor.normalization()
        || target.batch() != donor.batch()
        || target.frames() != donor.frames()
    {
        return Err(Error::validation(
            "Haar detail code distance requires compatible target and donor codes",
        ));
    }
    let mut squared_distance = 0.0;
    let mut bands = 0usize;
    for band in [
        HaarBand::Low,
        HaarBand::LowMid,
        HaarBand::HighMid,
        HaarBand::High,
    ] {
        if mask.contains(band) {
            let difference = band_tensor(target, band)?.clone() - band_tensor(donor, band)?.clone();
            squared_distance += f64::from(
                difference
                    .square()
                    .mean()
                    .try_into_scalar::<f32>()
                    .map_err(|err| {
                        Error::validation(format!("Haar code measurement failed: {err}"))
                    })?,
            );
            bands += 1;
        }
    }
    let distance = (squared_distance / bands as f64).sqrt();
    if !distance.is_finite() {
        return Err(Error::validation(
            "Haar detail donor code distance must be finite",
        ));
    }
    Ok(distance)
}

fn masked_code_rms_distance_floor(
    target: &BandCodeSet,
    donor: &BandCodeSet,
    mask: HaarBandMask,
) -> Result<f64> {
    let target_scale = masked_code_rms_scale(target, mask)?;
    let donor_scale = masked_code_rms_scale(donor, mask)?;
    Ok(target_scale.max(donor_scale).max(1.0)
        * CODE_DISTANCE_ROUNDING_ULPS
        * f64::from(f32::EPSILON))
}

fn masked_code_rms_scale(codes: &BandCodeSet, mask: HaarBandMask) -> Result<f64> {
    let mut squared_scale = 0.0;
    let mut bands = 0usize;
    for band in [
        HaarBand::Low,
        HaarBand::LowMid,
        HaarBand::HighMid,
        HaarBand::High,
    ] {
        if mask.contains(band) {
            squared_scale += f64::from(
                band_tensor(codes, band)?
                    .clone()
                    .square()
                    .mean()
                    .try_into_scalar::<f32>()
                    .map_err(|err| {
                        Error::validation(format!("Haar code measurement failed: {err}"))
                    })?,
            );
            bands += 1;
        }
    }
    let scale = (squared_scale / bands as f64).sqrt();
    if !scale.is_finite() {
        return Err(Error::validation(
            "Haar detail donor code scale must be finite",
        ));
    }
    Ok(scale)
}

fn band_tensor(codes: &BandCodeSet, band: HaarBand) -> Result<&Tensor<3>> {
    Ok(match band {
        HaarBand::Low => codes.low().tensor(),
        HaarBand::LowMid => codes.low_mid().tensor(),
        HaarBand::HighMid => codes.high_mid().tensor(),
        HaarBand::High => codes.high().tensor(),
        _ => return Err(Error::validation("unsupported Haar code-distance band")),
    })
}

fn validate_inputs(target: &Pcm, donors: &[Pcm], max_donors: NonZeroUsize) -> Result<()> {
    if donors.is_empty() || donors.len() > max_donors.get() {
        return Err(Error::validation(format!(
            "Haar detail donor array needs 1..={} donors",
            max_donors.get()
        )));
    }
    if target.frames() == 0 || !target.frames().is_multiple_of(DETAIL_ADAPTER_INPUT_STRIDE) {
        return Err(Error::validation(format!(
            "Haar detail donor array target extent must be a positive multiple of {DETAIL_ADAPTER_INPUT_STRIDE} waveform frames"
        )));
    }
    for donor in donors {
        if donor.rate() != target.rate()
            || donor.layout() != target.layout()
            || donor.frames() != target.frames()
        {
            return Err(Error::validation(
                "Haar detail donor array requires one target and equal-extent donors on the same audio clock",
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;

    use helena::{ChannelLayout, SampleRate};

    use super::*;

    fn pcm(frames: usize) -> Pcm {
        Pcm::silence(
            SampleRate::try_from(48_000).unwrap(),
            ChannelLayout::Mono,
            frames,
        )
        .unwrap()
    }

    #[test]
    fn spec_bounds_interventions_and_donors() {
        assert!(HaarDetailDonorArraySpec::new(&[], NonZeroUsize::MIN).is_err());
        assert!(
            HaarDetailDonorArrayInterventionSpec::new(
                &[
                    HaarDetailDonorArrayIntervention::BandTransplant(HaarBandMask::LOW),
                    HaarDetailDonorArrayIntervention::BandTransplant(HaarBandMask::LOW_MID),
                    HaarDetailDonorArrayIntervention::BandTransplant(HaarBandMask::HIGH_MID),
                    HaarDetailDonorArrayIntervention::BandTransplant(HaarBandMask::HIGH),
                    HaarDetailDonorArrayIntervention::BandTransplant(HaarBandMask::ALL),
                ],
                NonZeroUsize::MIN,
            )
            .is_err()
        );
        assert!(
            HaarDetailDonorArrayInterventionSpec::new(
                &[
                    HaarDetailDonorArrayIntervention::BandTransplant(HaarBandMask::HIGH),
                    HaarDetailDonorArrayIntervention::BandTransplant(HaarBandMask::HIGH),
                ],
                NonZeroUsize::MIN,
            )
            .is_err()
        );
        assert!(
            HaarDetailDonorArraySpec::new(
                &[HaarBandMask::HIGH],
                NonZeroUsize::new(MAX_DONORS + 1).unwrap(),
            )
            .is_err()
        );
        assert!(
            HaarDetailDonorArraySpec::new(
                &[HaarBandMask::HIGH, HaarBandMask::HIGH],
                NonZeroUsize::MIN,
            )
            .is_err()
        );
    }

    #[test]
    fn input_validation_owns_clock_extent_and_count() {
        let target = pcm(64);
        assert!(validate_inputs(&target, &[], NonZeroUsize::MIN).is_err());
        assert!(validate_inputs(&pcm(63), &[pcm(63)], NonZeroUsize::MIN).is_err());
        assert!(validate_inputs(&target, &[pcm(32)], NonZeroUsize::MIN).is_err());
        assert!(validate_inputs(&target, &[pcm(64)], NonZeroUsize::MIN).is_ok());
    }
}
