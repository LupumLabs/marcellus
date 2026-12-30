use std::path::Path;

use burn::tensor::{Tensor, TensorData};
use helena::{ChannelLayout, Error, Pcm, RecipeFingerprint, Result, SampleRate};
use helena_dsp::{HAAR_BANDS, HaarBand, HaarBands, HaarFilterbank, HaarNormalization};
use helena_model::{
    BandCodeSet, BandSignalSet, FactorizedPhysicalHaarToken, HaarBandMask, HaarDetailProbe,
    HaarDetailProbeCheckpointMeta, HighBand, HighMidBand, LowBand, LowMidBand, OwnedBandTensor,
    load_haar_detail_probe,
};

use super::{VaeInferenceRuntime, tensor_vec};

mod donor_array;

pub use donor_array::{
    HaarDetailDonorArrayEvaluation, HaarDetailDonorArrayIntervention,
    HaarDetailDonorArrayInterventionSpec, HaarDetailDonorArraySpec, HaarDetailDonorArrayVariation,
};

const BANDS: [HaarBand; HAAR_BANDS] = [
    HaarBand::Low,
    HaarBand::LowMid,
    HaarBand::HighMid,
    HaarBand::High,
];
const MAX_DONOR_VARIATIONS: usize = 32;
const MAX_DONOR_PAIRS_PER_VARIATION: usize = 192;

/// One explicit target/donor relation in an evaluation-only transplantation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HaarDetailDonorPair {
    target: usize,
    donor: usize,
}

impl HaarDetailDonorPair {
    /// Bind distinct target and donor indices. Range validation occurs against the batch.
    pub fn new(target: usize, donor: usize) -> Result<Self> {
        if target == donor {
            return Err(Error::validation(
                "Haar detail donor pair must reference distinct windows",
            ));
        }
        Ok(Self { target, donor })
    }

    /// Target-window index.
    pub const fn target(self) -> usize {
        self.target
    }

    /// Donor-window index.
    pub const fn donor(self) -> usize {
        self.donor
    }
}

/// One bounded band mask applied to an explicit donor-pair denominator.
#[derive(Clone, Debug)]
pub struct HaarDetailDonorVariation {
    mask: HaarBandMask,
    pairs: Vec<HaarDetailDonorPair>,
}

impl HaarDetailDonorVariation {
    /// Create a variation with a non-empty, bounded pair denominator.
    pub fn new(mask: HaarBandMask, pairs: Vec<HaarDetailDonorPair>) -> Result<Self> {
        if pairs.is_empty() || pairs.len() > MAX_DONOR_PAIRS_PER_VARIATION {
            return Err(Error::validation(format!(
                "Haar detail donor variation needs 1..={MAX_DONOR_PAIRS_PER_VARIATION} pairs"
            )));
        }
        Ok(Self { mask, pairs })
    }

    /// Transplanted bands.
    pub const fn mask(&self) -> HaarBandMask {
        self.mask
    }

    /// Ordered target/donor denominator.
    pub fn pairs(&self) -> &[HaarDetailDonorPair] {
        &self.pairs
    }
}

/// Residual waveforms for each requested donor variation, in request order.
pub struct HaarDetailDonorEvaluation {
    variations: Vec<Vec<Pcm>>,
}

impl HaarDetailDonorEvaluation {
    /// Decoded residuals grouped by donor variation.
    pub fn variations(&self) -> &[Vec<Pcm>] {
        &self.variations
    }

    /// Consume the evaluation and return residuals in request order.
    pub fn into_variations(self) -> Vec<Vec<Pcm>> {
        self.variations
    }
}

/// Fixed ownership-control outputs for one held-out Haar detail batch.
pub struct HaarDetailProbeEvaluation {
    identity: Vec<Pcm>,
    zero: Vec<Pcm>,
    temporal_mean: Vec<Pcm>,
    mismatch: Vec<Pcm>,
    band_ablations: [Vec<Pcm>; HAAR_BANDS],
}

impl HaarDetailProbeEvaluation {
    /// Prediction from each window's own code.
    pub fn identity(&self) -> &[Pcm] {
        &self.identity
    }

    /// Prediction after zeroing every code group.
    pub fn zero(&self) -> &[Pcm] {
        &self.zero
    }

    /// Prediction from within-window temporal-mean codes.
    pub fn temporal_mean(&self) -> &[Pcm] {
        &self.temporal_mean
    }

    /// Prediction from the caller-authenticated mismatched code permutation.
    pub fn mismatch(&self) -> &[Pcm] {
        &self.mismatch
    }

    /// Prediction after zeroing one owned code group.
    pub fn band_ablation(&self, band: HaarBand) -> &[Pcm] {
        &self.band_ablations[band.index()]
    }
}

/// Inference adapter for the fixed band-owned Haar probe.
pub struct HaarDetailProbeCodec {
    probe: HaarDetailProbe,
    normalization: HaarNormalization,
    device: burn::tensor::Device,
    rate: SampleRate,
    layout: ChannelLayout,
}

impl HaarDetailProbeCodec {
    /// Bind a loaded probe to its checkpoint normalization and audio layout.
    pub fn new(
        meta: &HaarDetailProbeCheckpointMeta,
        probe: HaarDetailProbe,
        device: burn::tensor::Device,
    ) -> Result<Self> {
        super::runtime::require_inference_device(&device)?;
        helena_model::validate_module_placement(&probe, &device, burn::tensor::DType::F32)?;
        if probe.config() != meta.config {
            return Err(Error::Checkpoint(
                "Haar detail probe topology does not match checkpoint metadata".to_owned(),
            ));
        }
        if probe.normalization() != meta.normalization.fingerprint() {
            return Err(Error::Checkpoint(
                "Haar detail probe normalization does not match checkpoint metadata".to_owned(),
            ));
        }
        Ok(Self {
            rate: SampleRate::try_from(meta.source.vae().config.synth.sample_rate)?,
            layout: ChannelLayout::from_channels(meta.source.vae().config.synth.channels)?,
            normalization: meta.normalization.clone(),
            probe,
            device,
        })
    }

    /// Encode once and evaluate every fixed ownership control.
    pub fn evaluate_batch(
        &self,
        residuals: &[Pcm],
        mismatch_indices: &[usize],
    ) -> Result<HaarDetailProbeEvaluation> {
        validate_mismatch_indices(residuals.len(), mismatch_indices)?;
        let codes = residuals
            .iter()
            .map(|residual| self.encode(residual))
            .collect::<Result<Vec<_>>>()?;
        let identity = self.decode_all(codes.clone())?;
        let zero = self.decode_all(codes.iter().cloned().map(BandCodeSet::zeroed).collect())?;
        let temporal_mean = self.decode_all(
            codes
                .iter()
                .cloned()
                .map(BandCodeSet::temporal_mean)
                .collect(),
        )?;
        let mismatch = self.decode_all(
            mismatch_indices
                .iter()
                .map(|&index| codes[index].clone())
                .collect(),
        )?;
        let mut band_ablations: [Vec<Pcm>; HAAR_BANDS] = std::array::from_fn(|_| Vec::new());
        for band in BANDS {
            band_ablations[band.index()] = self.decode_all(
                codes
                    .iter()
                    .cloned()
                    .map(|codes| codes.ablate(band))
                    .collect::<Result<Vec<_>>>()?,
            )?;
        }
        Ok(HaarDetailProbeEvaluation {
            identity,
            zero,
            temporal_mean,
            mismatch,
            band_ablations,
        })
    }

    /// Transplant selected teacher-code bands while keeping target ordering explicit.
    pub fn evaluate_donor_variations(
        &self,
        residuals: &[Pcm],
        variations: &[HaarDetailDonorVariation],
    ) -> Result<HaarDetailDonorEvaluation> {
        if variations.is_empty() || variations.len() > MAX_DONOR_VARIATIONS {
            return Err(Error::validation(format!(
                "Haar detail donor evaluation needs 1..={MAX_DONOR_VARIATIONS} variations"
            )));
        }
        for variation in variations {
            for pair in variation.pairs() {
                if pair.target() >= residuals.len() || pair.donor() >= residuals.len() {
                    return Err(Error::validation(
                        "Haar detail donor pair index is out of range",
                    ));
                }
            }
        }
        let codes = residuals
            .iter()
            .map(|residual| self.encode(residual))
            .collect::<Result<Vec<_>>>()?;
        let mut decoded = Vec::with_capacity(variations.len());
        for variation in variations {
            let transplanted = variation
                .pairs()
                .iter()
                .map(|pair| {
                    let target = &codes[pair.target()];
                    let donor = &codes[pair.donor()];
                    target.clone().transplant_from(donor, variation.mask())
                })
                .collect::<Result<Vec<_>>>()?;
            decoded.push(self.decode_all(transplanted)?);
        }
        Ok(HaarDetailDonorEvaluation {
            variations: decoded,
        })
    }

    fn encode(&self, residual: &Pcm) -> Result<BandCodeSet> {
        self.probe.encode(normalized_signal_set(
            residual,
            self.rate,
            self.layout,
            &self.normalization,
            &self.device,
        )?)
    }

    fn decode_all(&self, codes: Vec<BandCodeSet>) -> Result<Vec<Pcm>> {
        codes.into_iter().map(|codes| self.decode(codes)).collect()
    }

    fn decode(&self, codes: BandCodeSet) -> Result<Pcm> {
        let bands = self.probe.decode(codes)?;
        signal_set_to_pcm(&bands, self.rate, self.layout, &self.normalization)
    }
}

pub(super) fn signal_set_to_pcm(
    bands: &BandSignalSet,
    rate: SampleRate,
    layout: ChannelLayout,
    normalization: &HaarNormalization,
) -> Result<Pcm> {
    let original_len = bands.original_len();
    let frames = bands.frames();
    let channels = bands.batch();
    if channels != layout.channels() {
        return Err(Error::shape(
            vec![layout.channels(), 1, frames],
            vec![channels, 1, frames],
        ));
    }
    let values = [
        tensor_vec(bands.low().tensor().clone(), "Haar low band")?,
        tensor_vec(bands.low_mid().tensor().clone(), "Haar low-mid band")?,
        tensor_vec(bands.high_mid().tensor().clone(), "Haar high-mid band")?,
        tensor_vec(bands.high().tensor().clone(), "Haar high band")?,
    ];
    let mut channel_samples = Vec::with_capacity(channels);
    for channel in 0..channels {
        let normalized = HaarBands::new(
            original_len,
            std::array::from_fn(|band| {
                values[band][channel * frames..(channel + 1) * frames].to_vec()
            }),
        )
        .map_err(|error| Error::validation(format!("Haar detail output failed: {error}")))?;
        let denormalized = normalization.denormalize(&normalized).map_err(|error| {
            Error::validation(format!("Haar detail denormalization failed: {error}"))
        })?;
        channel_samples.push(HaarFilterbank::synthesize(&denormalized));
    }
    let mut interleaved = Vec::with_capacity(original_len * channels);
    for frame in 0..original_len {
        for channel in &channel_samples {
            interleaved.push(channel[frame]);
        }
    }
    Pcm::new(rate, layout, interleaved)
}

pub(super) fn factorized_physical_token_to_pcm(
    token: &FactorizedPhysicalHaarToken,
    rate: SampleRate,
    layout: ChannelLayout,
) -> Result<Pcm> {
    let original_len = helena_model::HAAR_PHYSICAL_FACTOR_FRAMES * helena_dsp::HAAR_DECIMATION;
    let frames = helena_model::HAAR_PHYSICAL_FACTOR_FRAMES;
    let channels = token.low().tensor().dims()[0];
    let expected = [channels, 1, frames];
    if channels != layout.channels()
        || [
            token.low().tensor().dims(),
            token.low_mid().tensor().dims(),
            token.high_mid().tensor().dims(),
            token.high().tensor().dims(),
        ]
        .into_iter()
        .any(|shape| shape != expected)
    {
        return Err(Error::validation(
            "factorized physical token does not match the output audio layout",
        ));
    }
    let values = [
        tensor_vec(token.low().tensor().clone(), "factorized Haar low band")?,
        tensor_vec(
            token.low_mid().tensor().clone(),
            "factorized Haar low-mid band",
        )?,
        tensor_vec(
            token.high_mid().tensor().clone(),
            "factorized Haar high-mid band",
        )?,
        tensor_vec(token.high().tensor().clone(), "factorized Haar high band")?,
    ];
    let mut channel_samples = Vec::with_capacity(channels);
    for channel in 0..channels {
        let physical = HaarBands::new(
            original_len,
            std::array::from_fn(|band| {
                values[band][channel * frames..(channel + 1) * frames].to_vec()
            }),
        )
        .map_err(|error| Error::validation(format!("factorized Haar output failed: {error}")))?;
        channel_samples.push(HaarFilterbank::synthesize(&physical));
    }
    let mut interleaved = Vec::with_capacity(original_len * channels);
    for frame in 0..original_len {
        for channel in &channel_samples {
            interleaved.push(channel[frame]);
        }
    }
    Pcm::new(rate, layout, interleaved)
}

pub(super) fn normalized_signal_set(
    residual: &Pcm,
    rate: SampleRate,
    layout: ChannelLayout,
    normalization: &HaarNormalization,
    device: &burn::tensor::Device,
) -> Result<BandSignalSet> {
    if residual.rate() != rate || residual.layout() != layout {
        return Err(Error::validation(
            "Haar detail residual does not match the checkpoint audio layout",
        ));
    }
    let original_len = residual.frames();
    let channels = layout.channels();
    let mut values: [Vec<f32>; HAAR_BANDS] = std::array::from_fn(|_| Vec::new());
    for channel in 0..channels {
        let samples = residual.samples()[channel..]
            .iter()
            .step_by(channels)
            .copied()
            .collect::<Vec<_>>();
        let normalized = normalization
            .normalize(&HaarFilterbank::analyze(&samples))
            .map_err(|error| Error::validation(format!("Haar detail analysis failed: {error}")))?;
        for band in BANDS {
            values[band.index()].extend_from_slice(normalized.band(band));
        }
    }
    let frames = original_len.div_ceil(helena_dsp::HAAR_DECIMATION);
    let shape = [channels, 1, frames];
    let tensors =
        values.map(|values| Tensor::<3>::from_data(TensorData::new(values, shape), device));
    BandSignalSet::new(
        original_len,
        normalization.fingerprint(),
        OwnedBandTensor::<LowBand>::new(tensors[0].clone()),
        OwnedBandTensor::<LowMidBand>::new(tensors[1].clone()),
        OwnedBandTensor::<HighMidBand>::new(tensors[2].clone()),
        OwnedBandTensor::<HighBand>::new(tensors[3].clone()),
    )
}

pub(super) fn validate_mismatch_indices(windows: usize, indices: &[usize]) -> Result<()> {
    if windows < 2 || indices.len() != windows {
        return Err(Error::validation(
            "Haar detail mismatch control needs one index per window and at least two windows",
        ));
    }
    let mut seen = vec![false; windows];
    for (target, &source) in indices.iter().enumerate() {
        if source >= windows || source == target || seen[source] {
            return Err(Error::validation(
                "Haar detail mismatch indices must be an in-range derangement",
            ));
        }
        seen[source] = true;
    }
    Ok(())
}

/// Reload a Haar detail probe after authenticating its source checkpoint.
pub fn load_trained_haar_detail_probe_codec_with_runtime(
    checkpoint_dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    source_checkpoint_dir: impl AsRef<Path>,
    runtime: VaeInferenceRuntime,
) -> Result<(HaarDetailProbeCheckpointMeta, HaarDetailProbeCodec)> {
    let checkpoint_dir = checkpoint_dir.as_ref();
    let source_checkpoint_dir = source_checkpoint_dir.as_ref();
    let preflight = HaarDetailProbeCheckpointMeta::load_from_dir(checkpoint_dir)?;
    preflight.provenance.verify_recipe(expected_recipe)?;
    preflight.verify_source_checkpoint(source_checkpoint_dir)?;
    let device = runtime.device()?;
    let (meta, probe) = load_haar_detail_probe(checkpoint_dir, expected_recipe, &device)?;
    let codec = HaarDetailProbeCodec::new(&meta, probe, device)?;
    Ok((meta, codec))
}

#[cfg(test)]
mod tests;
