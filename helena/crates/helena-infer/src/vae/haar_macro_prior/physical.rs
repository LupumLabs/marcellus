use burn::tensor::Tensor;
use helena::{Error, Pcm, Result};
use helena_model::{
    BandSignalSet, HaarMacroAttentionConfig, HaarMacroInnovationSeed, HaarMacroInnovationStream,
    HaarMacroPriorTokenDiagnostics, physical_haar_energy_distance,
};

use super::{HaarMacroPriorCodec, HaarMacroPriorPhysicalEnergyToken};
use crate::vae::haar_detail::signal_set_to_pcm;

pub(super) struct PhysicalSampleBuilder {
    pub(super) seed: u64,
    pub(super) samples: Vec<f32>,
    pub(super) diagnostics: Vec<HaarMacroPriorTokenDiagnostics>,
}

pub(super) fn innovation_streams(seeds: &[u64]) -> Vec<HaarMacroInnovationStream> {
    seeds
        .iter()
        .map(|&seed| HaarMacroInnovationStream::new(HaarMacroInnovationSeed::new(seed)))
        .collect()
}

pub(super) fn sample_builders(
    seeds: &[u64],
    prefix: &Pcm,
    target_tokens: usize,
) -> Result<Vec<PhysicalSampleBuilder>> {
    let suffix_samples = HaarMacroAttentionConfig::default()
        .token_waveform_samples()
        .checked_mul(prefix.layout().channels())
        .and_then(|samples| samples.checked_mul(target_tokens))
        .ok_or_else(|| Error::validation("physical sample output extent overflows usize"))?;
    seeds
        .iter()
        .map(|&seed| {
            let mut samples = prefix.samples().to_vec();
            samples.try_reserve_exact(suffix_samples).map_err(|error| {
                Error::validation(format!("cannot allocate physical sample: {error}"))
            })?;
            Ok(PhysicalSampleBuilder {
                seed,
                samples,
                diagnostics: Vec::with_capacity(target_tokens),
            })
        })
        .collect()
}

pub(super) fn append_physical_token(
    output: &mut Vec<f32>,
    bands: &BandSignalSet,
    codec: &HaarMacroPriorCodec,
    expected_samples: usize,
) -> Result<()> {
    let token = signal_set_to_pcm(
        bands,
        codec.rate,
        codec.layout,
        codec.teacher.normalization_artifact(),
    )?;
    if token.samples().len() != expected_samples {
        return Err(Error::validation(format!(
            "stochastic physical token synthesized to {} samples, expected {expected_samples}",
            token.samples().len()
        )));
    }
    output.extend_from_slice(token.samples());
    Ok(())
}

pub(super) fn physical_energy_token(
    generated: &[BandSignalSet],
    target: &BandSignalSet,
    direct_baseline: &BandSignalSet,
    normalization: &helena_dsp::HaarNormalization,
) -> Result<HaarMacroPriorPhysicalEnergyToken> {
    if generated.len() < 2 {
        return Err(Error::validation(
            "unbiased physical energy score needs at least two samples",
        ));
    }
    let pairs = generated
        .len()
        .checked_mul(generated.len() - 1)
        .and_then(|count| count.checked_div(2))
        .ok_or_else(|| Error::validation("physical energy pair count overflows usize"))?;
    let mut distances = Vec::with_capacity(generated.len() + pairs + 1);
    for sample in generated {
        distances.push(physical_haar_energy_distance(
            sample,
            target,
            normalization,
        )?);
    }
    for left in 0..generated.len() {
        for right in left + 1..generated.len() {
            distances.push(physical_haar_energy_distance(
                &generated[left],
                &generated[right],
                normalization,
            )?);
        }
    }
    distances.push(physical_haar_energy_distance(
        direct_baseline,
        target,
        normalization,
    )?);
    let values = Tensor::cat(distances, 0)
        .try_into_data()
        .map_err(|error| Error::validation(format!("physical energy execution failed: {error}")))?
        .try_into_vec::<f32>()
        .map_err(|error| Error::validation(format!("invalid physical energy data: {error}")))?;
    if values.len() != generated.len() + pairs + 1
        || values
            .iter()
            .any(|value| !value.is_finite() || *value < 0.0)
    {
        return Err(Error::validation(
            "physical energy evaluation produced invalid distances",
        ));
    }
    let target_distance = values[..generated.len()].iter().sum::<f32>() / generated.len() as f32;
    let pair_sum = values[generated.len()..generated.len() + pairs]
        .iter()
        .sum::<f32>();
    let repulsive_distance = pair_sum / (generated.len() * (generated.len() - 1)) as f32;
    let score = target_distance - repulsive_distance;
    let direct_baseline_distance = values[values.len() - 1];
    if !target_distance.is_finite()
        || !repulsive_distance.is_finite()
        || !score.is_finite()
        || !direct_baseline_distance.is_finite()
    {
        return Err(Error::validation(
            "physical energy evaluation produced non-finite components",
        ));
    }
    Ok(HaarMacroPriorPhysicalEnergyToken {
        target_distance,
        repulsive_distance,
        score,
        direct_baseline_distance,
    })
}
