use helena::{Error, Result};
use helena_model::HaarMacroPriorConfig;

use crate::commands::{EvaluateHaarMacroPriorArgs, HaarMacroPriorEvaluationPopulation};

use super::{
    COMMAND, HaarDetailEvaluationCoordinate, HaarDetailFrameSplit, MAX_EXCERPTS,
    PHYSICAL_QUALIFICATION_TARGET_TOKENS, PHYSICAL_SAMPLE_ROLLOUTS, SAMPLE_ROLLOUTS,
};

pub(super) fn validate_excerpt_count(max_windows: usize) -> Result<()> {
    if !(3..=MAX_EXCERPTS).contains(&max_windows) {
        return Err(Error::validation(format!(
            "{COMMAND} needs 3..={MAX_EXCERPTS} excerpts"
        )));
    }
    Ok(())
}

pub(super) fn validate_physical_qualification_request(
    config: HaarMacroPriorConfig,
    split: &HaarDetailFrameSplit,
    population: HaarMacroPriorEvaluationPopulation,
    max_windows: usize,
    target_tokens: usize,
) -> Result<()> {
    if config.stochastic_physical_support().is_none() {
        return Ok(());
    }
    if population == HaarMacroPriorEvaluationPopulation::HeldOut {
        let cells = split.evaluation_cell_count()?;
        if max_windows != cells {
            return Err(Error::validation(format!(
                "stochastic physical qualification needs exactly one excerpt for each of {cells} evaluation cells"
            )));
        }
    }
    if target_tokens != PHYSICAL_QUALIFICATION_TARGET_TOKENS {
        return Err(Error::validation(format!(
            "stochastic physical qualification needs exactly {PHYSICAL_QUALIFICATION_TARGET_TOKENS} target tokens per evaluation cell"
        )));
    }
    Ok(())
}

pub(super) fn training_coordinates(
    batches: &[helena_train::WaveformBatch],
) -> Result<Vec<HaarDetailEvaluationCoordinate>> {
    let mut next_cell_by_source = std::collections::BTreeMap::<usize, usize>::new();
    batches
        .iter()
        .map(|batch| {
            let source = batch.source().ok_or_else(|| {
                Error::validation(
                    "macro prior training-population excerpt has no source coordinates",
                )
            })?;
            let end_frame = source
                .start_frame
                .checked_add(batch.frames())
                .ok_or_else(|| Error::validation("macro prior excerpt end overflows usize"))?;
            let next_cell = next_cell_by_source.entry(source.item_index).or_default();
            let coordinate = HaarDetailEvaluationCoordinate {
                source_index: source.item_index,
                block_index: *next_cell,
                start_frame: source.start_frame,
                end_frame,
            };
            *next_cell = next_cell.checked_add(1).ok_or_else(|| {
                Error::validation("macro prior training cell index overflows usize")
            })?;
            Ok(coordinate)
        })
        .collect()
}

pub(super) fn validate_direct_baseline_policy(
    config: HaarMacroPriorConfig,
    args: &EvaluateHaarMacroPriorArgs,
) -> Result<()> {
    let stochastic = config.stochastic_physical_support().is_some();
    let supplied =
        args.direct_baseline_checkpoint.is_some() && args.direct_baseline_recipe_hash.is_some();
    if stochastic != supplied {
        return Err(Error::validation(if stochastic {
            "stochastic physical evaluation requires the direct baseline checkpoint and recipe"
        } else {
            "only stochastic physical evaluation accepts a direct baseline checkpoint"
        }));
    }
    Ok(())
}

pub(super) fn validate_sampling_policy(
    config: HaarMacroPriorConfig,
    sample_seeds: &[u64],
) -> Result<()> {
    if config.stochastic_physical_support().is_some() {
        if sample_seeds.len() != PHYSICAL_SAMPLE_ROLLOUTS {
            return Err(Error::validation(format!(
                "{COMMAND} needs exactly {PHYSICAL_SAMPLE_ROLLOUTS} stochastic physical sample seeds"
            )));
        }
        return validate_distinct_seeds(sample_seeds);
    }
    if !config.supports_sampling() {
        if sample_seeds.is_empty() {
            return Ok(());
        }
        return Err(Error::validation(
            "deterministic macro prior evaluation must omit stochastic sample seeds",
        ));
    }
    if sample_seeds.len() != SAMPLE_ROLLOUTS {
        return Err(Error::validation(format!(
            "{COMMAND} needs exactly {SAMPLE_ROLLOUTS} stochastic sample seeds"
        )));
    }
    validate_distinct_seeds(sample_seeds)
}

fn validate_distinct_seeds(sample_seeds: &[u64]) -> Result<()> {
    for (index, seed) in sample_seeds.iter().enumerate() {
        if sample_seeds[..index].contains(seed) {
            return Err(Error::validation(
                "macro prior stochastic sample seeds must be distinct",
            ));
        }
    }
    Ok(())
}
