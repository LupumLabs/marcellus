use std::io::Write;
use std::num::NonZeroUsize;

use helena::eval::ClusterBootstrap;
use helena::{Error, ExperimentSpec, Pcm, RecipeFingerprint, Result};
use helena_dsp::HaarBand;
use helena_infer::{
    HaarMacroPriorCodec, HaarMacroPriorPhysicalEnergyToken, HaarMacroPriorPhysicalEvaluation,
    HaarMacroPriorRolloutTokens,
};
use helena_model::{HaarMacroPriorCheckpointMeta, HaarMacroStochasticPhysicalSupport};
use helena_train::{HaarMacroAttentionLossTokens, HaarMacroPriorTargetTokens};

use super::{
    EvaluateHaarMacroPriorArgs, HaarDetailEvaluationCoordinate, HaarDetailFrameSplit,
    MacroExcerptLayout, ResidualProbeData, audio_input_digest_reports, export_physical_previews,
    named_control_report, path_string, physical_token_diagnostic_reports, prior_source_report,
    reconstructions, suffixes, write_json,
};
use crate::commands::HaarMacroPriorEvaluationPopulation;
use crate::reports::{
    BootstrapReport, ConfidenceIntervalReport, EvaluateHaarMacroPriorReport,
    HaarMacroPriorDirectBaselineReport, HaarMacroPriorEnergyEstimator,
    HaarMacroPriorEnergyPathReport, HaarMacroPriorPhysicalEnergyReport,
    HaarMacroPriorSampleRmsReport, HaarMacroPriorSynthesisPath,
};

const ENERGY_BOOTSTRAP_RESAMPLES: usize = 4_096;
const ENERGY_BOOTSTRAP_CONFIDENCE: f64 = 0.95;
const ENERGY_BOOTSTRAP_SEED: u64 = 0;

#[allow(clippy::too_many_arguments)]
pub(super) fn evaluate_stochastic_physical(
    args: &EvaluateHaarMacroPriorArgs,
    stdout: &mut impl Write,
    experiment: &ExperimentSpec,
    split: &HaarDetailFrameSplit,
    data: &ResidualProbeData,
    coordinates: &[HaarDetailEvaluationCoordinate],
    layout: MacroExcerptLayout,
    channels: usize,
    originals: &[Pcm],
    carriers: &[Pcm],
    targets: &[Pcm],
    target_tokens: HaarMacroPriorTargetTokens,
    rollout_tokens: HaarMacroPriorRolloutTokens,
    recipe: RecipeFingerprint,
    loaded_meta: HaarMacroPriorCheckpointMeta,
    codec: HaarMacroPriorCodec,
    baseline_recipe: RecipeFingerprint,
    baseline_meta: HaarMacroPriorCheckpointMeta,
    baseline: HaarMacroPriorCodec,
) -> Result<()> {
    let evaluated = targets
        .iter()
        .map(|target| {
            codec.evaluate_stochastic_physical(
                &baseline,
                target,
                rollout_tokens,
                &args.sample_seeds,
            )
        })
        .collect::<Result<Vec<_>>>()?;
    let identities = evaluated
        .iter()
        .map(|item| item.teacher_identity().clone())
        .collect::<Vec<_>>();
    let contextual = evaluated
        .iter()
        .map(|item| item.macro_context().clone())
        .collect::<Vec<_>>();
    let baseline_teacher = evaluated
        .iter()
        .map(|item| item.direct_baseline_teacher_forced().clone())
        .collect::<Vec<_>>();
    let baseline_rollout = evaluated
        .iter()
        .map(|item| item.direct_baseline_autoregressive().clone())
        .collect::<Vec<_>>();
    let (teacher_samples, rollout_samples) =
        collect_physical_samples(&evaluated, &args.sample_seeds)?;
    let loss_tokens = HaarMacroAttentionLossTokens::new(target_tokens.get())?;
    let scored_originals = suffixes(originals, layout, loss_tokens)?;
    let scored_carriers = suffixes(carriers, layout, loss_tokens)?;
    let scored_targets = suffixes(targets, layout, loss_tokens)?;
    let scored_identities = suffixes(&identities, layout, loss_tokens)?;
    let scored_contextual = suffixes(&contextual, layout, loss_tokens)?;
    let scored_baseline_teacher = suffixes(&baseline_teacher, layout, loss_tokens)?;
    let scored_baseline_rollout = suffixes(&baseline_rollout, layout, loss_tokens)?;
    let mut controls = Vec::with_capacity(4 + 2 * args.sample_seeds.len());
    controls.push(named_control_report(
        "four_channel_identity",
        "accepted four-channel teacher over true codes, scored on the rollout suffix",
        &scored_originals,
        &scored_targets,
        &reconstructions(&scored_carriers, &scored_identities)?,
        &scored_identities,
    )?);
    controls.push(named_control_report(
        "macro_context",
        "accepted macro attention over true codes, scored on the rollout suffix",
        &scored_originals,
        &scored_targets,
        &reconstructions(&scored_carriers, &scored_contextual)?,
        &scored_contextual,
    )?);
    controls.push(named_control_report(
        "direct_baseline_teacher_forced",
        "frozen direct-physical checkpoint under each true raw-code prefix",
        &scored_originals,
        &scored_targets,
        &reconstructions(&scored_carriers, &scored_baseline_teacher)?,
        &scored_baseline_teacher,
    )?);
    controls.push(named_control_report(
        "direct_baseline_autoregressive",
        "frozen direct-physical checkpoint with generated raw-code feedback",
        &scored_originals,
        &scored_targets,
        &reconstructions(&scored_carriers, &scored_baseline_rollout)?,
        &scored_baseline_rollout,
    )?);
    for ((seed, teacher), (_, rollout)) in teacher_samples.iter().zip(&rollout_samples) {
        let scored_teacher = suffixes(teacher, layout, loss_tokens)?;
        controls.push(named_control_report(
            &format!("teacher_forced_seed_{seed}"),
            &format!("stochastic physical sample under true prefixes with explicit seed {seed}"),
            &scored_originals,
            &scored_targets,
            &reconstructions(&scored_carriers, &scored_teacher)?,
            &scored_teacher,
        )?);
        let scored_rollout = suffixes(rollout, layout, loss_tokens)?;
        controls.push(named_control_report(
            &format!("prior_seed_{seed}"),
            &format!(
                "{}-token stochastic physical autoregression with explicit seed {seed}",
                target_tokens.get()
            ),
            &scored_originals,
            &scored_targets,
            &reconstructions(&scored_carriers, &scored_rollout)?,
            &scored_rollout,
        )?);
    }
    let normalization = &loaded_meta.source.attention().source.probe().normalization;
    let physical_energy_score = physical_energy_report(
        &evaluated,
        coordinates,
        &teacher_samples,
        &rollout_samples,
        layout,
        loss_tokens,
        normalization,
        loaded_meta
            .config
            .stochastic_physical_support()
            .ok_or_else(|| Error::validation("physical energy report has no output support"))?,
        args,
        baseline_recipe,
        &baseline_meta,
    )?;
    let previews = export_physical_previews(
        args.preview_out.as_deref(),
        coordinates,
        originals,
        carriers,
        &identities,
        &contextual,
        &baseline_teacher,
        &baseline_rollout,
        &teacher_samples,
        &rollout_samples,
    )?;
    let token_diagnostics =
        physical_token_diagnostic_reports(&evaluated, &args.sample_seeds, target_tokens.get())?;
    write_json(
        stdout,
        &EvaluateHaarMacroPriorReport {
            project: experiment.project().to_owned(),
            experiment_name: experiment.experiment_name().to_owned(),
            backend: args.backend.as_str().to_owned(),
            batch_size: args.batch_size.get(),
            audio_files: data.digests().len(),
            evaluation_population: args.evaluation_population,
            excerpts: data.windows(),
            excerpt_samples: layout.samples,
            excerpt_tokens: layout.tokens,
            selection_hop_samples: layout.hop_samples,
            target_tokens: target_tokens.get(),
            context_tokens: layout.tokens - target_tokens.get(),
            scored_samples: layout.scored_samples(loss_tokens),
            sample_seeds: args.sample_seeds.clone(),
            innovation_draw_policy: args.training_learning_contract.innovation_draw_policy(),
            sample_rate: experiment.sample_rate().get(),
            channels,
            training_learning_contract: args.training_learning_contract,
            topology: loaded_meta.config,
            objective: loaded_meta.objective,
            synthesis_path: HaarMacroPriorSynthesisPath::StochasticPhysicalHaar,
            checkpoint_dir: path_string(&args.checkpoint),
            recipe_hash: recipe.to_string(),
            checkpoint_run_id: loaded_meta.provenance.run_id.clone(),
            checkpoint_step: loaded_meta.provenance.step,
            checkpoint_weights: loaded_meta.weights.to_string(),
            source: prior_source_report(
                &loaded_meta.source,
                &args.source_checkpoint,
                &args.teacher_checkpoint,
                &args.attention_checkpoint,
            ),
            frame_split: split.report(&args.split)?,
            input_audio: audio_input_digest_reports(data.digests()),
            controls,
            physical_energy_score: Some(physical_energy_score),
            oracle_gain_shape: None,
            token_diagnostics,
            previews,
        },
    )
}

pub(super) type SeededResiduals = Vec<(u64, Vec<Pcm>)>;

fn collect_physical_samples(
    evaluated: &[HaarMacroPriorPhysicalEvaluation],
    seeds: &[u64],
) -> Result<(SeededResiduals, SeededResiduals)> {
    let mut teacher = seeds
        .iter()
        .copied()
        .map(|seed| (seed, Vec::with_capacity(evaluated.len())))
        .collect::<Vec<_>>();
    let mut rollout = seeds
        .iter()
        .copied()
        .map(|seed| (seed, Vec::with_capacity(evaluated.len())))
        .collect::<Vec<_>>();
    for item in evaluated {
        if item.samples().len() != seeds.len() {
            return Err(Error::validation(
                "physical evaluator returned the wrong sample count",
            ));
        }
        for (index, sample) in item.samples().iter().enumerate() {
            if sample.seed() != seeds[index] {
                return Err(Error::validation(
                    "physical evaluator returned samples out of seed order",
                ));
            }
            teacher[index].1.push(sample.teacher_forced().clone());
            rollout[index].1.push(sample.autoregressive().clone());
        }
    }
    Ok((teacher, rollout))
}

#[allow(clippy::too_many_arguments)]
fn physical_energy_report(
    evaluated: &[HaarMacroPriorPhysicalEvaluation],
    coordinates: &[HaarDetailEvaluationCoordinate],
    teacher_samples: &SeededResiduals,
    rollout_samples: &SeededResiduals,
    layout: MacroExcerptLayout,
    loss_tokens: HaarMacroAttentionLossTokens,
    normalization: &helena_dsp::HaarNormalization,
    support: HaarMacroStochasticPhysicalSupport,
    args: &EvaluateHaarMacroPriorArgs,
    baseline_recipe: RecipeFingerprint,
    baseline_meta: &HaarMacroPriorCheckpointMeta,
) -> Result<HaarMacroPriorPhysicalEnergyReport> {
    let bootstrap = ClusterBootstrap::new(
        NonZeroUsize::new(ENERGY_BOOTSTRAP_RESAMPLES).unwrap(),
        ENERGY_BOOTSTRAP_CONFIDENCE,
        ENERGY_BOOTSTRAP_SEED,
    )?;
    let teacher_forced = energy_path_report(
        evaluated,
        coordinates,
        HaarMacroPriorPhysicalEvaluation::teacher_forced_energy,
        &bootstrap,
    )?;
    let autoregressive = energy_path_report(
        evaluated,
        coordinates,
        HaarMacroPriorPhysicalEvaluation::autoregressive_energy,
        &bootstrap,
    )?;
    let waveform_rms_cap = physical_waveform_rms_cap(normalization, support);
    let teacher_forced_sample_rms = sampled_suffix_rms(teacher_samples, layout, loss_tokens)?;
    let autoregressive_sample_rms = sampled_suffix_rms(rollout_samples, layout, loss_tokens)?;
    let maximum_sampled_suffix_rms = teacher_forced_sample_rms
        .maximum_sampled_suffix_rms
        .max(autoregressive_sample_rms.maximum_sampled_suffix_rms);
    let all_samples_finite = teacher_samples
        .iter()
        .chain(rollout_samples)
        .flat_map(|(_, residuals)| residuals)
        .flat_map(|pcm| pcm.samples())
        .all(|value| value.is_finite());
    let qualification_eligible =
        args.evaluation_population == HaarMacroPriorEvaluationPopulation::HeldOut;
    let qualifies = qualification_eligible
        && teacher_forced.stochastic_minus_direct.hi < 0.0
        && all_samples_finite
        && maximum_sampled_suffix_rms <= waveform_rms_cap * (1.0 + 1e-6);
    Ok(HaarMacroPriorPhysicalEnergyReport {
        estimator: HaarMacroPriorEnergyEstimator::UnbiasedDistinctPairV1,
        bootstrap: BootstrapReport::new(
            ENERGY_BOOTSTRAP_RESAMPLES,
            ENERGY_BOOTSTRAP_CONFIDENCE,
            ENERGY_BOOTSTRAP_SEED,
        ),
        direct_baseline: HaarMacroPriorDirectBaselineReport {
            checkpoint_dir: path_string(
                args.direct_baseline_checkpoint
                    .as_deref()
                    .ok_or_else(|| Error::validation("direct baseline path is missing"))?,
            ),
            recipe_hash: baseline_recipe.to_string(),
            run_id: baseline_meta.provenance.run_id.clone(),
            step: baseline_meta.provenance.step,
            weights: baseline_meta.weights.to_string(),
        },
        teacher_forced,
        autoregressive,
        waveform_rms_cap,
        teacher_forced_sample_rms,
        autoregressive_sample_rms,
        maximum_sampled_suffix_rms,
        all_samples_finite,
        qualification_eligible,
        qualifies,
    })
}

pub(super) fn sampled_suffix_rms(
    samples: &SeededResiduals,
    layout: MacroExcerptLayout,
    loss_tokens: HaarMacroAttentionLossTokens,
) -> Result<HaarMacroPriorSampleRmsReport> {
    let suffixes = samples
        .iter()
        .map(|(_, residuals)| suffixes(residuals, layout, loss_tokens))
        .collect::<Result<Vec<_>>>()?;
    Ok(HaarMacroPriorSampleRmsReport {
        maximum_sampled_suffix_rms: suffixes
            .iter()
            .flatten()
            .map(waveform_rms)
            .fold(0.0_f64, f64::max),
    })
}

fn energy_path_report(
    evaluated: &[HaarMacroPriorPhysicalEvaluation],
    coordinates: &[HaarDetailEvaluationCoordinate],
    select: fn(&HaarMacroPriorPhysicalEvaluation) -> &[HaarMacroPriorPhysicalEnergyToken],
    bootstrap: &ClusterBootstrap,
) -> Result<HaarMacroPriorEnergyPathReport> {
    if evaluated.is_empty()
        || evaluated.len() != coordinates.len()
        || evaluated.iter().any(|item| select(item).is_empty())
    {
        return Err(Error::validation(
            "physical energy report needs matching non-empty cell and token extents",
        ));
    }
    let tokens = evaluated
        .iter()
        .flat_map(&select)
        .copied()
        .collect::<Vec<_>>();
    let mean = |field: fn(HaarMacroPriorPhysicalEnergyToken) -> f32| {
        tokens
            .iter()
            .copied()
            .map(field)
            .map(f64::from)
            .sum::<f64>()
            / tokens.len() as f64
    };
    let mut by_cell = std::collections::BTreeMap::new();
    for (coordinate, item) in coordinates.iter().zip(evaluated) {
        let items = select(item);
        let cell_mean = items
            .iter()
            .map(|token| f64::from(token.score() - token.direct_baseline_distance()))
            .sum::<f64>()
            / items.len() as f64;
        if by_cell
            .insert((coordinate.source_index, coordinate.block_index), cell_mean)
            .is_some()
        {
            return Err(Error::validation(format!(
                "physical energy report has multiple excerpts for evaluation cell {}:{}",
                coordinate.source_index, coordinate.block_index
            )));
        }
    }
    let clusters = by_cell
        .into_values()
        .map(|cell_mean| vec![cell_mean])
        .collect::<Vec<_>>();
    let interval = bootstrap.measure(&clusters)?;
    Ok(HaarMacroPriorEnergyPathReport {
        target_distance: mean(HaarMacroPriorPhysicalEnergyToken::target_distance),
        repulsive_distance: mean(HaarMacroPriorPhysicalEnergyToken::repulsive_distance),
        score: mean(HaarMacroPriorPhysicalEnergyToken::score),
        direct_baseline_score: mean(HaarMacroPriorPhysicalEnergyToken::direct_baseline_distance),
        stochastic_minus_direct: ConfidenceIntervalReport::new(&interval),
    })
}

fn physical_waveform_rms_cap(
    normalization: &helena_dsp::HaarNormalization,
    support: HaarMacroStochasticPhysicalSupport,
) -> f64 {
    let squared = [
        HaarBand::Low,
        HaarBand::LowMid,
        HaarBand::HighMid,
        HaarBand::High,
    ]
    .into_iter()
    .map(|band| {
        let statistics = normalization.band(band);
        (statistics.mean().abs() + f64::from(support.limit()) * statistics.scale()).powi(2)
    })
    .sum::<f64>();
    (squared / 4.0).sqrt()
}

fn waveform_rms(pcm: &Pcm) -> f64 {
    (pcm.samples()
        .iter()
        .map(|&value| f64::from(value).powi(2))
        .sum::<f64>()
        / pcm.samples().len() as f64)
        .sqrt()
}
