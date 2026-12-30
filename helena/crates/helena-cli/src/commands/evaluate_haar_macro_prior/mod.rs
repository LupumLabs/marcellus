use std::io::Write;

use helena::{Error, Pcm, Result};
use helena_data::audio::SegmentFrames;
use helena_infer::{
    HaarMacroPriorRolloutTokens, VaeInferenceRuntime,
    load_trained_haar_macro_prior_codec_with_runtime,
};
use helena_model::{HaarMacroAttentionConfig, HaarMacroPriorCheckpointMeta, HaarMacroPriorConfig};
use helena_train::{
    HaarMacroAttentionLossTokens, HaarMacroPriorTargetTokens, HaarMacroPriorTrainerConfig,
    ResidualProbeCorpusRuntime, freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress,
};

use crate::commands::evaluate_haar_macro_attention::{
    evaluation_coordinates, frozen_waveforms, suffixes,
};
use crate::commands::evaluate_residual_probe::metrics::{
    named_control_report, reconstructions, target_residuals,
};
use crate::commands::haar_detail_split::{HaarDetailEvaluationCoordinate, HaarDetailFrameSplit};
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, path_string, write_json};
use crate::commands::train_haar_detail_probe::validate_source_coverage;
use crate::commands::train_haar_macro_attention::{
    MacroExcerptLayout, validate_source_sample_rate,
};
use crate::commands::train_haar_macro_prior::prior_source_report;
use crate::commands::train_residual_probe::data::{ResidualProbeData, ResidualProbeDataSpec};
use crate::commands::train_residual_probe::progress::StderrResidualProbeCorpusProgress;
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::commands::{EvaluateHaarMacroPriorArgs, HaarMacroPriorEvaluationPopulation};
use crate::reports::{EvaluateHaarMacroPriorReport, HaarMacroPriorSynthesisPath};

mod diagnostics;
mod oracle;
mod policy;
mod previews;
mod stochastic;

#[cfg(test)]
mod tests;

use diagnostics::{physical_token_diagnostic_reports, token_diagnostic_reports};
use oracle::direct_physical_oracle_diagnostics;
use policy::{
    training_coordinates, validate_direct_baseline_policy, validate_excerpt_count,
    validate_physical_qualification_request, validate_sampling_policy,
};
use previews::{export_physical_previews, export_previews};
use stochastic::evaluate_stochastic_physical;
#[cfg(test)]
use stochastic::sampled_suffix_rms;

const COMMAND: &str = "evaluate-haar-macro-prior";
const MAX_EXCERPTS: usize = 18;
const SAMPLE_ROLLOUTS: usize = 3;
const PHYSICAL_SAMPLE_ROLLOUTS: usize = 8;
const PHYSICAL_QUALIFICATION_TARGET_TOKENS: usize = 32;

pub(super) fn evaluate_haar_macro_prior(
    args: EvaluateHaarMacroPriorArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    validate_excerpt_count(args.max_windows.get())?;
    let experiment = load_spec(&args.config)?;
    let recipe = parse_recipe_fingerprint(&args.recipe_hash)?;
    let expected_config = args.training_learning_contract.prior_config();
    let expected_objective = args.training_learning_contract.objective();
    validate_sampling_policy(expected_config, &args.sample_seeds)?;
    validate_direct_baseline_policy(expected_config, &args)?;
    let checkpoint_meta = HaarMacroPriorCheckpointMeta::load_from_dir(&args.checkpoint)?;
    if checkpoint_meta.config != expected_config {
        return Err(Error::Checkpoint(format!(
            "macro prior checkpoint topology {:?} does not match training contract {:?}",
            checkpoint_meta.config.topology(),
            expected_config.topology()
        )));
    }
    if checkpoint_meta.objective != expected_objective {
        return Err(Error::Checkpoint(format!(
            "macro prior checkpoint objective {:?} does not match training contract {:?}",
            checkpoint_meta.objective, expected_objective
        )));
    }
    checkpoint_meta.provenance.verify_recipe(&recipe)?;
    checkpoint_meta
        .source
        .verify_checkpoint(&args.attention_checkpoint)?;
    checkpoint_meta
        .source
        .attention()
        .source
        .verify_checkpoint(&args.teacher_checkpoint)?;
    checkpoint_meta
        .source
        .attention()
        .source
        .probe()
        .verify_source_checkpoint(&args.source_checkpoint)?;
    let source_meta = checkpoint_meta
        .source
        .attention()
        .source
        .probe()
        .source
        .vae();
    validate_source_sample_rate(
        source_meta.config.synth.sample_rate,
        experiment.sample_rate().get(),
    )?;
    let segment_frames = SegmentFrames::new(
        experiment.sample_rate(),
        experiment.target_audio().segmentation().window_seconds(),
        experiment.target_audio().segmentation().overlap_seconds(),
    )?;
    let layout = MacroExcerptLayout::validate(&experiment, &segment_frames)?;
    let target_tokens = HaarMacroPriorTargetTokens::new(args.training_target_tokens.get())?;
    let rollout_tokens = HaarMacroPriorRolloutTokens::new(target_tokens.get())?;
    if target_tokens.get() >= layout.tokens {
        return Err(Error::validation(
            "macro prior evaluation suffix must leave at least one prefix token",
        ));
    }
    let trainer = HaarMacroPriorTrainerConfig::new(experiment.training().learning_rate());
    let split = HaarDetailFrameSplit::load(
        &args.split,
        experiment.sample_rate().get(),
        segment_frames.window_frames(),
        segment_frames.hop_frames(),
    )?;
    validate_physical_qualification_request(
        expected_config,
        &split,
        args.evaluation_population,
        args.max_windows.get(),
        target_tokens.get(),
    )?;
    let recomputed_recipe = split.macro_prior_recipe(
        &experiment,
        &checkpoint_meta.source,
        args.training_learning_contract,
        trainer,
        target_tokens.get(),
        args.training_max_windows.get(),
    )?;
    if recomputed_recipe != recipe {
        return Err(Error::validation(format!(
            "macro split, target suffix, or training cap derives recipe {recomputed_recipe}, but the checkpoint requires {recipe}"
        )));
    }
    let evaluation_regions = match args.evaluation_population {
        HaarMacroPriorEvaluationPopulation::HeldOut => split.evaluation_regions()?,
        HaarMacroPriorEvaluationPopulation::Training => split.training_regions()?,
    };
    let data = ResidualProbeData::load(
        ResidualProbeDataSpec {
            config_path: &args.config,
            manifest: None,
            root: None,
            audio: &args.audio,
            max_windows: args.max_windows,
            command: COMMAND,
            purpose: "macro-prior evaluation",
            regions: Some(&evaluation_regions),
        },
        &experiment,
        source_meta,
        layout.samples,
    )?;
    split.authenticate(data.digests(), data.source_frames())?;
    validate_source_coverage(
        data.batches()
            .iter()
            .map(helena_train::WaveformBatch::source),
        split.source_count(),
        COMMAND,
    )?;
    let coordinates = match args.evaluation_population {
        HaarMacroPriorEvaluationPopulation::HeldOut => {
            evaluation_coordinates(&split, data.batches())?
        }
        HaarMacroPriorEvaluationPopulation::Training => training_coordinates(data.batches())?,
    };
    if expected_config.stochastic_physical_support().is_some()
        && args.evaluation_population == HaarMacroPriorEvaluationPopulation::HeldOut
    {
        split.validate_exact_evaluation_cell_coverage(&coordinates)?;
    }

    let source_runtime = match args.backend {
        crate::commands::VaeDecodeBackend::Cpu => ResidualProbeCorpusRuntime::cpu_parallel(),
        crate::commands::VaeDecodeBackend::Wgpu => {
            ResidualProbeCorpusRuntime::wgpu(args.batch_size)
        }
    };
    let progress = StderrResidualProbeCorpusProgress::for_command(COMMAND, source_runtime);
    let source_recipe = source_meta.provenance.recipe;
    let corpus = freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress(
        &args.source_checkpoint,
        &source_recipe,
        data.batches(),
        source_runtime,
        &progress,
    )?;
    checkpoint_meta
        .source
        .attention()
        .source
        .probe()
        .source
        .verify_loaded_vae(corpus.source_vae(), corpus.source_weights())?;
    let (originals, carriers) = frozen_waveforms(&corpus, experiment.sample_rate())?;
    let targets = target_residuals(&originals, &carriers)?;
    let runtime = VaeInferenceRuntime::new(args.backend.into(), args.batch_size);
    let (loaded_meta, codec) = load_trained_haar_macro_prior_codec_with_runtime(
        &args.checkpoint,
        &recipe,
        expected_config,
        &args.attention_checkpoint,
        &args.teacher_checkpoint,
        &args.source_checkpoint,
        runtime,
    )?;
    if serde_json::to_value(&loaded_meta)? != serde_json::to_value(&checkpoint_meta)? {
        return Err(Error::Checkpoint(
            "macro prior metadata changed during evaluator startup".to_owned(),
        ));
    }
    if loaded_meta.config.stochastic_physical_support().is_some() {
        let baseline_checkpoint = args
            .direct_baseline_checkpoint
            .as_deref()
            .ok_or_else(|| Error::validation("stochastic evaluation baseline is missing"))?;
        let baseline_recipe = parse_recipe_fingerprint(
            args.direct_baseline_recipe_hash
                .as_deref()
                .ok_or_else(|| Error::validation("stochastic baseline recipe is missing"))?,
        )?;
        let (baseline_meta, baseline) = load_trained_haar_macro_prior_codec_with_runtime(
            baseline_checkpoint,
            &baseline_recipe,
            HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1(),
            &args.attention_checkpoint,
            &args.teacher_checkpoint,
            &args.source_checkpoint,
            runtime,
        )?;
        if baseline_meta.objective
            != helena_model::HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
            || serde_json::to_value(&baseline_meta.source)?
                != serde_json::to_value(&loaded_meta.source)?
        {
            return Err(Error::Checkpoint(
                "direct baseline does not match the stochastic source and objective".to_owned(),
            ));
        }
        return evaluate_stochastic_physical(
            &args,
            stdout,
            &experiment,
            &split,
            &data,
            &coordinates,
            layout,
            source_meta.config.synth.channels,
            &originals,
            &carriers,
            &targets,
            target_tokens,
            rollout_tokens,
            recipe,
            loaded_meta,
            codec,
            baseline_recipe,
            baseline_meta,
            baseline,
        );
    }
    let evaluated = targets
        .iter()
        .map(|target| codec.evaluate(target, rollout_tokens, &args.sample_seeds))
        .collect::<Result<Vec<_>>>()?;
    let identities = evaluated
        .iter()
        .map(|item| item.teacher_identity().clone())
        .collect::<Vec<_>>();
    let contextual = evaluated
        .iter()
        .map(|item| item.macro_context().clone())
        .collect::<Vec<_>>();
    let teacher_forced_means = evaluated
        .iter()
        .map(|item| item.teacher_forced_mean().clone())
        .collect::<Vec<_>>();
    let means = evaluated
        .iter()
        .map(|item| item.deterministic_mean().clone())
        .collect::<Vec<_>>();
    let samples = collect_samples(&evaluated, &args.sample_seeds)?;

    let loss_tokens = HaarMacroAttentionLossTokens::new(target_tokens.get())?;
    let scored_originals = suffixes(&originals, layout, loss_tokens)?;
    let scored_carriers = suffixes(&carriers, layout, loss_tokens)?;
    let scored_targets = suffixes(&targets, layout, loss_tokens)?;
    let scored_identities = suffixes(&identities, layout, loss_tokens)?;
    let scored_contextual = suffixes(&contextual, layout, loss_tokens)?;
    let scored_teacher_forced_means = suffixes(&teacher_forced_means, layout, loss_tokens)?;
    let scored_means = suffixes(&means, layout, loss_tokens)?;
    let direct_physical = matches!(
        loaded_meta.config.topology(),
        helena_model::HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1
    );
    let factorized_physical = matches!(
        loaded_meta.config.topology(),
        helena_model::HaarMacroPriorTopology::DeterministicFactorizedPhysicalHaarMlp256V1
    );
    let oracle = direct_physical_oracle_diagnostics(
        loaded_meta.config.topology(),
        &scored_targets,
        &scored_teacher_forced_means,
        HaarMacroAttentionConfig::default().token_waveform_samples(),
    )?;
    let mut controls = Vec::with_capacity(4 + samples.len() + oracle.is_some() as usize * 3);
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
        "teacher_forced_prior_mean",
        if factorized_physical {
            "one-step factorized physical prior means from true raw-code prefixes"
        } else if direct_physical {
            "one-step direct physical prior means from true raw-code prefixes"
        } else {
            "one-step prior means from true prefixes with frozen macro correction"
        },
        &scored_originals,
        &scored_targets,
        &reconstructions(&scored_carriers, &scored_teacher_forced_means)?,
        &scored_teacher_forced_means,
    )?);
    controls.push(named_control_report(
        "prior_mean",
        &if factorized_physical {
            format!(
                "{}-token factorized physical autoregressive prior mean with raw-code feedback",
                target_tokens.get()
            )
        } else if direct_physical {
            format!(
                "{}-token direct physical autoregressive prior mean with raw-code feedback",
                target_tokens.get()
            )
        } else {
            format!(
                "{}-token autoregressive prior mean with frozen macro correction",
                target_tokens.get()
            )
        },
        &scored_originals,
        &scored_targets,
        &reconstructions(&scored_carriers, &scored_means)?,
        &scored_means,
    )?);
    if let Some(oracle) = &oracle {
        for control in oracle.controls() {
            controls.push(named_control_report(
                control.name(),
                control.definition(),
                &scored_originals,
                &scored_targets,
                &reconstructions(&scored_carriers, control.residuals())?,
                control.residuals(),
            )?);
        }
    }
    for (seed, residuals) in &samples {
        let scored = suffixes(residuals, layout, loss_tokens)?;
        controls.push(named_control_report(
            &format!("prior_seed_{seed}"),
            &format!(
                "{}-token stochastic autoregressive prior rollout with explicit seed {seed}",
                target_tokens.get()
            ),
            &scored_originals,
            &scored_targets,
            &reconstructions(&scored_carriers, &scored)?,
            &scored,
        )?);
    }
    let previews = export_previews(
        args.preview_out.as_deref(),
        &coordinates,
        &originals,
        &carriers,
        &identities,
        &contextual,
        &means,
        &samples,
    )?;
    let token_diagnostics =
        token_diagnostic_reports(&evaluated, &args.sample_seeds, target_tokens.get())?;
    let report = EvaluateHaarMacroPriorReport {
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
        channels: source_meta.config.synth.channels,
        training_learning_contract: args.training_learning_contract,
        topology: loaded_meta.config,
        objective: loaded_meta.objective,
        synthesis_path: if factorized_physical {
            HaarMacroPriorSynthesisPath::FactorizedPhysicalHaar
        } else if direct_physical {
            HaarMacroPriorSynthesisPath::DirectPhysicalHaar
        } else {
            HaarMacroPriorSynthesisPath::CorrectedCodeDecoder
        },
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
        physical_energy_score: None,
        oracle_gain_shape: oracle.map(|oracle| oracle.into_report()),
        token_diagnostics,
        previews,
    };
    write_json(stdout, &report)
}

fn collect_samples(
    evaluated: &[helena_infer::HaarMacroPriorEvaluation],
    seeds: &[u64],
) -> Result<Vec<(u64, Vec<Pcm>)>> {
    let mut samples = seeds
        .iter()
        .copied()
        .map(|seed| (seed, Vec::with_capacity(evaluated.len())))
        .collect::<Vec<_>>();
    for item in evaluated {
        if item.samples().len() != seeds.len() {
            return Err(Error::validation(
                "macro prior evaluator returned the wrong sample count",
            ));
        }
        for ((expected_seed, residuals), sample) in samples.iter_mut().zip(item.samples()) {
            if sample.seed() != *expected_seed {
                return Err(Error::validation(
                    "macro prior evaluator returned samples out of seed order",
                ));
            }
            residuals.push(sample.residual().clone());
        }
    }
    Ok(samples)
}
