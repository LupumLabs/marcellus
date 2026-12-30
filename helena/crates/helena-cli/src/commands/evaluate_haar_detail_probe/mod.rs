use std::io::Write;

use helena::{ChannelLayout, Error, Pcm, Result};
use helena_dsp::HaarBand;
use helena_infer::{VaeInferenceRuntime, load_trained_haar_detail_probe_codec_with_runtime};
use helena_model::HaarDetailProbeCheckpointMeta;
use helena_train::{
    ResidualProbeCorpusRuntime, freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress,
};

use crate::commands::EvaluateHaarDetailProbeArgs;
use crate::commands::evaluate_residual_probe::metrics::{
    named_control_report, reconstructions, target_residuals,
};
use crate::commands::haar_detail_preview::{
    HaarDetailDonorPreviewSpec, HaarDetailPreviewControl, HaarDetailPreviewSpec,
    export_haar_detail_donor_previews, export_haar_detail_previews,
};
use crate::commands::haar_detail_split::{HaarDetailEvaluationCoordinate, HaarDetailFrameSplit};
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, path_string, write_json};
use crate::commands::train_residual_probe::data::{ResidualProbeData, ResidualProbeDataSpec};
use crate::commands::train_residual_probe::progress::StderrResidualProbeCorpusProgress;
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::reports::{
    EvaluateHaarDetailProbeReport, HaarDetailMismatchPairReport, ResidualProbeControlReport,
    ResidualProbeSourceReport,
};

mod donor_array;
mod variation;

use donor_array::{DonorArrayRequest, evaluate_and_export_donor_array, prepare_donor_array};
use variation::{DonorLagSweepSpec, evaluate_donor_lag_sweep, validate_requested_lags};

const COMMAND: &str = "evaluate-haar-detail-probe";
const MAX_EVALUATION_WINDOWS: usize = 96;

pub(super) fn evaluate_haar_detail_probe(
    args: EvaluateHaarDetailProbeArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    validate_requested_lags(&args.donor_lag_windows)?;
    let donor_array_request = DonorArrayRequest::new(
        args.donor_array_windows,
        args.donor_array_variants,
        args.donor_array_source_index.unwrap_or(0),
        args.donor_array_block_index.unwrap_or(0),
    )?;
    if args.donor_array_mode.is_some() && !donor_array_request.is_enabled() {
        return Err(Error::validation(
            "--donor-array-mode requires long-form donor-array windows and variants",
        ));
    }
    if (args.donor_array_source_index.is_some() || args.donor_array_block_index.is_some())
        && args.donor_array_windows.is_none()
    {
        return Err(Error::validation(
            "donor-array source and block selectors require long-form donor-array windows and variants",
        ));
    }
    if args.max_windows.get() < 6 {
        return Err(Error::validation(
            "evaluate-haar-detail-probe needs at least six windows to cover two blocks from each source",
        ));
    }
    if args.max_windows.get() > MAX_EVALUATION_WINDOWS {
        return Err(Error::validation(format!(
            "evaluate-haar-detail-probe supports at most {MAX_EVALUATION_WINDOWS} windows"
        )));
    }
    let experiment = load_spec(&args.config)?;
    let recipe = parse_recipe_fingerprint(&args.recipe_hash)?;
    let checkpoint_meta = HaarDetailProbeCheckpointMeta::load_from_dir(&args.checkpoint)?;
    checkpoint_meta.provenance.verify_recipe(&recipe)?;
    checkpoint_meta.verify_source_checkpoint(&args.source_checkpoint)?;
    if checkpoint_meta.source.vae().config.synth.sample_rate != experiment.sample_rate().get() {
        return Err(Error::validation(format!(
            "Haar detail source sample rate {} does not match experiment sample rate {}",
            checkpoint_meta.source.vae().config.synth.sample_rate,
            experiment.sample_rate().get()
        )));
    }
    let segmentation = experiment.target_audio().segmentation();
    let segment_frames = helena_data::audio::SegmentFrames::new(
        experiment.sample_rate(),
        segmentation.window_seconds(),
        segmentation.overlap_seconds(),
    )?;
    let split = HaarDetailFrameSplit::load(
        &args.split,
        experiment.sample_rate().get(),
        segment_frames.window_frames(),
        segment_frames.hop_frames(),
    )?;
    let recomputed_recipe = split.recipe(
        &experiment,
        &checkpoint_meta.source,
        args.training_max_windows.get(),
        checkpoint_meta.config,
        checkpoint_meta.objective,
    )?;
    if recomputed_recipe != recipe {
        return Err(Error::validation(format!(
            "Haar detail frame split and training window cap derive recipe {recomputed_recipe}, but the checkpoint requires {recipe}"
        )));
    }
    let evaluation_regions = split.evaluation_regions()?;
    let data = ResidualProbeData::load(
        ResidualProbeDataSpec {
            config_path: &args.config,
            manifest: None,
            root: None,
            audio: &args.audio,
            max_windows: args.max_windows,
            command: COMMAND,
            purpose: "Haar detail probe evaluation",
            regions: Some(&evaluation_regions),
        },
        &experiment,
        checkpoint_meta.source.vae(),
        checkpoint_meta.config.block_samples(),
    )?;
    split.authenticate(data.digests(), data.source_frames())?;
    let donor_array_input = prepare_donor_array(
        donor_array_request,
        &split,
        &args.audio,
        data.digests(),
        experiment.sample_rate(),
        segment_frames.window_frames().get(),
    )?;
    let coordinates = evaluation_coordinates(&split, data.batches())?;
    let mismatch_indices = mismatch_derangement(&coordinates, split.source_count())?;

    let corpus_runtime = match args.backend {
        crate::commands::VaeDecodeBackend::Cpu => ResidualProbeCorpusRuntime::cpu_parallel(),
        crate::commands::VaeDecodeBackend::Wgpu => {
            ResidualProbeCorpusRuntime::wgpu(args.batch_size)
        }
    };
    let freeze_progress = StderrResidualProbeCorpusProgress::for_command(COMMAND, corpus_runtime);
    let base_windows = data.windows();
    let mut freeze_batches = data.batches().to_vec();
    if let Some(input) = &donor_array_input {
        freeze_batches.extend_from_slice(input.batches());
    }
    let corpus = freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress(
        &args.source_checkpoint,
        &checkpoint_meta.source.vae().provenance.recipe,
        &freeze_batches,
        corpus_runtime,
        &freeze_progress,
    )?;
    let (mut originals, mut carriers) = frozen_waveforms(&corpus, experiment.sample_rate())?;
    let donor_array_originals = originals.split_off(base_windows);
    let donor_array_carriers = carriers.split_off(base_windows);
    let donor_array_residuals = target_residuals(&donor_array_originals, &donor_array_carriers)?;
    let target_residuals = target_residuals(&originals, &carriers)?;
    let runtime = VaeInferenceRuntime::new(args.backend.into(), args.batch_size);
    let (loaded_meta, codec) = load_trained_haar_detail_probe_codec_with_runtime(
        &args.checkpoint,
        &recipe,
        &args.source_checkpoint,
        runtime,
    )?;
    if serde_json::to_value(&loaded_meta)? != serde_json::to_value(&checkpoint_meta)? {
        return Err(Error::Checkpoint(
            "Haar detail metadata changed during evaluator startup".to_owned(),
        ));
    }
    let evaluated = codec.evaluate_batch(&target_residuals, &mismatch_indices)?;
    let mut controls = Vec::with_capacity(8);
    push_control(
        &mut controls,
        "identity",
        "held-out detail code decoded with its own carrier and target",
        &originals,
        &carriers,
        &target_residuals,
        evaluated.identity(),
    )?;
    push_control(
        &mut controls,
        "zero",
        "all four held-out code groups replaced by zero",
        &originals,
        &carriers,
        &target_residuals,
        evaluated.zero(),
    )?;
    push_control(
        &mut controls,
        "temporal_mean",
        "each code coordinate replaced by its within-window temporal mean",
        &originals,
        &carriers,
        &target_residuals,
        evaluated.temporal_mean(),
    )?;
    push_control(
        &mut controls,
        "mismatched_cross_block",
        "detail code replaced by a same-source code from a distinct evaluation block",
        &originals,
        &carriers,
        &target_residuals,
        evaluated.mismatch(),
    )?;
    for (band, name) in [
        (HaarBand::Low, "ablate_low"),
        (HaarBand::LowMid, "ablate_low_mid"),
        (HaarBand::HighMid, "ablate_high_mid"),
        (HaarBand::High, "ablate_high"),
    ] {
        push_control(
            &mut controls,
            name,
            "one owned Haar code group replaced by zero",
            &originals,
            &carriers,
            &target_residuals,
            evaluated.band_ablation(band),
        )?;
    }
    let donor_evaluation = evaluate_donor_lag_sweep(
        &codec,
        DonorLagSweepSpec {
            coordinates: &coordinates,
            source_count: split.source_count(),
            lags: &args.donor_lag_windows,
            rate: experiment.sample_rate(),
            originals: &originals,
            carriers: &carriers,
            target_residuals: &target_residuals,
            identity_residuals: evaluated.identity(),
            zero_residuals: evaluated.zero(),
        },
    )?;
    let preview_controls = [
        HaarDetailPreviewControl {
            name: "identity",
            residuals: evaluated.identity(),
        },
        HaarDetailPreviewControl {
            name: "zero",
            residuals: evaluated.zero(),
        },
        HaarDetailPreviewControl {
            name: "temporal-mean",
            residuals: evaluated.temporal_mean(),
        },
        HaarDetailPreviewControl {
            name: "mismatched-cross-block",
            residuals: evaluated.mismatch(),
        },
        HaarDetailPreviewControl {
            name: "ablate-low",
            residuals: evaluated.band_ablation(HaarBand::Low),
        },
        HaarDetailPreviewControl {
            name: "ablate-low-mid",
            residuals: evaluated.band_ablation(HaarBand::LowMid),
        },
        HaarDetailPreviewControl {
            name: "ablate-high-mid",
            residuals: evaluated.band_ablation(HaarBand::HighMid),
        },
        HaarDetailPreviewControl {
            name: "ablate-high",
            residuals: evaluated.band_ablation(HaarBand::High),
        },
    ];
    let previews = export_haar_detail_previews(HaarDetailPreviewSpec {
        out: args.preview_out.as_deref(),
        source_count: split.source_count(),
        coordinates: &coordinates,
        originals: &originals,
        carriers: &carriers,
        controls: &preview_controls,
    })?;
    let donor_previews = export_haar_detail_donor_previews(HaarDetailDonorPreviewSpec {
        out: args.preview_out.as_deref(),
        source_count: split.source_count(),
        rate: experiment.sample_rate(),
        coordinates: &coordinates,
        originals: &originals,
        carriers: &carriers,
        identity_residuals: evaluated.identity(),
        lags: &donor_evaluation.previews,
    })?;
    let donor_array = match donor_array_input {
        Some(input) => Some(evaluate_and_export_donor_array(
            input,
            args.donor_array_mode.unwrap_or_default(),
            args.preview_out
                .as_deref()
                .expect("donor array arguments require a preview output"),
            &codec,
            &donor_array_originals,
            &donor_array_carriers,
            &donor_array_residuals,
        )?),
        None => None,
    };

    let checkpoint_weights = loaded_meta
        .provenance
        .weights_fingerprint(&args.checkpoint)?;
    let source = loaded_meta.source.vae();
    let report = EvaluateHaarDetailProbeReport {
        project: experiment.project().to_owned(),
        experiment_name: experiment.experiment_name().to_owned(),
        backend: args.backend.as_str().to_owned(),
        topology: loaded_meta.config,
        objective: loaded_meta.objective,
        batch_size: args.batch_size.get(),
        audio_files: data.digests().len(),
        windows: data.windows(),
        max_windows: args.max_windows.get(),
        training_max_windows: args.training_max_windows.get(),
        sample_rate: experiment.sample_rate().get(),
        channels: source.config.synth.channels,
        checkpoint_dir: path_string(&args.checkpoint),
        recipe_hash: recipe.to_string(),
        checkpoint_run_id: loaded_meta.provenance.run_id.clone(),
        checkpoint_step: loaded_meta.provenance.step,
        checkpoint_weights: checkpoint_weights.to_string(),
        normalization_fingerprint: loaded_meta.normalization.fingerprint().to_string(),
        source: ResidualProbeSourceReport {
            checkpoint_dir: path_string(&args.source_checkpoint),
            recipe_hash: source.provenance.recipe.to_string(),
            run_id: source.provenance.run_id.clone(),
            step: source.provenance.step,
            weights_file: path_string(&source.provenance.weights_file),
            weights_fingerprint: loaded_meta.source.weights().to_string(),
        },
        frame_split: split.report(&args.split)?,
        input_audio: audio_input_digest_reports(data.digests()),
        mismatch_pairs: mismatch_reports(&coordinates, &mismatch_indices),
        controls,
        donor_lag_sweep: donor_evaluation.reports,
        previews,
        donor_previews,
        donor_array,
    };
    write_json(stdout, &report)
}

pub(super) fn evaluation_coordinates(
    split: &HaarDetailFrameSplit,
    batches: &[helena_train::WaveformBatch],
) -> Result<Vec<HaarDetailEvaluationCoordinate>> {
    batches
        .iter()
        .map(|batch| {
            let source = batch.source().ok_or_else(|| {
                Error::validation("Haar detail evaluation window has no source coordinates")
            })?;
            let end_frame = source
                .start_frame
                .checked_add(batch.frames())
                .ok_or_else(|| Error::validation("evaluation window end overflows usize"))?;
            split.evaluation_coordinate(source.item_index, source.start_frame, end_frame)
        })
        .collect()
}

pub(super) fn mismatch_derangement(
    coordinates: &[HaarDetailEvaluationCoordinate],
    source_count: usize,
) -> Result<Vec<usize>> {
    let mut output = vec![usize::MAX; coordinates.len()];
    for source_index in 0..source_count {
        let mut by_block = std::collections::BTreeMap::<usize, Vec<usize>>::new();
        for (index, coordinate) in coordinates.iter().enumerate() {
            if coordinate.source_index == source_index {
                by_block
                    .entry(coordinate.block_index)
                    .or_default()
                    .push(index);
            }
        }
        let total = by_block.values().map(Vec::len).sum::<usize>();
        let largest = by_block.values().map(Vec::len).max().unwrap_or(0);
        if by_block.len() < 2 || largest > total / 2 {
            return Err(Error::validation(format!(
                "Haar detail mismatch needs balanced windows from at least two evaluation blocks for source {source_index}; increase --max-windows"
            )));
        }
        let ordered = by_block.into_values().flatten().collect::<Vec<_>>();
        for (position, &target) in ordered.iter().enumerate() {
            output[target] = ordered[(position + largest) % ordered.len()];
        }
    }
    if output.contains(&usize::MAX) {
        return Err(Error::validation(
            "Haar detail mismatch did not cover every evaluation window",
        ));
    }
    for (target, &code) in output.iter().enumerate() {
        if coordinates[target].source_index != coordinates[code].source_index
            || coordinates[target].block_index == coordinates[code].block_index
        {
            return Err(Error::validation(
                "Haar detail mismatch construction violated source or block ownership",
            ));
        }
    }
    Ok(output)
}

fn frozen_waveforms(
    corpus: &helena_train::FrozenResidualProbeCorpus,
    sample_rate: helena::SampleRate,
) -> Result<(Vec<Pcm>, Vec<Pcm>)> {
    let mut originals = Vec::with_capacity(corpus.batches().len());
    let mut carriers = Vec::with_capacity(corpus.batches().len());
    for batch in corpus.batches() {
        let layout = ChannelLayout::from_channels(batch.channels() as usize)?;
        originals.push(Pcm::new(sample_rate, layout, batch.target().to_vec())?);
        carriers.push(Pcm::new(sample_rate, layout, batch.carrier().to_vec())?);
    }
    Ok((originals, carriers))
}

pub(super) fn push_control(
    reports: &mut Vec<ResidualProbeControlReport>,
    name: &str,
    definition: &str,
    originals: &[Pcm],
    carriers: &[Pcm],
    target_residuals: &[Pcm],
    predicted_residuals: &[Pcm],
) -> Result<()> {
    let reconstructed = reconstructions(carriers, predicted_residuals)?;
    reports.push(named_control_report(
        name,
        definition,
        originals,
        target_residuals,
        &reconstructed,
        predicted_residuals,
    )?);
    Ok(())
}

pub(super) fn mismatch_reports(
    coordinates: &[HaarDetailEvaluationCoordinate],
    mismatch_indices: &[usize],
) -> Vec<HaarDetailMismatchPairReport> {
    mismatch_indices
        .iter()
        .enumerate()
        .map(|(target_index, &code_index)| HaarDetailMismatchPairReport {
            target_index,
            target_source: coordinates[target_index].source_index,
            target_block: coordinates[target_index].block_index,
            code_index,
            code_source: coordinates[code_index].source_index,
            code_block: coordinates[code_index].block_index,
        })
        .collect()
}

#[cfg(test)]
mod tests;
