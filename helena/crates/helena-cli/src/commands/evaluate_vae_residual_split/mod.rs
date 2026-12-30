use std::io::Write;
use std::num::NonZeroUsize;

use helena::{AudioEncoder, Error, Pcm, Result};
use helena_infer::{
    VaeDecodeAttribution, VaeInferenceRuntime, load_trained_vae_codec_with_runtime,
};
use helena_model::VaeCheckpointMeta;

use crate::commands::EvaluateVaeResidualSplitArgs;
use crate::commands::evaluate_residual_probe::metrics::{
    attributed_component, named_control_report, target_residuals, waveform_difference,
};
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, path_string, write_json};
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::commands::vae_reconstruct::data::{VaeWaveformDataSpec, load_vae_waveform_data};
use crate::commands::vae_reconstruct::decode::decode_attribution_same_shape_batches;
use crate::reports::{EvaluateVaeResidualSplitReport, VaeResidualSplitAttributionReport};

mod controls;

use controls::{ResidualSplitControl, ResidualSplitLayout, apply_control};

pub(super) fn evaluate_vae_residual_split(
    args: EvaluateVaeResidualSplitArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    if args.max_windows.get() < 2 {
        return Err(Error::validation(
            "evaluate-vae-residual-split needs at least two windows for mismatch controls",
        ));
    }

    let spec = load_spec(&args.config)?;
    let recipe = parse_recipe_fingerprint(&args.recipe_hash)?;
    let checkpoint_meta = VaeCheckpointMeta::load_from_dir(&args.checkpoint)?;
    checkpoint_meta.provenance.verify_recipe(&recipe)?;
    checkpoint_meta.config.validate()?;
    let latent_dim = checkpoint_meta.config.encoder.latent_dim;
    let layout = ResidualSplitLayout::from_encoder_layout(
        checkpoint_meta.config.encoder.latent_layout,
        latent_dim,
    )?;
    if checkpoint_meta.config.synth.sample_rate != spec.sample_rate().get() {
        return Err(Error::validation(format!(
            "VAE checkpoint sample_rate {} must match experiment sample_rate {}",
            checkpoint_meta.config.synth.sample_rate,
            spec.sample_rate().get()
        )));
    }

    let runtime = VaeInferenceRuntime::new(args.backend.into(), args.batch_size);
    helena_infer::validate_vae_inference_backend(runtime.backend())?;
    let (loaded_meta, codec) =
        load_trained_vae_codec_with_runtime(&args.checkpoint, &recipe, runtime)?;
    if serde_json::to_value(&loaded_meta)? != serde_json::to_value(&checkpoint_meta)? {
        return Err(Error::Checkpoint(
            "VAE metadata changed during residual-split evaluator startup".to_owned(),
        ));
    }

    let total_stride = NonZeroUsize::new(checkpoint_meta.config.encoder.total_stride())
        .expect("validated VAE encoder has positive total stride");
    let data = load_vae_waveform_data(
        VaeWaveformDataSpec {
            config_path: &args.config,
            manifest: args.manifest.as_deref(),
            root: args.root.as_deref(),
            audio: &args.audio,
            max_windows: args.max_windows,
            command: "evaluate-vae-residual-split",
            purpose: "residual-split checkpoint-control evaluation",
        },
        &spec,
        total_stride,
    )?;
    let originals = data.originals(spec.sample_rate(), args.max_windows)?;
    if originals.len() < 2 {
        return Err(Error::validation(
            "residual-split checkpoint-control evaluation assembled fewer than two windows",
        ));
    }
    let latents = originals
        .iter()
        .map(|pcm| codec.encode(pcm))
        .collect::<Result<Vec<_>>>()?;

    let evaluations = ResidualSplitControl::ALL
        .into_iter()
        .map(|control| {
            let controlled = apply_control(layout, control, &latents)?;
            let attributions = decode_attribution_same_shape_batches(
                &codec,
                &controlled,
                &originals,
                checkpoint_meta.config.conditioning,
                args.batch_size,
            )?;
            residuals(&attributions)?;
            Ok(ControlEvaluation {
                control,
                attributions,
            })
        })
        .collect::<Result<Vec<_>>>()?;

    let identity = evaluations
        .first()
        .expect("the stable control set starts with identity");
    debug_assert_eq!(identity.control, ResidualSplitControl::Identity);
    let identity_carriers = carriers(&identity.attributions);
    let target_residuals = target_residuals(&originals, &identity_carriers)?;

    let controls = evaluations
        .iter()
        .map(|evaluation| {
            let residuals = residuals(&evaluation.attributions)?;
            let reconstructions = evaluation
                .attributions
                .iter()
                .map(|attribution| attribution.waveform().clone())
                .collect::<Vec<_>>();
            named_control_report(
                evaluation.control.as_str(),
                evaluation.control.definition(),
                &originals,
                &target_residuals,
                &reconstructions,
                &residuals,
            )
        })
        .collect::<Result<Vec<_>>>()?;

    let mut carrier_references = Vec::new();
    let mut controlled_carriers = Vec::new();
    for evaluation in evaluations.iter().skip(1) {
        carrier_references.extend(identity_carriers.iter().cloned());
        controlled_carriers.extend(carriers(&evaluation.attributions));
    }
    let carrier_invariance = waveform_difference(&carrier_references, &controlled_carriers)?;
    let attribution = identity_attribution(&target_residuals, &identity.attributions)?;
    let checkpoint_weights = loaded_meta
        .provenance
        .weights_fingerprint(&args.checkpoint)?;
    let report = EvaluateVaeResidualSplitReport {
        project: spec.project().to_owned(),
        experiment_name: spec.experiment_name().to_owned(),
        backend: args.backend.as_str().to_owned(),
        batch_size: args.batch_size.get(),
        audio_files: data.audio_files(),
        windows: originals.len(),
        max_windows: args.max_windows.get(),
        sample_rate: spec.sample_rate().get(),
        channels: originals[0].channels(),
        checkpoint_dir: path_string(&args.checkpoint),
        recipe_hash: recipe.to_string(),
        checkpoint_run_id: loaded_meta.provenance.run_id.clone(),
        checkpoint_step: loaded_meta.provenance.step,
        checkpoint_weights: checkpoint_weights.to_string(),
        config_hash: spec.config_fingerprint()?.to_string(),
        latent_dim: layout.total_dim(),
        body_latent_dim: layout.body_dim(),
        residual_latent_dim: layout.residual_dim(),
        input_audio: audio_input_digest_reports(data.digests()),
        controls,
        attribution,
        carrier_invariance,
    };
    write_json(stdout, &report)
}

struct ControlEvaluation {
    control: ResidualSplitControl,
    attributions: Vec<VaeDecodeAttribution>,
}

fn carriers(attributions: &[VaeDecodeAttribution]) -> Vec<Pcm> {
    attributions
        .iter()
        .map(|attribution| attribution.carrier().clone())
        .collect()
}

fn residuals(attributions: &[VaeDecodeAttribution]) -> Result<Vec<Pcm>> {
    attributions
        .iter()
        .map(|attribution| {
            attribution.fine_detail().cloned().ok_or_else(|| {
                Error::validation("residual-split checkpoint must expose a fine-detail attribution")
            })
        })
        .collect()
}

fn identity_attribution(
    target_residuals: &[Pcm],
    attributions: &[VaeDecodeAttribution],
) -> Result<VaeResidualSplitAttributionReport> {
    let latent_skip = attributions
        .iter()
        .map(|attribution| {
            attribution.latent_skip().ok_or_else(|| {
                Error::validation("residual-split checkpoint must expose a latent-skip attribution")
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let without_skip = latent_skip
        .iter()
        .map(|attribution| attribution.fine_detail_without_latent_skip().clone())
        .collect::<Vec<_>>();
    let effects = latent_skip
        .iter()
        .map(|attribution| attribution.effect().clone())
        .collect::<Vec<_>>();
    Ok(VaeResidualSplitAttributionReport {
        fine_detail_without_latent_skip: attributed_component(target_residuals, &without_skip)?,
        latent_skip_effect: attributed_component(target_residuals, &effects)?,
    })
}
