use std::io::Write;
use std::num::NonZeroUsize;

use helena::{AudioEncoder, Error, Result};
use helena_infer::{VaeInferenceRuntime, load_trained_vae_codec_with_runtime};
use helena_model::VaeCheckpointMeta;

use crate::commands::VaeReconstructArgs;
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, write_json};
use crate::commands::vae_audio_inputs::audio_input_digest_reports;

pub(in crate::commands) mod data;
pub(in crate::commands) mod decode;
mod export;
pub(in crate::commands) mod metrics;
mod report;
mod windows;

use data::{VaeWaveformDataSpec, load_vae_waveform_data};
use decode::decode_attribution_same_shape_batches;
use export::export_reconstruction_pairs;
use metrics::{
    carrier_projection_responsiveness, film_counterfactual_responsiveness,
    reconstruction_responsiveness,
};
use report::{VaeReconstructReportSpec, vae_reconstruct_report};
use windows::reconstruction_window_limit;

/// Export real waveform windows and their trained-VAE reconstructions.
pub(super) fn vae_reconstruct(args: VaeReconstructArgs, stdout: &mut impl Write) -> Result<()> {
    let spec = load_spec(&args.config)?;
    let recipe = parse_recipe_fingerprint(&args.recipe_hash)?;
    let checkpoint_meta = VaeCheckpointMeta::load_from_dir(&args.checkpoint)?;
    checkpoint_meta.provenance.verify_recipe(&recipe)?;
    checkpoint_meta.config.validate()?;
    if checkpoint_meta.config.synth.sample_rate != spec.sample_rate().get() {
        return Err(Error::validation(format!(
            "VAE checkpoint sample_rate {} must match experiment sample_rate {}",
            checkpoint_meta.config.synth.sample_rate,
            spec.sample_rate().get()
        )));
    }

    let runtime = VaeInferenceRuntime::new(args.backend.into(), args.batch_size);
    helena_infer::validate_vae_inference_backend(runtime.backend())?;
    let total_stride = NonZeroUsize::new(checkpoint_meta.config.encoder.total_stride())
        .expect("validated VAE encoder has positive total stride");
    let assembly_limit = reconstruction_window_limit(args.max_windows, args.limit);
    let data = load_vae_waveform_data(
        VaeWaveformDataSpec {
            config_path: &args.config,
            manifest: args.manifest.as_deref(),
            root: args.root.as_deref(),
            audio: &args.audio,
            max_windows: assembly_limit,
            command: "vae-reconstruct",
            purpose: "reconstruction",
        },
        &spec,
        total_stride,
    )?;

    let originals = data.originals(spec.sample_rate(), args.limit)?;
    let (_loaded_meta, codec) =
        load_trained_vae_codec_with_runtime(&args.checkpoint, &recipe, runtime)?;
    let latents = originals
        .iter()
        .map(|pcm| codec.encode(pcm))
        .collect::<Result<Vec<_>>>()?;
    let attributions = decode_attribution_same_shape_batches(
        &codec,
        &latents,
        &originals,
        checkpoint_meta.config.conditioning,
        args.batch_size,
    )?;
    if attributions.len() != originals.len() {
        return Err(Error::validation(format!(
            "VAE reconstruction decode returned {} attribution(s), expected {}",
            attributions.len(),
            originals.len()
        )));
    }
    let reconstructions = attributions
        .iter()
        .map(|attribution| attribution.waveform().clone())
        .collect::<Vec<_>>();

    let pairs =
        export_reconstruction_pairs(&args.out, &originals, &reconstructions, &attributions)?;

    let input_audio = audio_input_digest_reports(data.digests());
    let responsiveness = reconstruction_responsiveness(&originals, &reconstructions)?;
    let film_counterfactual_responsiveness =
        film_counterfactual_responsiveness(&originals, &attributions)?;
    let carrier_projection_responsiveness =
        carrier_projection_responsiveness(&originals, &attributions)?;
    let report = vae_reconstruct_report(VaeReconstructReportSpec {
        checkpoint: &args.checkpoint,
        recipe_hash: args.recipe_hash,
        checkpoint_meta: &checkpoint_meta,
        config: &args.config,
        config_hash: spec.config_fingerprint()?.to_string(),
        channels: originals[0].channels(),
        backend: runtime.backend().as_str(),
        batch_size: runtime.batch_size().get(),
        audio_files: data.audio_files(),
        windows: data.windows(),
        max_windows: args.max_windows,
        responsiveness,
        film_counterfactual_responsiveness,
        carrier_projection_responsiveness,
        input_audio,
        pairs,
    });
    write_json(stdout, &report)
}
