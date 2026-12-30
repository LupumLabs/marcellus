use std::io::Write;
use std::num::{NonZeroU32, NonZeroUsize};

use helena::{
    ChannelLayout, Continuous, Error, Fingerprint, Latent, RawExperimentConfig, Result, TimeBase,
};
use helena_infer::{
    VaeInferenceRuntime, load_trained_vae_codec_with_runtime_and_weights_fingerprint,
};
use helena_model::VaeCheckpointMeta;

use crate::commands::VaeExportLatentsArgs;
use crate::commands::shared::{parse_config_bytes, parse_recipe_fingerprint, write_json};
use crate::reports::{CodecEvidenceAssessment, VaeLatentExportCliReport};

mod artifact;
mod encode;
mod input;
mod paths;
mod plan;

use artifact::stage_export;
use encode::encode_plan;
use input::{AudioRoot, read_bounded_input};
use paths::{AbsoluteUtf8PathBuf, ExportPaths};
use plan::{InputPlan, MAX_PLAN_BYTES, Population, SequencePlan};

const METHOD: &str = "vae_continuous_latent_export_v1";
const MAX_CODEC_EVIDENCE_BYTES: u64 = 16 << 20;
const MAX_EXPERIMENT_CONFIG_BYTES: u64 = 1 << 20;
const MAX_LATENT_VALUES: usize = 16 << 20;
const MAX_HISTORY_FRAMES: usize = 32;
const MAX_REGRESSION_FEATURES: usize = 2_048;
const MAX_HISTORY_MATRIX_ELEMENTS: usize = 8 << 20;
const MAX_ENCODER_ACTIVATION_ELEMENTS: usize = 64 << 20;
const MAX_ENCODER_MULTIPLY_ACCUMULATES_PER_SEQUENCE: u64 = 16 << 30;
const MAX_ENCODER_MULTIPLY_ACCUMULATES_PER_EXPORT: u64 = 64 << 30;

pub(super) fn vae_export_latents(
    args: VaeExportLatentsArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    require_export_filesystem_capabilities()?;
    let paths = ExportPaths::resolve(&args)?;
    reject_existing_output(&paths.out)?;

    let config_input = read_bounded_input(
        paths.config.as_path(),
        MAX_EXPERIMENT_CONFIG_BYTES,
        "VAE latent export experiment config",
    )?;
    let raw_config: RawExperimentConfig = parse_config_bytes(
        paths.config.as_path(),
        config_input.bytes(),
        "VAE latent export experiment config",
    )?;
    let experiment = raw_config.resolve()?;
    let recipe = parse_recipe_fingerprint(&args.recipe_hash)?;
    let plan_input = read_bounded_input(
        paths.plan.as_path(),
        MAX_PLAN_BYTES,
        "VAE latent export plan",
    )?;
    let plan = InputPlan::parse(paths.plan.as_path(), plan_input.bytes())?;
    debug_assert_eq!(plan.fingerprint(), plan_input.fingerprint());
    let codec_evidence = read_bounded_input(
        paths.codec_evidence.as_path(),
        MAX_CODEC_EVIDENCE_BYTES,
        "VAE codec evidence",
    )?;

    // Fail the untrusted topology and full-sequence activation footprint before
    // allocating model parameters. The loader repeats these gates on the exact
    // metadata held beside the weights it opens.
    let preflight_meta = VaeCheckpointMeta::load_from_dir(paths.checkpoint.as_path())?;
    preflight_meta.provenance.verify_recipe(&recipe)?;
    preflight_meta.config.validate()?;
    validate_checkpoint_rate(&preflight_meta, experiment.sample_rate().get())?;
    ExportShape::new(&plan, &preflight_meta)?;
    let preflight_metadata_fingerprint = Fingerprint::of(&preflight_meta)?;

    let runtime = VaeInferenceRuntime::new(
        args.backend.into(),
        NonZeroUsize::new(1).expect("one is nonzero"),
    );
    let (checkpoint_meta, codec, weights_fingerprint) =
        load_trained_vae_codec_with_runtime_and_weights_fingerprint(
            paths.checkpoint.as_path(),
            &recipe,
            runtime,
        )?;
    validate_checkpoint_rate(&checkpoint_meta, experiment.sample_rate().get())?;
    let shape = ExportShape::new(&plan, &checkpoint_meta)?;
    let checkpoint_metadata_fingerprint = Fingerprint::of(&checkpoint_meta)?;
    if checkpoint_metadata_fingerprint != preflight_metadata_fingerprint {
        return Err(Error::validation(
            "VAE checkpoint metadata changed between resource preflight and weights load",
        ));
    }
    let codec_artifact_fingerprint =
        Fingerprint::combine(&[checkpoint_metadata_fingerprint, weights_fingerprint]);

    let audio_root = AudioRoot::open(paths.audio_root.as_path())?;
    let prepared = encode_plan(
        &plan,
        &shape,
        &audio_root,
        experiment.sample_rate(),
        &checkpoint_meta,
        &codec,
    )?;
    let staged = stage_export(
        &paths.out,
        prepared.sequences,
        codec_artifact_fingerprint,
        codec_evidence.fingerprint(),
    )?;
    let manifest_fingerprint = staged.manifest_fingerprint();

    let report = VaeLatentExportCliReport {
        method: METHOD,
        codec_evidence_assessment: CodecEvidenceAssessment::NotPerformed,
        checkpoint: paths.checkpoint.as_str().to_owned(),
        backend: runtime.backend().as_str().to_owned(),
        checkpoint_run_id: checkpoint_meta.provenance.run_id.clone(),
        checkpoint_step: checkpoint_meta.provenance.step,
        recipe_hash: recipe.to_string(),
        checkpoint_metadata_fingerprint,
        weights_fingerprint,
        codec_artifact_fingerprint,
        codec_evidence: paths.codec_evidence.as_str().to_owned(),
        codec_evidence_fingerprint: codec_evidence.fingerprint(),
        config: paths.config.as_str().to_owned(),
        config_hash: experiment.config_fingerprint()?.to_string(),
        plan: paths.plan.as_str().to_owned(),
        plan_fingerprint: plan.fingerprint(),
        audio_root: paths.audio_root.as_str().to_owned(),
        region_coordinate_space: "experiment_sample_rate_frames_after_resampling",
        sample_rate: experiment.sample_rate().get(),
        channels: shape.channels,
        audio_frames_per_sequence: shape.audio_frames,
        latent_frames_per_sequence: shape.latent_frames,
        latent_dim: shape.latent_dim,
        latent_stride: shape.time_base.stride().get(),
        total_latent_values: shape.total_values,
        input_audio: prepared.input_audio,
        output_directory: paths.out.as_str().to_owned(),
        manifest: staged.manifest().as_str().to_owned(),
        manifest_fingerprint,
        export_report: staged.export_report().as_str().to_owned(),
        completed_marker: staged.completed_marker().as_str().to_owned(),
        sequences: staged.sequences().to_vec(),
    };
    staged.publish(&report)?;
    write_json(stdout, &report)
}

#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
fn require_export_filesystem_capabilities() -> Result<()> {
    Ok(())
}

#[cfg(not(any(target_os = "macos", target_os = "android", target_os = "linux")))]
fn require_export_filesystem_capabilities() -> Result<()> {
    Err(Error::Unsupported(
        "VAE latent export requires descriptor-relative directory capabilities on macOS, Linux, or Android"
            .to_owned(),
    ))
}

fn reject_existing_output(output: &AbsoluteUtf8PathBuf) -> Result<()> {
    if output.as_path().try_exists()? {
        return Err(Error::validation(format!(
            "refusing to overwrite existing VAE latent export directory: {}",
            output.as_str()
        )));
    }
    Ok(())
}

fn validate_checkpoint_rate(meta: &VaeCheckpointMeta, expected: u32) -> Result<()> {
    if meta.config.synth.sample_rate != expected {
        return Err(Error::validation(format!(
            "VAE checkpoint sample_rate {} must match experiment sample_rate {expected}",
            meta.config.synth.sample_rate
        )));
    }
    Ok(())
}

struct ExportShape {
    audio_frames: usize,
    latent_frames: usize,
    latent_dim: usize,
    channels: usize,
    time_base: TimeBase,
    total_values: usize,
}

impl ExportShape {
    fn new(plan: &InputPlan, meta: &VaeCheckpointMeta) -> Result<Self> {
        let audio_frames = usize::try_from(plan.frames().get()).map_err(|_| {
            Error::validation("VAE latent export sequence frame count overflows usize")
        })?;
        let stride = NonZeroUsize::new(meta.config.encoder.total_stride())
            .ok_or_else(|| Error::validation("VAE encoder stride must be positive"))?;
        let stride = stride.get();
        if !audio_frames.is_multiple_of(stride) {
            return Err(Error::validation(format!(
                "VAE latent export sequence length {audio_frames} must be a multiple of encoder stride {stride}"
            )));
        }
        let latent_frames = audio_frames / stride;
        if latent_frames <= MAX_HISTORY_FRAMES {
            return Err(Error::validation(format!(
                "VAE latent export needs more than {MAX_HISTORY_FRAMES} latent frames per sequence, got {latent_frames}"
            )));
        }
        let latent_dim = meta.config.encoder.latent_dim;
        let history_features = latent_dim.checked_mul(MAX_HISTORY_FRAMES).ok_or_else(|| {
            Error::validation("VAE latent export history feature width overflows usize")
        })?;
        if history_features > MAX_REGRESSION_FEATURES {
            return Err(Error::validation(format!(
                "VAE latent export history feature width {history_features} exceeds {MAX_REGRESSION_FEATURES}"
            )));
        }
        validate_history_matrix_work(plan, latent_frames, history_features)?;
        let total_values = plan
            .sequences()
            .len()
            .checked_mul(latent_frames)
            .and_then(|value| value.checked_mul(latent_dim))
            .ok_or_else(|| Error::validation("VAE latent export value count overflows usize"))?;
        if total_values > MAX_LATENT_VALUES {
            return Err(Error::validation(format!(
                "VAE latent export population contains {total_values} values; limit is {MAX_LATENT_VALUES}"
            )));
        }
        let activation_elements = meta
            .config
            .encoder
            .maximum_activation_elements(audio_frames)?;
        if activation_elements > MAX_ENCODER_ACTIVATION_ELEMENTS {
            return Err(Error::validation(format!(
                "VAE latent export encoder activation contains {activation_elements} f32 elements; limit is {MAX_ENCODER_ACTIVATION_ELEMENTS}"
            )));
        }
        let multiply_accumulates = meta.config.encoder.multiply_accumulates(audio_frames)?;
        if multiply_accumulates > MAX_ENCODER_MULTIPLY_ACCUMULATES_PER_SEQUENCE {
            return Err(Error::validation(format!(
                "VAE latent export encoder requires {multiply_accumulates} multiply-accumulates per sequence; limit is {MAX_ENCODER_MULTIPLY_ACCUMULATES_PER_SEQUENCE}"
            )));
        }
        let sequence_count = u64::try_from(plan.sequences().len())
            .map_err(|_| Error::validation("VAE latent export sequence count does not fit u64"))?;
        let total_multiply_accumulates = multiply_accumulates
            .checked_mul(sequence_count)
            .ok_or_else(|| Error::validation("VAE latent export work total overflows u64"))?;
        if total_multiply_accumulates > MAX_ENCODER_MULTIPLY_ACCUMULATES_PER_EXPORT {
            return Err(Error::validation(format!(
                "VAE latent export encoder requires {total_multiply_accumulates} multiply-accumulates across all sequences; limit is {MAX_ENCODER_MULTIPLY_ACCUMULATES_PER_EXPORT}"
            )));
        }
        let stride = u32::try_from(stride)
            .ok()
            .and_then(NonZeroU32::new)
            .ok_or_else(|| Error::validation("VAE encoder stride does not fit the latent clock"))?;
        let channels = ChannelLayout::from_channels(meta.config.synth.channels)?.channels();
        Ok(Self {
            audio_frames,
            latent_frames,
            latent_dim,
            channels,
            time_base: TimeBase::new(
                helena::SampleRate::try_from(meta.config.synth.sample_rate)?,
                stride,
            ),
            total_values,
        })
    }
}

fn validate_history_matrix_work(
    plan: &InputPlan,
    latent_frames: usize,
    history_features: usize,
) -> Result<()> {
    for population in [Population::Training, Population::HeldOut] {
        let sequences = plan
            .sequences()
            .iter()
            .filter(|sequence| sequence.population() == population)
            .count();
        let observations = sequences
            .checked_mul(latent_frames - MAX_HISTORY_FRAMES)
            .ok_or_else(|| Error::validation("VAE latent export observations overflow usize"))?;
        let elements = observations
            .checked_mul(history_features)
            .ok_or_else(|| Error::validation("VAE latent export history work overflows usize"))?;
        if elements > MAX_HISTORY_MATRIX_ELEMENTS {
            return Err(Error::validation(format!(
                "VAE latent export {} history matrix contains {elements} elements; limit is {MAX_HISTORY_MATRIX_ELEMENTS}",
                population.as_str()
            )));
        }
    }
    Ok(())
}

struct EncodedSequence {
    plan: SequencePlan,
    latent: Latent<Continuous>,
}

struct PreparedExport {
    sequences: Vec<EncodedSequence>,
    input_audio: Vec<crate::reports::VaeLatentExportAudioReport>,
}
