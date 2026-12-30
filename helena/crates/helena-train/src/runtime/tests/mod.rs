use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};

use helena::diffusion::{CosineSchedule, GuidanceInterval, GuidanceSchedule};
use helena::{
    ClipDuration, Conditioning, Continuous, Error, FrameSeq, GenerationParams, GlobalLatent,
    Latent, LatentGenerator, LatentNorm, RecipeFingerprint, SampleRate, Seed, SeedPolicy,
    Temperature, Tensor, TimeBase,
};
use helena_model::{
    CausalResidualDecoderConfig, CausalResidualDecoderStageConfig, DecoderCarrierConfig,
    DecoderCarrierLevel, DecoderConfig, DecoderStageConfig, EncoderConfig, EncoderStageConfig,
    HaarMacroPriorConfig, NoiseBandSynthConfig, ResidualMaximumAmplitude, UNetDenoiserConfig,
    VaeBetaSchedule, VaeConfig, VaeFreeBits,
};
use tempfile::tempdir;

use super::{
    GenerateSpec, HaarDetailAdapterTrainSpec, HaarDetailProbeTrainSpec,
    HaarMacroAttentionCorpusRuntime, HaarMacroAttentionCorpusSpec, HaarMacroAttentionTrainSpec,
    HaarMacroPriorTrainSpec, InterpolationConsistencySpec, NoResidualProbeCorpusProgress,
    ResidualProbeCorpusProgress, ResidualProbeCorpusRuntime, ResidualProbeTrainSpec, TrainSpec,
    VaeActiveRankRuntime, VaeActiveRankSpec, VaeInferenceBackend, VaeReconstructionSpec,
    VaeResumeSpec, VaeTrainSpec, VaeTrainingBackend, WaveformMlpEvaluationSpec,
    WaveformMlpOverfitSpec, WaveformTrainingBackend, analyze_trained_vae_active_rank,
    analyze_trained_vae_active_rank_with_runtime, freeze_trained_haar_detail_adapter_corpus,
    freeze_trained_haar_macro_attention_corpus, freeze_trained_haar_macro_prior_corpus,
    freeze_trained_vae_haar_detail_corpus, freeze_trained_vae_haar_macro_attention_corpus,
    freeze_trained_vae_haar_macro_attention_corpus_with_runtime_and_progress,
    freeze_trained_vae_residual_probe_corpus, load_trained_generator, train,
    train_haar_detail_adapter, train_haar_detail_probe, train_haar_macro_attention,
    train_haar_macro_prior, train_residual_probe, train_vae, train_waveform_mlp_overfit,
    validate_vae_training_backend,
};
use crate::checkpoint::{DIFFUSION_META_FILE, META_FILE, RESIDUAL_PROBE_META_FILE, VAE_META_FILE};
use crate::generator::BuiltinGenerator;
use crate::trainer::CheckpointSchedule;
use crate::{
    ActiveRankConfig, DiffusionTrainerConfig, FrameEnergyVariationLoss, MlpTrainerConfig,
    ResidualProbeTrainerConfig, VaeDiagnosticProbe, VaeStepDiagnostics, VaeTrainerConfig,
    WaveformBatch, WaveformMlpFrameContext, WaveformMlpSampling, WaveformMlpTrainerConfig,
};

const COND_DIM: usize = 2;
const LATENT_DIM: usize = 2;
const FRAMES: usize = 8;
const VAE_RESOLUTIONS: [(usize, usize); 1] = [(16, 4)];

fn nz(n: u64) -> NonZeroU64 {
    NonZeroU64::new(n).unwrap()
}

/// The codec latent clock: 4 frames per second (rate 4 Hz over stride 1), so a
/// 2-second clip yields [`FRAMES`] latent rows.
fn latent_clock() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(4).unwrap(),
        NonZeroU32::new(1).unwrap(),
    )
}

/// The test recipe fingerprint, and its `sha256:` display for the string-valued
/// `ActiveRankCheckpoint` provenance.
fn recipe() -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(format!("sha256:{}", "a".repeat(64))))
        .expect("valid sha256 fingerprint")
}

fn other_recipe() -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(format!("sha256:{}", "b".repeat(64))))
        .expect("valid sha256 fingerprint")
}

fn third_recipe() -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(format!("sha256:{}", "c".repeat(64))))
        .expect("valid sha256 fingerprint")
}

fn recipe_display() -> String {
    recipe().to_string()
}

fn conditioning() -> Conditioning {
    let global = GlobalLatent::new(Tensor::new([1, COND_DIM], vec![1.0, -1.0]).unwrap()).unwrap();
    Conditioning::new().with_global(global)
}

fn batch() -> Vec<crate::TrainBatch> {
    let target = vec![0.1; FRAMES * LATENT_DIM];
    vec![crate::TrainBatch {
        conditioning: conditioning(),
        target: Latent::<Continuous>::new(
            FrameSeq::new(FRAMES, LATENT_DIM, target).unwrap(),
            latent_clock(),
        ),
    }]
}

fn identity_norm() -> LatentNorm {
    LatentNorm::new(
        vec![0.0; LATENT_DIM],
        vec![1.0; LATENT_DIM],
        LatentNorm::DEFAULT_EPS,
    )
    .unwrap()
}

fn checkpoints(dir: &std::path::Path) -> CheckpointSchedule {
    CheckpointSchedule::new(dir, nz(1), recipe()).unwrap()
}

/// Reload a trained generator from `dir`, on the codec latent clock.
fn reload(
    generator: &BuiltinGenerator,
    dir: &std::path::Path,
    recipe: &RecipeFingerprint,
) -> helena::Result<Box<dyn LatentGenerator<Continuous>>> {
    load_trained_generator(GenerateSpec {
        generator,
        checkpoint_dir: dir,
        recipe,
        time_base: latent_clock(),
        steps: NonZeroUsize::new(2).unwrap(),
        guidance: GuidanceSchedule::Constant,
    })
}

/// Reload at [`recipe`] under a chosen guidance schedule, with a step budget large
/// enough that a per-level schedule visibly shapes the chain.
fn reload_with_guidance(
    generator: &BuiltinGenerator,
    dir: &std::path::Path,
    guidance: GuidanceSchedule,
) -> helena::Result<Box<dyn LatentGenerator<Continuous>>> {
    load_trained_generator(GenerateSpec {
        generator,
        checkpoint_dir: dir,
        recipe: &recipe(),
        time_base: latent_clock(),
        steps: NonZeroUsize::new(8).unwrap(),
        guidance,
    })
}

/// The values of a generated continuous latent, for bit-exact comparison.
fn values(latent: Latent<Continuous>) -> Vec<f32> {
    latent.repr().values().to_vec()
}

fn spec<'a>(
    generator: &'a BuiltinGenerator,
    data: &'a [crate::TrainBatch],
    normalization: Option<LatentNorm>,
    checkpoints: CheckpointSchedule,
) -> TrainSpec<'a> {
    TrainSpec {
        generator,
        data,
        normalization,
        schedule: CosineSchedule::default(),
        max_steps: nz(3),
        log_every: nz(1),
        seed: 0,
        checkpoints,
        run_id: "run".into(),
    }
}

fn unet_backbone() -> UNetDenoiserConfig {
    UNetDenoiserConfig::new(LATENT_DIM, COND_DIM, 8)
        .with_base_channels(8)
        .with_channel_mults(vec![1, 2])
        .with_blocks_per_stage(2)
        .with_emb_dim(16)
        .with_norm_groups(2)
}

fn vae_config() -> VaeConfig {
    let encoder = EncoderConfig::new(
        2,
        vec![EncoderStageConfig::new(4, 4), EncoderStageConfig::new(8, 2)],
    )
    .with_in_channels(1)
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let decoder = DecoderConfig::new(
        2,
        vec![DecoderStageConfig::new(8, 2), DecoderStageConfig::new(4, 2)],
        4,
    )
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    VaeConfig::new(encoder, decoder, synth)
}

fn haar_detail_source_config() -> VaeConfig {
    let mut config = vae_config();
    config.decoder = config
        .decoder
        .with_carrier(DecoderCarrierConfig::shape_and_level(
            1,
            DecoderCarrierLevel::new(0.1).unwrap(),
        ));
    config
}

fn haar_detail_adapter_source_config() -> VaeConfig {
    let encoder = EncoderConfig::new(
        2,
        vec![EncoderStageConfig::new(4, 4), EncoderStageConfig::new(4, 8)],
    )
    .with_in_channels(1)
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let decoder = DecoderConfig::new(
        2,
        vec![DecoderStageConfig::new(4, 4), DecoderStageConfig::new(4, 4)],
        4,
    )
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3)
    .with_carrier(DecoderCarrierConfig::shape_and_level(
        1,
        DecoderCarrierLevel::new(0.1).unwrap(),
    ));
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    VaeConfig::new(encoder, decoder, synth)
}

fn haar_detail_adapter_data() -> Vec<WaveformBatch> {
    vec![
        WaveformBatch::mono(
            (0..64)
                .map(|index| {
                    let time = index as f32;
                    (time * 0.17).sin() * 0.3 + (time * 0.37).cos() * 0.04
                })
                .collect(),
        )
        .unwrap(),
    ]
}

fn vae_data() -> Vec<WaveformBatch> {
    let samples: Vec<f32> = (0..16).map(|i| (i as f32 * 0.3).sin() * 0.5).collect();
    vec![WaveformBatch::mono(samples).unwrap()]
}

fn vae_spec<'a>(
    config: &'a VaeConfig,
    data: &'a [WaveformBatch],
    checkpoints: CheckpointSchedule,
) -> VaeTrainSpec<'a> {
    VaeTrainSpec {
        config,
        data,
        trainer: VaeTrainerConfig::new().with_learning_rate(1e-3),
        beta: 0.1,
        beta_schedule: VaeBetaSchedule::Constant,
        latent_spread: None,
        free_bits: None,
        reconstruction: VaeReconstructionSpec::spectral(&VAE_RESOLUTIONS),
        smoothness: Some(InterpolationConsistencySpec {
            weight: 0.1,
            perturbation: 0.5,
        }),
        diagnostics: VaeStepDiagnostics::none(),
        max_steps: nz(1),
        log_every: nz(1),
        step_timing_warmup_steps: None,
        seed: 0,
        backend: VaeTrainingBackend::Cpu,
        checkpoints,
        resume_from: None,
        run_id: "vae-run".into(),
    }
}

mod active_rank;
mod backend;
mod detail;
mod generation;
mod residual_probe;
mod training;
mod vae;
mod waveform;
