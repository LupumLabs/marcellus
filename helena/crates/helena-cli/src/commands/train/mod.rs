use std::fs;
use std::io::Write;
use std::num::NonZeroU64;

use helena::diffusion::CosineSchedule;
use helena::{Error, Result, SourceEncoder};
use helena_data::read_source_batch;
use helena_infer::read_normalization;
use helena_train::dataset::assemble_batches;
use helena_train::{BuiltinGenerator, CheckpointSchedule, TrainSpec};

use crate::commands::TrainArgs;
use crate::commands::shared::{ResolvedContext, conditioning_width, write_json};

use report::{TrainReportSpec, train_report};
use targets::{read_target_windows, target_latent_dim};

mod report;
mod targets;

/// Steps between recorded loss samples (mirrors `Trainer::new`'s default).
const LOG_EVERY: u64 = 100;

/// Train a conditional generator: pair encoded targets with encoded conditioning,
/// resolve the architecture from config, and run it on the default CPU backend.
///
/// helena-train owns the backend monomorphization (the `runtime` entry point); this
/// command is the I/O boundary. [`ResolvedContext`] resolves the config + manifest and
/// builds the codec/encoder; it encodes clip-level conditioning from the source batch,
/// reads the `encode-audio` target sidecars, pairs them by manifest-order item index
/// ([`assemble_batches`]), loads the `fit-stats` normalization for the diffusion
/// variants, and writes a checkpoint plus a JSON report.
pub(super) fn train(args: TrainArgs, stdout: &mut impl Write) -> Result<()> {
    let ctx = ResolvedContext::load(&args.config, args.manifest.as_deref(), args.root.as_deref())?;

    let max_steps = ctx.spec.training().max_steps();
    let every = match args.checkpoint_every {
        Some(value) => NonZeroU64::new(value)
            .ok_or_else(|| Error::validation("--checkpoint-every must be at least 1"))?,
        None => max_steps,
    };

    if ctx.spec.training().batch_size().get() != 1 {
        return Err(Error::Unsupported(format!(
            "training.batch_size {} is not yet supported; the trainer takes one example \
             per step, so set batch_size = 1",
            ctx.spec.training().batch_size().get()
        )));
    }

    let batch = read_source_batch(&ctx.manifest, &ctx.root)?;
    let conditioning = ctx.encoder.encode(&batch)?;

    let cond_dim = ctx.cond_dim();
    if let Some(actual) = conditioning_width(&conditioning)
        && actual != cond_dim
    {
        return Err(Error::shape(vec![cond_dim], vec![actual]));
    }

    let targets = read_target_windows(&args.latents)?;
    let latent_dim = target_latent_dim(&targets)?;
    let windows = targets.len();
    let data = assemble_batches(&conditioning, targets)?;

    let generator = BuiltinGenerator::from_config(
        ctx.spec.generator(),
        latent_dim,
        cond_dim,
        ctx.spec.training(),
    )?;

    let normalization = match &args.normalization {
        Some(_) if generator.kind() == "mlp" => {
            return Err(Error::Unsupported(
                "the mlp baseline trains on raw targets; omit --normalization".into(),
            ));
        }
        Some(path) => Some(read_normalization(path)?),
        None => None,
    };

    let checkpoints = CheckpointSchedule::new(&args.out, every, ctx.recipe_fingerprint)?;
    fs::create_dir_all(&args.out)?;

    let log_every = NonZeroU64::new(LOG_EVERY).expect("LOG_EVERY is non-zero");
    let metrics = helena_train::train(TrainSpec {
        generator: &generator,
        data: &data,
        normalization,
        schedule: CosineSchedule::default(),
        max_steps,
        log_every,
        seed: ctx.spec.training().seed(),
        checkpoints,
        run_id: ctx.spec.experiment_name().to_owned(),
    })?;

    let report = train_report(TrainReportSpec {
        project: ctx.spec.project().to_owned(),
        experiment_name: ctx.spec.experiment_name().to_owned(),
        generator_kind: generator.kind(),
        latent_dim,
        cond_dim,
        windows,
        max_steps,
        metrics: &metrics,
        checkpoint_dir: &args.out,
        config_hash: ctx.config_fingerprint.to_string(),
    });
    write_json(stdout, &report)
}
