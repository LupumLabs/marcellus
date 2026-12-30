use std::num::{NonZeroU64, NonZeroUsize};

use helena::{Error, Result};
use helena_train::VaeTrainingBackend;

use crate::commands::TrainVaeArgs;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct TrainVaeControls {
    checkpoint_every: NonZeroU64,
    backend: VaeTrainingBackend,
    max_windows: Option<NonZeroUsize>,
    timing_warmup_steps: Option<NonZeroU64>,
}

impl TrainVaeControls {
    pub(super) fn resolve(
        args: &TrainVaeArgs,
        max_steps: NonZeroU64,
        batch_size: NonZeroUsize,
    ) -> Result<Self> {
        let checkpoint_every = match args.checkpoint_every {
            Some(value) => NonZeroU64::new(value)
                .ok_or_else(|| Error::validation("--checkpoint-every must be at least 1"))?,
            None => max_steps,
        };
        if batch_size.get() != 1 {
            return Err(Error::Unsupported(format!(
                "training.batch_size {} is not yet supported for VAE training; the trainer \
                 takes one waveform window per step, so set batch_size = 1",
                batch_size.get()
            )));
        }
        if args
            .timing_warmup_steps
            .is_some_and(|warmup| warmup >= max_steps)
        {
            return Err(Error::validation(format!(
                "--timing-warmup-steps must be less than training.max_steps {max_steps}"
            )));
        }

        let backend = VaeTrainingBackend::from(args.backend);
        helena_train::validate_vae_training_backend(backend)?;

        Ok(Self {
            checkpoint_every,
            backend,
            max_windows: args.max_windows,
            timing_warmup_steps: args.timing_warmup_steps,
        })
    }

    pub(super) fn checkpoint_every(self) -> NonZeroU64 {
        self.checkpoint_every
    }

    pub(super) fn backend(self) -> VaeTrainingBackend {
        self.backend
    }

    pub(super) fn max_windows(self) -> Option<NonZeroUsize> {
        self.max_windows
    }

    pub(super) fn timing_warmup_steps(self) -> Option<NonZeroU64> {
        self.timing_warmup_steps
    }
}

#[cfg(test)]
mod tests;
