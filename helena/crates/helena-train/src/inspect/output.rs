use helena::{AnyLatent, Continuous, Error, Latent, Result};
use serde::{Deserialize, Serialize};

use super::continuous::{LatentAccumulator, LatentStats};
use super::tokens::{TokenAccumulator, TokenStats};

/// Statistics of a generator output (or a training target).
///
/// The kind is dynamic here because this summarizes the *edge* [`AnyLatent`] a
/// report or sidecar carries; inside the pipeline a target is a typed
/// [`Latent<Continuous>`], summarized through [`from_continuous`](Self::from_continuous).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AudioLatentStats {
    Continuous(LatentStats),
    Tokens(TokenStats),
}

impl From<&AnyLatent> for AudioLatentStats {
    fn from(latent: &AnyLatent) -> Self {
        match latent {
            AnyLatent::Continuous(l) => {
                AudioLatentStats::Continuous(LatentStats::of_values(l.repr().values()))
            }
            AnyLatent::Tokens(l) => {
                AudioLatentStats::Tokens(TokenStats::of_grid(l.repr().as_slice()))
            }
        }
    }
}

impl AudioLatentStats {
    /// Summarize a typed continuous latent (the training-target path): its
    /// `[frames, dim]` values, finite by [`FrameSeq`](helena::FrameSeq) construction.
    pub fn from_continuous(latent: &Latent<Continuous>) -> Self {
        AudioLatentStats::Continuous(LatentStats::of_values(latent.repr().values()))
    }

    /// Pool continuous training targets into one summary (the [`TrainBatch`] pool
    /// path). Targets are continuous by type, so — unlike the old `AnyLatent`
    /// version — there is no mixed-kind case to reject; an empty set is still an
    /// error, since there is nothing to summarize.
    ///
    /// [`TrainBatch`]: crate::TrainBatch
    pub fn pooled_continuous<'a>(
        latents: impl IntoIterator<Item = &'a Latent<Continuous>>,
    ) -> Result<Self> {
        let mut acc = LatentAccumulator::default();
        let mut any = false;
        for latent in latents {
            any = true;
            acc.push_values(latent.repr().values());
        }
        if !any {
            return Err(Error::validation(
                "cannot summarize an empty set of audio latents",
            ));
        }
        Ok(AudioLatentStats::Continuous(acc.finish()))
    }

    /// Pool edge [`AnyLatent`] outputs into one summary, rejecting a set that mixes
    /// continuous and token kinds (a single summary describes one codec's
    /// representation). This is the dynamic-edge counterpart to
    /// [`pooled_continuous`](Self::pooled_continuous).
    pub fn pooled_any<'a>(latents: impl IntoIterator<Item = &'a AnyLatent>) -> Result<Self> {
        let mut iter = latents.into_iter();
        let first = iter
            .next()
            .ok_or_else(|| Error::validation("cannot summarize an empty set of audio latents"))?;
        let mixed = || Error::validation("dataset mixes continuous and token audio latents");
        match first {
            AnyLatent::Continuous(l) => {
                let mut acc = LatentAccumulator::default();
                acc.push_values(l.repr().values());
                for latent in iter {
                    let AnyLatent::Continuous(l) = latent else {
                        return Err(mixed());
                    };
                    acc.push_values(l.repr().values());
                }
                Ok(AudioLatentStats::Continuous(acc.finish()))
            }
            AnyLatent::Tokens(l) => {
                let mut acc = TokenAccumulator::default();
                acc.push_grid(l.repr().as_slice());
                for latent in iter {
                    let AnyLatent::Tokens(l) = latent else {
                        return Err(mixed());
                    };
                    acc.push_grid(l.repr().as_slice());
                }
                Ok(AudioLatentStats::Tokens(acc.finish()))
            }
        }
    }
}
