use std::f64::consts::FRAC_PI_2;
use std::num::NonZeroU64;

use helena::{Error, Result};
use serde::{Deserialize, Serialize};

use crate::trainer::LearningRate;

/// Optimizer learning-rate schedule for [`super::VaeTrainer`].
///
/// The base learning rate lives on [`super::VaeTrainerConfig::learning_rate`]; a schedule
/// determines the effective learning rate applied at each optimization step as a function of
/// completed steps, so resumed runs continue smoothly from the checkpoint step.
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "VaeLrScheduleRepr", into = "VaeLrScheduleRepr")]
#[non_exhaustive]
pub enum VaeLrSchedule {
    /// Keep the configured base learning rate constant for every step.
    #[default]
    Constant,
    /// Cosine decay from the base learning rate at step 0 down to `min_learning_rate`
    /// at step `decay_steps`, then hold `min_learning_rate`.
    CosineDecay {
        decay_steps: NonZeroU64,
        min_learning_rate: f64,
    },
}

fn validate_min_learning_rate(min_learning_rate: f64) -> Result<()> {
    if min_learning_rate == 0.0 {
        return Ok(());
    }
    if !min_learning_rate.is_finite() || min_learning_rate < 0.0 {
        return Err(Error::validation(format!(
            "VAE lr_schedule.min_learning_rate must be finite and non-negative, got {min_learning_rate}"
        )));
    }
    LearningRate::new(min_learning_rate).map_err(|_| {
        Error::validation(format!(
            "VAE lr_schedule.min_learning_rate must be 0.0 or representable as nonzero f32, got {min_learning_rate}"
        ))
    })?;
    Ok(())
}

fn cosine_decay_lr(
    base_lr: f64,
    min_learning_rate: f64,
    decay_steps: u64,
    completed_steps: u64,
) -> f64 {
    if completed_steps == 0 {
        return base_lr;
    }
    if completed_steps >= decay_steps {
        return min_learning_rate;
    }
    // `sin(pi/2 * remaining / total)^2 == 0.5 * (1 + cos(pi * completed / total))`,
    // avoiding catastrophic cancellation near `completed_steps = total - 1`.
    let remaining = decay_steps - completed_steps;
    let half_angle = FRAC_PI_2 * (remaining as f64 / decay_steps as f64);
    let cosine = half_angle.sin().powi(2);
    (min_learning_rate + (base_lr - min_learning_rate) * cosine).clamp(min_learning_rate, base_lr)
}

impl VaeLrSchedule {
    /// A constant learning-rate schedule.
    pub const fn constant() -> Self {
        Self::Constant
    }

    /// Build a validated cosine-decay schedule.
    ///
    /// `min_learning_rate` may be `0.0` (exact freeze at the floor) or any positive
    /// rate representable as a nonzero `f32` (matching [`LearningRate`]).
    pub fn cosine_decay(decay_steps: NonZeroU64, min_learning_rate: f64) -> Result<Self> {
        validate_min_learning_rate(min_learning_rate)?;
        Ok(Self::CosineDecay {
            decay_steps,
            min_learning_rate,
        })
    }

    /// Whether this is the default constant schedule.
    pub const fn is_constant(&self) -> bool {
        matches!(self, Self::Constant)
    }

    /// Validate that this schedule is consistent with a validated base learning rate.
    pub fn validate_for_base_lr(self, base_lr: f64) -> Result<()> {
        let base_lr = LearningRate::new(base_lr)?.get();
        match self {
            Self::Constant => Ok(()),
            Self::CosineDecay {
                decay_steps,
                min_learning_rate,
            } => {
                validate_min_learning_rate(min_learning_rate)?;
                if min_learning_rate > base_lr {
                    return Err(Error::validation(format!(
                        "VAE lr_schedule.min_learning_rate {min_learning_rate} must not exceed base learning_rate {base_lr}"
                    )));
                }
                if min_learning_rate == 0.0 && decay_steps.get() > 1 {
                    let penultimate = cosine_decay_lr(
                        base_lr,
                        min_learning_rate,
                        decay_steps.get(),
                        decay_steps.get() - 1,
                    );
                    LearningRate::new(penultimate).map_err(|_| {
                        Error::validation(format!(
                            "VAE lr_schedule cosine_decay penultimate learning rate {penultimate} underflows nonzero f32"
                        ))
                    })?;
                }
                Ok(())
            }
        }
    }

    /// Effective learning rate for the next step given `completed_steps`.
    ///
    /// Validates `base_lr` and the schedule against each other before evaluating, so a
    /// direct library caller never triggers a panic on reversed or invalid bounds.
    pub fn learning_rate_for_completed_steps(
        self,
        base_lr: f64,
        completed_steps: u64,
    ) -> Result<f64> {
        self.validate_for_base_lr(base_lr)?;
        Ok(self.learning_rate_for_validated_base_lr(base_lr, completed_steps))
    }

    pub(super) fn learning_rate_for_validated_base_lr(
        self,
        base_lr: f64,
        completed_steps: u64,
    ) -> f64 {
        match self {
            Self::Constant => base_lr,
            Self::CosineDecay {
                decay_steps,
                min_learning_rate,
            } => cosine_decay_lr(
                base_lr,
                min_learning_rate,
                decay_steps.get(),
                completed_steps,
            ),
        }
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
enum VaeLrScheduleRepr {
    Constant {},
    CosineDecay {
        decay_steps: u64,
        min_learning_rate: f64,
    },
}

impl TryFrom<VaeLrScheduleRepr> for VaeLrSchedule {
    type Error = Error;

    fn try_from(repr: VaeLrScheduleRepr) -> Result<Self> {
        match repr {
            VaeLrScheduleRepr::Constant {} => Ok(Self::Constant),
            VaeLrScheduleRepr::CosineDecay {
                decay_steps,
                min_learning_rate,
            } => {
                let decay_steps = NonZeroU64::new(decay_steps).ok_or_else(|| {
                    Error::validation("VAE lr_schedule cosine_decay decay_steps must be at least 1")
                })?;
                Self::cosine_decay(decay_steps, min_learning_rate)
            }
        }
    }
}

impl From<VaeLrSchedule> for VaeLrScheduleRepr {
    fn from(schedule: VaeLrSchedule) -> Self {
        match schedule {
            VaeLrSchedule::Constant => Self::Constant {},
            VaeLrSchedule::CosineDecay {
                decay_steps,
                min_learning_rate,
            } => Self::CosineDecay {
                decay_steps: decay_steps.get(),
                min_learning_rate,
            },
        }
    }
}
