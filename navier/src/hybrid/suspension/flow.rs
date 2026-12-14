//! One split sub-step and the exact stock-to-cell transfer.
//!
//! The field flow is lazy: a cut carries the field at an origin word and
//! flows it only before a deposit or a field read. Every flow duration is a
//! difference of stored time words. Merged half-flows are the special case
//! with a deposit in each sub-step.

use super::{
    Grain, GrainId, SuspensionError,
    model::{Kinetics, Laws, Model},
};
use crate::{NumericalError, hybrid::interval::DelayInterval, positive, scaled::Scaled};

/// Provider variants. Production uses Strang splitting with exact sink flows.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct Provider {
    /// Lie splitting: the field flows first, the grain step follows at the end word.
    pub(super) lie: bool,
    /// Explicit midpoint for every law, also for the closed-form laws.
    pub(super) midpoint: bool,
    /// Test hook: rewrites the stocks of a localization read at a time word.
    #[cfg(test)]
    pub(super) tamper: Option<fn(f64, &mut [f64])>,
    /// Test hook: replaces a proposed split word, given `(lo, hi, word)`.
    #[cfg(test)]
    pub(super) propose: Option<fn(f64, f64, f64) -> f64>,
}

/// Grains at `time`; field at `origin <= time`. The flow from `origin` is owed.
#[derive(Debug, Clone)]
pub(super) struct Cut {
    pub(super) time: f64,
    pub(super) origin: f64,
    pub(super) field: Vec<f64>,
    pub(super) grains: Vec<Grain>,
}

/// Event trajectory of one accepted step.
#[derive(Debug)]
pub(super) enum Trajectory {
    Closed,
    /// Unwrapped displacement of each grain, in stored order.
    Midpoint(Vec<f64>),
}

pub(super) struct Step {
    pub(super) cut: Cut,
    pub(super) fraction: f64,
    pub(super) trajectory: Trajectory,
}

/// Sub-step failure.
#[derive(Debug)]
pub(super) enum Fault {
    /// Excessive stock loss or midpoint rate decrease; retry at half length.
    Long,
    /// Any other refusal.
    Refused(SuspensionError),
}

impl From<SuspensionError> for Fault {
    fn from(error: SuspensionError) -> Self {
        Self::Refused(error)
    }
}

impl From<NumericalError> for Fault {
    fn from(error: NumericalError) -> Self {
        Self::Refused(error.into())
    }
}

/// Closed-form sink flows with their constants.
#[derive(Debug, Clone, Copy)]
enum Closed {
    /// `λ` (1/s).
    First(f64),
    /// Recession speed `κ = k / C_s` (m/s).
    Surface(f64),
    /// `K = D_m c_sat / C_s` (m²/s).
    Diffusion(f64),
}

fn closed(kinetics: Kinetics, molar_density: f64) -> Result<Option<Closed>, NumericalError> {
    let law = match kinetics {
        Kinetics::FirstOrder { rate } => Closed::First(rate),
        Kinetics::SurfaceSink { flux } => {
            let speed = if flux == 0.0 {
                0.0
            } else {
                Scaled::new(flux).div(Scaled::new(molar_density)).round()?
            };
            Closed::Surface(speed)
        }
        Kinetics::DiffusionSink {
            diffusivity,
            saturation,
        } => {
            let constant = if saturation == 0.0 {
                0.0
            } else {
                Scaled::new(diffusivity)
                    .mul(Scaled::new(saturation))
                    .div(Scaled::new(molar_density))
                    .round()?
            };
            Closed::Diffusion(constant)
        }
        Kinetics::MassTransfer { .. } => return Ok(None),
    };
    Ok(Some(law))
}

/// Grain-step result before the transfer: loss, deposit point, unwrapped new position.
struct Update {
    loss: f64,
    deposit_at: f64,
    position: f64,
}

/// `s' = fl(s − Δ)`; the moved amount `D = s − s'` is exact by Sterbenz.
///
/// Refuses a nonfinite or negative loss; returns [`Fault::Long`] for `Δ > s/2`.
pub(super) fn transfer(grain: GrainId, stock: f64, loss: f64) -> Result<(f64, f64), Fault> {
    if !loss.is_finite() {
        return Err(NumericalError::Nonfinite.into());
    }
    if loss < 0.0 {
        return Err(SuspensionError::NegativeLoss { grain }.into());
    }
    let next = stock - loss;
    // Near half stock, subtraction is exact even when division by two rounds.
    if loss > next {
        return Err(Fault::Long);
    }
    Ok((next, stock - next))
}

/// Exact split of `amount` by the smaller weight `minor_weight <= 1/2`.
///
/// The complementary subtraction is exact by Sterbenz or subnormal spacing.
/// A tie at subnormal spacing gives the larger word to the larger weight.
pub(super) fn split(amount: f64, minor_weight: f64) -> (f64, f64) {
    let major = amount - minor_weight * amount;
    let minor = amount - major;
    (major.max(minor), major.min(minor))
}

/// Adds `amount` to the two barycentric cells at `position` with an exact split.
///
/// Returns `(major cell, word)` and `(minor cell, word)`. A zero word is not added.
pub(super) fn deposit(
    model: &Model,
    field: &mut [f64],
    position: f64,
    amount: f64,
) -> ((usize, f64), (usize, f64)) {
    let (left, right, fraction) = model.stencil(position);
    let (major_cell, minor_cell, weight) = if fraction <= 0.5 {
        (left, right, fraction)
    } else {
        (right, left, 1.0 - fraction)
    };
    let (major, minor) = split(amount, weight);
    for (cell, word) in [(major_cell, major), (minor_cell, minor)] {
        if word != 0.0 {
            field[cell] += word;
        }
    }
    ((major_cell, major), (minor_cell, minor))
}

/// One provider bound to the model and the rate-law table.
#[derive(Clone, Copy)]
pub(super) struct Stepper<'a> {
    pub(super) model: &'a Model,
    pub(super) laws: &'a Laws,
    pub(super) provider: Provider,
}

impl Stepper<'_> {
    /// `min(max_substep, max_cell_fraction h / max_i(|v| + |U_i|))`.
    ///
    /// Without grains the field flow is exact, so one sub-step reaches the target.
    pub(super) fn cap(&self, grains: &[Grain]) -> Result<f64, SuspensionError> {
        if grains.is_empty() {
            return Ok(f64::MAX);
        }
        let stepping = self.model.stepping();
        let velocity = self.model.transport().velocity().abs();
        let mut speed = 0.0_f64;
        for grain in grains {
            speed = speed.max(velocity + self.model.slip(grain.stock)?.abs());
        }
        let mut cap = stepping.max_substep;
        if speed > 0.0 {
            cap = cap.min(stepping.max_cell_fraction * self.model.spacing() / speed);
        }
        positive(cap, "sub-step bound")?;
        Ok(cap)
    }

    /// Closed-form crossing duration of the earliest grain, if every law is a sink law.
    pub(super) fn crossing(&self, grains: &[Grain]) -> Result<Option<f64>, SuspensionError> {
        if self.provider.midpoint {
            return Ok(None);
        }
        let solid = self.model.solid();
        let residual = self.model.residual();
        let smallest = solid.radius(residual)?;
        let mut earliest = f64::INFINITY;
        for grain in grains {
            let Some(law) = closed(self.laws.get(grain.id)?, solid.molar_density())? else {
                return Ok(None);
            };
            let radius = solid.radius(grain.stock)?;
            let duration = match law {
                Closed::First(rate) => (grain.stock / residual).ln() / rate,
                Closed::Surface(speed) => (radius - smallest) / speed,
                Closed::Diffusion(constant) => {
                    (radius * radius - smallest * smallest) / (2.0 * constant)
                }
            };
            if duration.is_finite() && duration >= 0.0 {
                earliest = earliest.min(duration);
            }
        }
        Ok(earliest.is_finite().then_some(earliest))
    }

    /// One sub-step and its event trajectory from `cut` to the word `end`.
    pub(super) fn step(&self, cut: &Cut, end: f64) -> Result<Step, Fault> {
        let tau = match DelayInterval::new(cut.time, end) {
            Ok(interval) => interval.duration(),
            Err(_) => return Err(SuspensionError::Time.into()),
        };
        let at = if self.provider.lie {
            end
        } else {
            (cut.time + tau / 2.0).clamp(cut.time, end)
        };
        let mut coupled = self.provider.midpoint;
        for grain in &cut.grains {
            coupled |= !self.laws.get(grain.id)?.is_closed_form();
        }
        let mut field = cut.field.clone();
        let mut origin = cut.origin;
        let updates = if coupled {
            self.flush(&mut field, &mut origin, at)?;
            self.coupled(&cut.grains, &field, tau)?
        } else {
            let mut updates = Vec::with_capacity(cut.grains.len());
            for grain in &cut.grains {
                let law = closed(self.laws.get(grain.id)?, self.model.solid().molar_density())?;
                match law {
                    Some(law) => updates.push(self.exact(law, grain, tau)?),
                    None => return Err(SuspensionError::UnknownGrain { grain: grain.id }.into()),
                }
            }
            updates
        };
        let spacing = self.model.spacing();
        let mut fraction = 0.0_f64;
        let mut grains = Vec::with_capacity(cut.grains.len());
        let mut moved = Vec::with_capacity(cut.grains.len());
        for (grain, update) in cut.grains.iter().zip(&updates) {
            let (stock, amount) = transfer(grain.id, grain.stock, update.loss)?;
            fraction = fraction.max((update.position - grain.position).abs() / spacing);
            grains.push(Grain {
                id: grain.id,
                position: self.model.wrap(update.position)?,
                stock,
            });
            moved.push((update.deposit_at, amount));
        }
        if moved.iter().any(|&(_, amount)| amount != 0.0) {
            self.flush(&mut field, &mut origin, at)?;
            for (position, amount) in moved {
                deposit(self.model, &mut field, position, amount);
            }
        }
        if !fraction.is_finite() {
            return Err(NumericalError::Nonfinite.into());
        }
        let next = Cut {
            time: end,
            origin,
            field,
            grains,
        };
        let trajectory = if coupled {
            Trajectory::Midpoint(
                cut.grains
                    .iter()
                    .zip(&updates)
                    .map(|(grain, update)| update.position - grain.position)
                    .collect(),
            )
        } else {
            Trajectory::Closed
        };
        Ok(Step {
            cut: next,
            fraction,
            trajectory,
        })
    }

    /// Affine dense output of a fixed midpoint step; stocks are nonincreasing.
    pub(super) fn interpolate(
        &self,
        start: &Cut,
        end: &Cut,
        displacements: &[f64],
        time: f64,
    ) -> Result<Cut, SuspensionError> {
        let fraction = (time - start.time) / (end.time - start.time);
        let (_, left, _) = self.finish(start.clone())?;
        let (_, right, _) = self.finish(end.clone())?;
        let field = left
            .into_iter()
            .zip(right)
            .map(|(a, b)| a + fraction * (b - a))
            .collect();
        let grains = start
            .grains
            .iter()
            .zip(&end.grains)
            .zip(displacements)
            .map(|((a, b), displacement)| {
                Ok(Grain {
                    id: a.id,
                    stock: a.stock - fraction * (a.stock - b.stock),
                    position: self.model.wrap(a.position + fraction * displacement)?,
                })
            })
            .collect::<Result<_, NumericalError>>()?;
        Ok(Cut {
            time,
            origin: time,
            field,
            grains,
        })
    }

    /// Flows the owed field to `cut.time`.
    pub(super) fn finish(&self, cut: Cut) -> Result<(f64, Vec<f64>, Vec<Grain>), SuspensionError> {
        let mut field = cut.field;
        let mut origin = cut.origin;
        self.flush(&mut field, &mut origin, cut.time)?;
        Ok((cut.time, field, cut.grains))
    }

    fn flush(&self, field: &mut Vec<f64>, origin: &mut f64, to: f64) -> Result<(), NumericalError> {
        if to > *origin {
            *field = self.model.transport().evolve(field, to - *origin)?;
            *origin = to;
        }
        Ok(())
    }

    /// Exact sink flow over `tau`; deposit point at `tau/2`.
    fn exact(&self, law: Closed, grain: &Grain, tau: f64) -> Result<Update, Fault> {
        let radius = self.model.solid().radius(grain.stock)?;
        let slip = self.model.slip(grain.stock)?;
        let velocity = self.model.transport().velocity();
        let stock = grain.stock;
        let shrink = match law {
            Closed::First(_) | Closed::Surface(0.0) | Closed::Diffusion(0.0) => None,
            Closed::Surface(speed) => Some(
                Scaled::new(speed)
                    .mul(Scaled::new(tau))
                    .div(Scaled::new(radius)),
            ),
            Closed::Diffusion(constant) => Some(
                Scaled::new(2.0)
                    .mul(Scaled::new(constant))
                    .mul(Scaled::new(tau))
                    .div(Scaled::new(radius))
                    .div(Scaled::new(radius)),
            ),
        };
        let shrink = match shrink {
            None => 0.0,
            Some(value) if value.exponent() >= 0 => return Err(Fault::Long),
            // Below one, only rounding to zero can refuse. Such a relative
            // shrink cannot change the stock or slip factor at binary64 precision.
            Some(value) => value.round().unwrap_or(0.0),
        };
        let loss = match law {
            Closed::First(rate) => -stock * (-rate * tau).exp_m1(),
            Closed::Surface(_) => -stock * (3.0 * (-shrink).ln_1p()).exp_m1(),
            Closed::Diffusion(_) => -stock * (1.5 * (-shrink).ln_1p()).exp_m1(),
        };
        let distance = |time: f64| -> f64 {
            let slip_distance = match law {
                Closed::First(rate) => {
                    let decay = (2.0 / 3.0) * (rate * time);
                    let mean = if decay == 0.0 {
                        1.0
                    } else {
                        -(-decay).exp_m1() / decay
                    };
                    slip * (time * mean)
                }
                Closed::Surface(_) => {
                    let ratio = shrink * (time / tau);
                    slip * time * (1.0 - ratio + ratio * ratio / 3.0)
                }
                Closed::Diffusion(_) => slip * time * (1.0 - shrink * (time / tau) / 2.0),
            };
            velocity * time + slip_distance
        };
        Ok(Update {
            loss,
            deposit_at: self.model.wrap(grain.position + distance(tau / 2.0))?,
            position: grain.position + distance(tau),
        })
    }

    /// Explicit midpoint on `(s, x)` with a sampled field; overlay of half deposits.
    fn coupled(&self, grains: &[Grain], field: &[f64], tau: f64) -> Result<Vec<Update>, Fault> {
        let half = tau / 2.0;
        let velocity = self.model.transport().velocity();
        let mut overlay = field.to_vec();
        let mut first = Vec::with_capacity(grains.len());
        for grain in grains {
            let kinetics = self.laws.get(grain.id)?;
            let concentration = self.model.concentration(field, grain.position)?;
            let rate = self.model.rate(kinetics, grain.stock, concentration)?;
            let speed = velocity + self.model.slip(grain.stock)?;
            let (left, right, fraction) = self.model.stencil(grain.position);
            overlay[left] += half * rate * (1.0 - fraction);
            overlay[right] += half * rate * fraction;
            first.push((kinetics, rate, speed));
        }
        let molar_density = self.model.solid().molar_density();
        let mut updates = Vec::with_capacity(grains.len());
        for (grain, &(kinetics, rate, speed)) in grains.iter().zip(&first) {
            if !self.provider.midpoint
                && let Some(law) = closed(kinetics, molar_density)?
            {
                updates.push(self.exact(law, grain, tau)?);
                continue;
            }
            let (stock, _) = transfer(grain.id, grain.stock, half * rate)?;
            let deposit_at = self.model.wrap(grain.position + half * speed)?;
            let concentration = self.model.concentration(&overlay, deposit_at)?;
            let midpoint_rate = self.model.rate(kinetics, stock, concentration)?;
            // This half-rate comparison also retains subnormal initial rates.
            if midpoint_rate < rate - midpoint_rate {
                return Err(Fault::Long);
            }
            let speed = velocity + self.model.slip(stock)?;
            updates.push(Update {
                loss: tau * midpoint_rate,
                deposit_at,
                position: grain.position + tau * speed,
            });
        }
        Ok(updates)
    }
}
