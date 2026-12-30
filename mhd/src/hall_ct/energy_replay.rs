//! Exact zero-balance recovery for a rejected outward energy check.

mod kernel;
mod scalar;
#[cfg(test)]
mod tests;

use super::{
    HallCtBudget, HallCtError, HallCtModel, HallCtStage,
    arith::{ScaledPairErr, ScaledVal},
    operator::{energy_minus_external_num, ohmic_dissipation_v},
};
use kernel::{
    AxisTerms, AxisWeights, accept, add_residue, axis_residue, backward_jump, bound_fits,
    ohmic_scale, square, volume_squared,
};
use scalar::{Dyadic, decode, decode_scaled, lowest_exponent, residue, upper_exponent};

/// Share the captured binary64 decoder without exposing replay arithmetic.
#[cfg(any(test, feature = "cert"))]
pub(super) fn dyadic_parts(bits: u64) -> Option<(i64, i32)> {
    decode(bits).map(|d| (d.coefficient, d.exponent))
}

pub(super) struct TrialEnergy<'a> {
    pub model: &'a HallCtModel,
    pub before: &'a [[f64; 3]],
    pub after: &'a [[f64; 3]],
    pub external_curl: Option<&'a [[[f64; 4]; 3]]>,
    pub timestep: f64,
}

pub(super) enum EnergyCheck {
    Accepted {
        ohmic_v: ScaledPairErr,
        defect: ScaledPairErr,
    },
    Refused(EnergyRefusal),
}

pub(super) struct EnergyRefusal {
    pub(super) enclosure: ScaledVal,
    pub(super) ohmic_v: ScaledPairErr,
    defect: ScaledPairErr,
}

impl TrialEnergy<'_> {
    pub(super) fn check(
        self,
        midpoint: &[[ScaledPairErr; 3]],
        volume: ScaledPairErr,
        limit: f64,
        budget: &mut HallCtBudget,
        site_cost: u64,
    ) -> Result<EnergyCheck, HallCtError> {
        let mut bill = || budget.charge(site_cost);
        let net_v = energy_minus_external_num(
            self.model,
            self.before,
            self.after,
            self.external_curl,
            self.timestep,
            &mut bill,
        )?;
        let ohmic_v = if self.model.resistivity() > 0.0 {
            ohmic_dissipation_v(self.model, midpoint, self.timestep, &mut bill)?
        } else {
            ScaledPairErr::ZERO
        };
        let defect = ScaledPairErr::sum_slice(&[net_v, ohmic_v]).div_exact(volume);
        let enclosure = defect.abs_up();
        if enclosure.abs_up_le_f64(limit) {
            Ok(EnergyCheck::Accepted { ohmic_v, defect })
        } else {
            Ok(EnergyCheck::Refused(EnergyRefusal {
                enclosure,
                ohmic_v,
                defect,
            }))
        }
    }

    pub(super) fn replay_zero(
        &self,
        refusal: &EnergyRefusal,
        budget: &mut HallCtBudget,
        site_cost: u64,
        receipt_reserve: u64,
    ) -> Result<bool, HallCtError> {
        let (lower, upper) = refusal.defect.to_f64_ne_bounds(HallCtStage::Energy);
        if lower.is_ok_and(|value| value > 0.0) || upper.is_ok_and(|value| value < 0.0) {
            return Ok(false);
        }

        // An optional replay gets one pass for the lattice and one for the residue.
        budget.check_cancellation()?;
        if site_cost
            .checked_mul(2)
            .and_then(|cost| cost.checked_add(receipt_reserve))
            .is_none_or(|cost| cost > budget.remaining())
        {
            return Ok(false);
        }
        let Some(inputs) = ReplayInputs::from_trial(self, refusal.enclosure) else {
            return Ok(false);
        };
        let [h0, h1, h2] = inputs.spacing_uppers;
        // A lower lattice base only increases the scaled upper bound.
        if !bound_fits(inputs.base, inputs.enclosure_upper, h0, h1, h2) {
            return Ok(false);
        }
        budget.charge(site_cost)?;
        let Some(base) = self.lattice_base(inputs.base) else {
            return Ok(false);
        };
        if !bound_fits(base, inputs.enclosure_upper, h0, h1, h2) {
            return Ok(false);
        }
        budget.charge(site_cost)?;
        Ok(self
            .replay_residue(inputs, base)
            .is_some_and(|sum| accept(sum, base, inputs.enclosure_upper, h0, h1, h2)))
    }

    fn lattice_base(&self, mut base: i32) -> Option<i32> {
        for site in 0..self.model.site_count() {
            let flux = self.before[site].iter().chain(&self.after[site]);
            let curl = self
                .external_curl
                .into_iter()
                .flat_map(|terms| terms[site].iter().flatten());
            for &value in flux.chain(curl) {
                if let Some(exponent) = lowest_exponent(decode(value.to_bits())?) {
                    base = base.min(exponent);
                }
            }
        }
        Some(base)
    }

    fn replay_residue(&self, inputs: ReplayInputs, base: i32) -> Option<u128> {
        let aligned = |value: f64| residue(decode(value.to_bits())?, base);
        let [h0, h1, h2] = inputs.spacing;
        let (h0, h1, h2) = (residue(h0, base)?, residue(h1, base)?, residue(h2, base)?);
        let h_squared = [square(h0), square(h1), square(h2)];
        let volume_squared = volume_squared(h0, h1, h2);
        let one = residue(
            Dyadic {
                coefficient: 1,
                exponent: 0,
            },
            base,
        )?;
        let dt = residue(inputs.timestep, base)?;
        let ohmic_scale = ohmic_scale(one, dt, residue(inputs.resistivity, base)?);
        let mut sum = 0;
        for site in 0..self.model.site_count() {
            let before = self.before[site];
            let after = self.after[site];
            let minus = self.model.minus(site);
            let b0 = [
                aligned(before[0])?,
                aligned(before[1])?,
                aligned(before[2])?,
            ];
            let b1 = [aligned(after[0])?, aligned(after[1])?, aligned(after[2])?];
            let jump = |direction: usize, component: usize| {
                let neighbor = minus[direction];
                Some(backward_jump(
                    b0[component],
                    b1[component],
                    aligned(self.before[neighbor][component])?,
                    aligned(self.after[neighbor][component])?,
                ))
            };
            for a in 0..3 {
                let (j, k) = ((a + 1) % 3, (a + 2) % 3);
                let signed_curl = if let Some(external) = self.external_curl {
                    let [c0, c1, c2, c3] = external[site][a];
                    (aligned(c0)?, aligned(c1)?, aligned(c2)?, aligned(c3)?)
                } else {
                    (0, 0, 0, 0)
                };
                let weights = AxisWeights {
                    one,
                    volume_squared,
                    dt,
                    ohmic_scale,
                    h_a_squared: h_squared[a],
                    h_j_squared: h_squared[j],
                    h_k_squared: h_squared[k],
                };
                let terms = AxisTerms {
                    before: b0[a],
                    after: b1[a],
                    signed_curl,
                    backward_j_bk: jump(j, k)?,
                    backward_k_bj: jump(k, j)?,
                };
                sum = add_residue(sum, axis_residue(weights, terms));
            }
        }
        Some(sum)
    }
}

#[derive(Clone, Copy)]
struct ReplayInputs {
    spacing: [Dyadic; 3],
    spacing_uppers: [i32; 3],
    timestep: Dyadic,
    resistivity: Dyadic,
    enclosure_upper: i32,
    base: i32,
}

impl ReplayInputs {
    fn from_trial(trial: &TrialEnergy<'_>, enclosure: ScaledVal) -> Option<Self> {
        let [hx, hy, hz] = trial.model.spacing();
        let spacing = [
            decode(hx.to_bits())?,
            decode(hy.to_bits())?,
            decode(hz.to_bits())?,
        ];
        let timestep = decode(trial.timestep.to_bits())?;
        let resistivity = decode(trial.model.resistivity().to_bits())?;
        let enclosure_upper = upper_exponent(decode_scaled(enclosure.m.to_bits(), enclosure.e)?)?;
        let spacing_uppers = [
            upper_exponent(spacing[0])?,
            upper_exponent(spacing[1])?,
            upper_exponent(spacing[2])?,
        ];
        let base = spacing
            .into_iter()
            .chain([timestep, resistivity])
            .filter_map(lowest_exponent)
            .fold(0, i32::min);
        Some(Self {
            spacing,
            spacing_uppers,
            timestep,
            resistivity,
            enclosure_upper,
            base,
        })
    }
}
