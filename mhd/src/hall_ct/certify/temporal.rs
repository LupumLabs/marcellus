//! One-step error against the continuous-time Hall system on the same grid.

use super::{
    CertifyError,
    geometry::Geometry,
    measure::{FluxNorm, measure, stress},
    scaled_bounds::{one_minus_down, scaled_to_f64_up},
};
use crate::hall_ct::{
    HallCtBudget, HallCtError, HallCtModel, HallCtState,
    arith::{ScaledPairErr, ScaledVal},
    operator::{
        backward_curl_weighted_scaled, forward_curl_exact, gather_hall_faces, hall_cell_emf_num,
        model_volume_exact, scatter_hall_emf,
    },
};

/// Local error from the installed state, in unweighted density norms.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct TemporalCertificate {
    /// Dimensionless one-sided growth bound over the comparison curve.
    pub growth_upper: f64,
    /// Distance between the curve endpoint and the trial, in tesla.
    pub faraday_l2_tesla: f64,
    /// Uniform defect bound in normalized time, including interpolation.
    pub defect_l2_tesla: f64,
    /// Distance from the trial to the semidiscrete ODE endpoint, in tesla.
    pub endpoint_l2_error_tesla: f64,
}

/// Refusal to certify the requested local time accuracy.
#[derive(Debug, thiserror::Error)]
pub enum TemporalError {
    /// Unsupported physics, cancellation, resource exhaustion or arithmetic failure.
    #[error(transparent)]
    Check(#[from] CertifyError),
    /// The unweighted density error limit must be finite and nonnegative.
    #[error("invalid temporal error limit")]
    InvalidLimit,
    /// The rational growth bound requires a coefficient below 2^16.
    #[error("temporal growth bound {upper} reaches or exceeds 65536")]
    Growth {
        /// Upper bound on the normalized growth coefficient.
        upper: f64,
    },
    /// The computed bound exceeds the requested accuracy. The true error may be smaller.
    #[error("local time error bound {upper} T exceeds {limit} T")]
    ToleranceExceeded {
        /// Upper bound on the endpoint error, in tesla.
        upper: f64,
        /// Requested maximum error, in tesla.
        limit: f64,
    },
}

type Row = [ScaledPairErr; 3];

/// Disjoint from the accepted midpoint, its current and the Faraday defect.
pub(in crate::hall_ct) struct TemporalScratch<'a> {
    pub start: &'a mut [Row],
    pub field: &'a mut [Row],
    pub raw: &'a mut [Row],
    pub buffer: &'a mut [Row],
    pub curl: &'a mut [Row],
}

pub(in crate::hall_ct) struct TemporalInput<'a> {
    pub state: &'a HallCtState,
    pub candidate: &'a [[f64; 3]],
    pub faraday: &'a [Row],
    pub duration: f64,
    pub unforced: bool,
}

struct Trial<'a> {
    model: &'a HallCtModel,
    initial: &'a [[f64; 3]],
    candidate: &'a [[f64; 3]],
    faraday: &'a [Row],
    duration: ScaledVal,
    volume_sq: ScaledPairErr,
}

impl Trial<'_> {
    // d = h F(midpoint) = x - a - r, even when the candidate has a normal error.
    fn displacement(&self, i: usize, a: usize) -> ScaledPairErr {
        ScaledPairErr::sum_slice(&[
            ScaledPairErr::from_f64(self.candidate[i][a]),
            ScaledPairErr::from_f64(-self.initial[i][a]),
            self.faraday[i][a].neg(),
        ])
    }

    fn increment(&self, curl: ScaledPairErr) -> ScaledPairErr {
        curl.mul_scaled(self.duration)
            .neg()
            .div_exact(self.volume_sq)
    }
}

fn bill(model: &HallCtModel, passes: u64, budget: &mut HallCtBudget) -> Result<(), CertifyError> {
    let cost = (model.site_count() as u64)
        .checked_mul(passes)
        .ok_or(HallCtError::SiteCountOverflow)?;
    Ok(budget.charge(cost)?)
}

impl TemporalScratch<'_> {
    // After gathering, the input can hold the cell EMF and the face buffer
    // can hold the scattered edge EMF. Only raw current and curl survive.
    fn evaluate(
        &mut self,
        model: &HallCtModel,
        budget: &mut HallCtBudget,
    ) -> Result<(), CertifyError> {
        bill(model, 3, budget)?;
        backward_curl_weighted_scaled(model, self.field, self.raw);
        gather_hall_faces(model, self.field, self.buffer, self.curl);
        bill(model, 3, budget)?;
        hall_cell_emf_num(model, self.raw, self.curl, self.field);
        scatter_hall_emf(model, self.field, self.buffer);
        forward_curl_exact(model, self.buffer, self.curl);
        Ok(())
    }

    fn sample(
        &mut self,
        trial: &Trial<'_>,
        geometry: &Geometry,
        s: f64,
        budget: &mut HallCtBudget,
    ) -> Result<ScaledVal, CertifyError> {
        // p(s) = a + s(1-s) v + s² d, v = h F(a). All weights are exact dyadics.
        let v_weight = ScaledVal::from_f64(s * (1.0 - s));
        let d_weight = ScaledVal::from_f64(s * s);
        bill(trial.model, 1, budget)?;
        for (i, row) in self.field.iter_mut().enumerate() {
            *row = std::array::from_fn(|a| {
                ScaledPairErr::sum_slice(&[
                    ScaledPairErr::from_f64(trial.initial[i][a]),
                    self.start[i][a].mul_scaled(v_weight),
                    trial.displacement(i, a).mul_scaled(d_weight),
                ])
            });
        }
        self.evaluate(trial.model, budget)?;

        // Normalized velocity minus h F(p(s)), in flux units.
        let v_weight = ScaledVal::from_f64(1.0 - 2.0 * s);
        let d_weight = ScaledVal::from_f64(2.0 * s);
        let mut norm = FluxNorm::new();
        bill(trial.model, 1, budget)?;
        for (i, row) in self.field.iter_mut().enumerate() {
            *row = std::array::from_fn(|a| {
                ScaledPairErr::sum_slice(&[
                    self.start[i][a].mul_scaled(v_weight),
                    trial.displacement(i, a).mul_scaled(d_weight),
                    trial.increment(self.curl[i][a]).neg(),
                ])
            });
            norm.observe(row);
        }
        norm.enclose(geometry, self.field, budget)
    }

    pub(in crate::hall_ct) fn check(
        &mut self,
        input: TemporalInput<'_>,
        limit: f64,
        budget: &mut HallCtBudget,
    ) -> Result<TemporalCertificate, TemporalError> {
        if !(limit.is_finite() && limit >= 0.0) {
            return Err(TemporalError::InvalidLimit);
        }
        let TemporalInput {
            state,
            candidate,
            faraday,
            duration,
            unforced,
        } = input;
        let model = state.model();
        let initial = state.flux();
        let geometry = Geometry::new(model, unforced, duration)?;
        let volume = model_volume_exact(model);
        let trial = Trial {
            model,
            initial,
            candidate,
            faraday,
            duration: ScaledVal::from_f64(duration),
            volume_sq: volume.mul_exact(volume),
        };

        bill(model, 1, budget)?;
        for (dst, src) in self.field.iter_mut().zip(initial) {
            *dst = src.map(ScaledPairErr::from_f64);
        }
        self.evaluate(model, budget)?;
        let first = measure(model, &geometry, self.raw, faraday, self.buffer, budget)?;

        // The three Bernstein controls are a, a+v/2 and a+d.
        bill(model, 2, budget)?;
        for (i, row) in self.start.iter_mut().enumerate() {
            *row = self.curl[i].map(|z| trial.increment(z));
            self.field[i] = std::array::from_fn(|a| {
                ScaledPairErr::sum_slice(&[
                    ScaledPairErr::from_f64(initial[i][a]),
                    row[a].mul_scaled(ScaledVal::from_f64(0.5)),
                ])
            });
        }
        backward_curl_weighted_scaled(model, self.field, self.raw);
        let middle = stress(model, &geometry, self.raw, self.buffer, budget)?;
        let mut peak = ScaledVal::ZERO;
        for s in [0.25, 0.5, 0.75, 1.0] {
            peak = peak.max_abs(self.sample(&trial, &geometry, s, budget)?);
        }
        // The last sample leaves the current at p(1) in raw.
        let last = stress(model, &geometry, self.raw, self.buffer, budget)?;
        let growth_upper = scaled_to_f64_up(
            geometry
                .half
                .mul_abs_up(first.stress.max_abs(middle).max_abs(last)),
        )?;
        // Quartic interpolation at the quarter nodes. The defect at zero vanishes.
        let defect = peak.mul_abs_up(ScaledVal::from_f64(2.25));
        let amplified = defect.mul_abs_up(amplification(growth_upper)?);
        let upper = scaled_to_f64_up(first.residual.add_abs_up(amplified))?;
        budget.check_cancellation().map_err(CertifyError::from)?;
        if upper > limit {
            return Err(TemporalError::ToleranceExceeded { upper, limit });
        }
        Ok(TemporalCertificate {
            growth_upper,
            faraday_l2_tesla: scaled_to_f64_up(first.residual)?,
            defect_l2_tesla: scaled_to_f64_up(defect)?,
            endpoint_l2_error_tesla: upper,
        })
    }
}

// The algebraic weight (1 - g s / n)^n avoids a transcendental enclosure.
// With n = 2^16 even g above one is usable. Only scalar bounds are squared.
fn amplification(growth: f64) -> Result<ScaledVal, TemporalError> {
    const SQUARINGS: i32 = 16;
    if growth >= (1 << SQUARINGS) as f64 {
        return Err(TemporalError::Growth { upper: growth });
    }
    let ratio = scaled_to_f64_up(ScaledVal::from_f64(growth).scale_exp(-SQUARINGS))?;
    let margin = ScaledVal::from_f64(one_minus_down(ratio)?);
    let mut factor = ScaledVal::from_f64(1.0).div_abs_up(margin);
    for _ in 0..SQUARINGS {
        factor = factor.mul_abs_up(factor);
    }
    Ok(factor)
}
