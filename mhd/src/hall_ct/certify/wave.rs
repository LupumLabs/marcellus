//! Conditional field comparison for an unforced pure-Hall run.
//!
//! The reference is a positive periodic layer model, evolved by weak midpoint
//! steps with the same durations. The observed field is the pair of transverse
//! face densities on each x-line. Use the centered two-cell reconstruction,
//! with half the sum of squared circuit errors (including the odd double cover).
//! The bound applies separately to every tangential copy.
//!
//! The caller establishes physical registration, exact hat moments and point
//! samples, coefficient and initial energy bounds, and the weak realization.
//! The live solver need not use the reference material or preserve symmetry.
//! We measure its actual departures from the comparison equation. Native buffer
//! traversal and outward arithmetic are trusted. No continuous-time accuracy
//! or nonlinear uniqueness claim is made.
//!
//! On a unit grid, let the reciprocal coefficient on [i, i+1] be `rho[i]`.
//! Each hat integrates with weights 3/4 and 1/4 on the two half links.
//! Use piecewise linear interpolation of the initial samples, whose squared
//! form norm is at most four here.
//!
//! ```
//! use mhd::certs::hall::resistance::hat_moments;
//! use mhd::hall_ct::{HallCtBudget, HallCtGridLimits, HallCtLimits, HallCtSpec,
//!     HallCtState, HallCtWorkspace, certify::wave::{WaveGraph, WaveReference, WaveRun}};
//! use std::num::NonZeroU32;
//!
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! let rho = [1_u32, 1, 2, 2];
//! let hats = [0, 1, 2, 3].map(|i| {
//!     let (l, r) = (rho[(i + 3) % 4], rho[i]);
//!     hat_moments(3*l + r, l + 3*r).unwrap()
//! });
//! let cap = HallCtGridLimits { max_sites: 4 };
//! let mut spec = HallCtSpec::uniform([4, 1, 1], [1.0; 3], 1.0, 0.0, cap)?;
//! for (i, k) in spec.hall_coefficient.iter_mut().enumerate() {
//!     *k = 2.0 / f64::from(rho[(i + 3) % 4] + rho[i]);
//! }
//! let model = spec.build(cap)?;
//! let mut workspace = HallCtWorkspace::for_model(&model)?;
//! let samples = [1.0, 0.0, -1.0, 0.0].map(|y| [y, 0.0]);
//! let flux = samples.map(|[y, z]| [1.0, y, z]).to_vec();
//! let mut state = HallCtState::new(model, flux, 0.0, 0.0)?;
//! let reference = WaveReference {
//!     guide: 1.0, coefficient_floor: 0.5, resistance_unit: 0.25,
//!     energy_norm: 2.0, graph: WaveGraph::Raw,
//! };
//! let limits = HallCtLimits {
//!     max_iterations: NonZeroU32::new(64).unwrap(), relaxation: 1.0,
//!     faraday_residual: 1e-12, divergence: 1e-12, energy_balance: 1e-10,
//! };
//! let mut budget = HallCtBudget::new(100_000);
//! let mut run = WaveRun::new(&mut state, reference, &hats, &samples, &mut budget)?;
//! for dt in [0.015625, 0.03125, 0.0078125] {
//!     run.advance(dt, limits, 128.0, &mut workspace, &mut budget)?;
//! }
//! let bound = run.certificate();
//! assert_eq!(bound.step, 3);
//! assert_eq!(bound.initial, 0.0);
//! assert!(bound.accumulated_defect < 1e-10);
//! # Ok(())
//! # }
//! ```

#[cfg(test)]
mod layer_tests;
mod measure;

use super::{
    CertifyError,
    scaled_bounds::{
        scaled_to_f64_up, sqrt_scaled_val_up as sqrt, u64_to_scaled_up, u128_to_scaled_up,
    },
};
use crate::{
    certs::hall::resistance::{
        Chains, HatMoments, Link, MomentError, ResistanceError, compare, corrected_links,
    },
    hall_ct::{
        HallCtBudget, HallCtControl, HallCtError, HallCtLimits, HallCtReceipt, HallCtState,
        HallCtWorkspace, arith::ScaledVal, try_vec_filled,
    },
};
use measure::Line;

/// Which comparison equation to test against the stored field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WaveGraph {
    /// Integrated link resistance. Includes the measured prefix discrepancy.
    Raw,
    /// Assemble neighboring hats. Charge departures from the corrected dynamics.
    Corrected,
}

/// Physical inputs common to every step. All binary64 parameters denote exact reals.
#[derive(Clone, Copy, Debug)]
pub struct WaveReference {
    /// Fixed signed guide density in tesla.
    pub guide: f64,
    /// Positive physical resistance represented by one integer hat unit.
    pub resistance_unit: f64,
    /// Positive lower bound on the physical coefficient.
    pub coefficient_floor: f64,
    /// Upper bound on the initial form norm over one physical period.
    /// Equivalently, the square root of half the sum of circuit energies.
    pub energy_norm: f64,
    /// Graph used for both the spatial bound and every numerical defect.
    pub graph: WaveGraph,
}

/// Outward bounds for the installed state relative to the start of this run.
/// Field errors are in tesla times the square root of meters.
#[derive(Clone, Copy, Debug, PartialEq)]
#[non_exhaustive]
pub struct WaveCertificate {
    /// Installed solver step, including steps preceding this comparison.
    pub step: u64,
    /// Sum of absolute guide times duration since the comparison started.
    pub guide_time: f64,
    /// Reference-to-graph error including sampling and registration.
    pub spatial: f64,
    /// Initial difference between the first x-line and the supplied samples.
    pub initial: f64,
    /// Sum of full mass norms of undivided midpoint residuals.
    pub accumulated_defect: f64,
    /// Departure of the terminal copies from the first x-line.
    pub observation: f64,
    /// Upper bound on the centered transverse field error for each x-line.
    pub field_error: f64,
}

/// A refused attempt leaves the trajectory and any prior certificate intact.
#[derive(Debug, thiserror::Error)]
pub enum WaveError {
    /// Invalid input or unrepresentable outward readout.
    #[error(transparent)]
    Check(#[from] CertifyError),
    /// The hats could not be assembled into a periodic reference.
    #[error(transparent)]
    Moments(#[from] MomentError),
    /// Invalid resistance chain.
    #[error(transparent)]
    Resistance(#[from] ResistanceError),
    /// Invalid reference parameters or error limit.
    #[error("expected a finite guide, positive unit and floor, and nonnegative finite bounds")]
    Parameters,
    /// The measurements and samples must cover the entire x period.
    #[error("expected {expected} hat pairs and samples, got {moments} and {samples}")]
    Shape {
        /// Number of x sites.
        expected: usize,
        /// Supplied hat pairs.
        moments: usize,
        /// Supplied samples.
        samples: usize,
    },
    /// A sample has a nonfinite component.
    #[error("nonfinite reference sample at x site {0}")]
    Sample(usize),
    /// The requested bound could not be established.
    #[error("wave error bound {bound} exceeds {limit}")]
    Limit {
        /// Computed upper bound.
        bound: f64,
        /// Requested maximum.
        limit: f64,
    },
    /// Solver, allocation, budget or cancellation failure.
    #[error(transparent)]
    Solver(#[from] HallCtError),
}

/// A contiguous comparison. Exclusive access prevents unmeasured transitions.
/// Drop the run to release the installed state without discarding its progress.
#[derive(Debug)]
pub struct WaveRun<'s> {
    state: &'s mut HallCtState,
    line: Line,
    reference: WaveReference,
    eta: ScaledVal,
    initial: ScaledVal,
    time: ScaledVal,
    defects: ScaledVal,
    certificate: WaveCertificate,
}

fn square(x: ScaledVal) -> ScaledVal {
    x.mul_abs_up(x)
}

fn inverse_budget(
    width: ScaledVal,
    n: usize,
    chains: Chains,
    reference: WaveReference,
) -> ScaledVal {
    let floor = ScaledVal::from_f64(reference.coefficient_floor);
    let cell = square(width).div_abs_up(floor).scale_exp(-2);
    if reference.graph == WaveGraph::Corrected {
        return cell;
    }
    let (count, peak) = match chains {
        Chains::Even { even, odd } => (n / 2, even.peak.max(odd.peak)),
        Chains::Odd(circuit) => (n, circuit.peak),
    };
    let length = u64_to_scaled_up(count as u64).mul_abs_up(width);
    let drift = u128_to_scaled_up(peak).mul_abs_up(ScaledVal::from_f64(reference.resistance_unit));
    cell.add_abs_up(length.mul_abs_up(drift).scale_exp(1))
}

// CellBudget.spatial. Take square roots after division so no denominator
// is rounded upwards. The same envelope applies to both circuit energies.
fn spatial(
    width: ScaledVal,
    reference: WaveReference,
    eta: ScaledVal,
    time: ScaledVal,
) -> ScaledVal {
    let floor = ScaledVal::from_f64(reference.coefficient_floor);
    let ratio = square(width).div_abs_up(floor);
    let delta = sqrt(ratio.scale_exp(-1));
    let transfer = ScaledVal::from_f64(6.0)
        .add_abs_up(time)
        .mul_abs_up(sqrt(delta));
    let graph = ScaledVal::from_f64(2.0)
        .add_abs_up(time)
        .add_abs_up(sqrt(eta).scale_exp(1))
        .mul_abs_up(sqrt(sqrt(eta)));
    transfer
        .add_abs_up(delta.scale_exp(1))
        .add_abs_up(graph)
        .add_abs_up(delta)
        .add_abs_up(sqrt(ratio).scale_exp(-1))
        .mul_abs_up(ScaledVal::from_f64(reference.energy_norm))
}

impl<'s> WaveRun<'s> {
    /// Start at the installed field. Supply exact reference point samples
    /// `[By, Bz]` at x nodes and registered forward-link hats in material-site
    /// order. Each link spans twice the x spacing through its material site.
    /// Allocates one link per x site. Bills three line passes and one grid pass.
    pub fn new(
        state: &'s mut HallCtState,
        reference: WaveReference,
        moments: &[HatMoments],
        samples: &[[f64; 2]],
        budget: &mut HallCtBudget,
    ) -> Result<Self, WaveError> {
        budget.check_cancellation()?;
        let model = state.model();
        if model.resistivity() != 0.0 {
            return Err(CertifyError::NonzeroResistivity.into());
        }
        let n = model.extents()[0];
        if moments.len() != n || samples.len() != n {
            return Err(WaveError::Shape {
                expected: n,
                moments: moments.len(),
                samples: samples.len(),
            });
        }
        if !reference.guide.is_finite()
            || !reference.resistance_unit.is_finite()
            || reference.resistance_unit <= 0.0
            || !reference.coefficient_floor.is_finite()
            || reference.coefficient_floor <= 0.0
            || !reference.energy_norm.is_finite()
            || reference.energy_norm < 0.0
        {
            return Err(WaveError::Parameters);
        }
        if n < 3 {
            return Err(ResistanceError::ShortPeriod.into());
        }
        budget.charge(n as u64)?;
        let mut links = try_vec_filled(
            n,
            Link {
                discrete: 0,
                reference: 0,
            },
        )?;
        corrected_links(moments, &mut links)?;
        budget.charge(n as u64)?;
        let chains = compare(&links)?;
        let line = Line::new(model.spacing(), links, reference);
        let eta = inverse_budget(line.width(), n, chains, reference);
        let initial = line.initial(state.flux(), samples, budget)?;
        let observation = line.observation(state.flux(), budget)?;
        let time = ScaledVal::ZERO;
        let defects = ScaledVal::ZERO;
        let certificate = WaveCertificate::compose(
            state.step(),
            spatial(line.width(), reference, eta, time),
            initial,
            time,
            defects,
            observation,
        )?;
        budget.check_cancellation()?;
        Ok(Self {
            state,
            line,
            reference,
            eta,
            initial,
            time,
            defects,
            certificate,
        })
    }

    /// The state and bound always describe the same committed prefix.
    pub fn state(&self) -> &HallCtState {
        self.state
    }

    /// Includes the observation bound only at the current endpoint.
    pub fn certificate(&self) -> WaveCertificate {
        self.certificate
    }

    /// Prepare an unforced step and commit only if the updated physical
    /// comparison meets the limit. Bills one line and one grid pass beyond
    /// the native solver. Refusal retains spent work and permits retry.
    pub fn advance(
        &mut self,
        duration: f64,
        limits: HallCtLimits,
        max_field_error: f64,
        workspace: &mut HallCtWorkspace,
        budget: &mut HallCtBudget,
    ) -> Result<HallCtReceipt, WaveError> {
        budget.check_cancellation()?;
        if !max_field_error.is_finite() || max_field_error < 0.0 {
            return Err(WaveError::Parameters);
        }
        let step = self.state.prepare(
            duration,
            HallCtControl::default(),
            limits,
            workspace,
            budget,
        )?;
        let defect =
            self.line
                .defect(step.source_flux(), step.candidate_flux(), duration, budget)?;
        let observation = self.line.observation(step.candidate_flux(), budget)?;
        let time = self.time.add_abs_up(
            ScaledVal::from_f64(duration).mul_abs_up(ScaledVal::from_f64(self.reference.guide)),
        );
        let defects = self.defects.add_abs_up(defect);
        let certificate = WaveCertificate::compose(
            step.receipt().step(),
            spatial(self.line.width(), self.reference, self.eta, time),
            self.initial,
            time,
            defects,
            observation,
        )?;
        if certificate.field_error > max_field_error {
            return Err(WaveError::Limit {
                bound: certificate.field_error,
                limit: max_field_error,
            });
        }
        budget.check_cancellation()?;
        let receipt = step.commit();
        self.time = time;
        self.defects = defects;
        self.certificate = certificate;
        Ok(receipt)
    }
}

impl WaveCertificate {
    fn compose(
        step: u64,
        spatial: ScaledVal,
        initial: ScaledVal,
        time: ScaledVal,
        defects: ScaledVal,
        observation: ScaledVal,
    ) -> Result<Self, CertifyError> {
        let total = spatial
            .add_abs_up(initial)
            .add_abs_up(defects)
            .add_abs_up(observation);
        Ok(Self {
            step,
            guide_time: scaled_to_f64_up(time)?,
            spatial: scaled_to_f64_up(spatial)?,
            initial: scaled_to_f64_up(initial)?,
            accumulated_defect: scaled_to_f64_up(defects)?,
            observation: scaled_to_f64_up(observation)?,
            field_error: scaled_to_f64_up(total)?,
        })
    }
}
