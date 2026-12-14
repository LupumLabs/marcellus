//! Phasewise pressure and normal-stress radii from both tubes.
//!
//! At an exact instant of cell `c`, per mode and phase, with `X`, `X~` the
//! cell's state and rate envelopes and the exact defect at that instant:
//!
//! ```text
//! A   = d + (2 C_m)^(1/2) X~ + (R h/(2 mu))^(1/2) X,   C_m = rho h^2 (1/2 + 1/Q)/(4 mu)
//! n_1 = (h/(4 mu))^(1/2) A,  n_c = (Q h/mu)^(1/2) A,  n_2 = n_c + Q n_1/2^(1/2),  v = (2/(rho h))^(1/2) X~
//! |pi(1)| <= (2 R)^(1/2) X + |G_n| + (2 mu/h) n_2
//! |pi(r)| <= |pi(1)| + (1 - r)^(1/2) (rho h v + (mu/h)(n_c + 2^(1/2) Q n_1) + ||F||)
//! |T_zz(r)| <= |pi(r)| + (2 mu/h) n_2;   at r = 1 also <= |G_n| + (2 R)^(1/2) X
//! ```
//!
//! Every root is rounded up and every term is nonnegative, so each radius
//! is an upper bound in Pa for the phase coefficient of the error, keyed by
//! the exact instant and depth.

use super::envelope::{
    PhaseNormalStress, PhasePressure, PhaseSurfaceNormalStress, Radius, RateCell, RateEnergy,
    RateLoss, ResponseTube, StateEnergy, TubeAxis, TubeRefusal, TubeWindow,
};
use super::exact::{self, Rational, magnitude, sqrt_upper};
use crate::free_surface::response::detail::same_loads;

/// Exact phasewise radii, Pa, of one mode and phase: at one instant and
/// depth of one cell, each summing the state, rate and defect contributions
/// to that one output; or across one join at one depth.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhaseStressRadius {
    pressure: Radius<PhasePressure>,
    normal_stress: Radius<PhaseNormalStress>,
}

impl PhaseStressRadius {
    /// `|p - p~|` of this mode and phase.
    pub fn pressure(&self) -> &Radius<PhasePressure> {
        &self.pressure
    }
    /// `|T_zz - T~_zz|` on the reference plane through this depth.
    pub fn normal_stress(&self) -> &Radius<PhaseNormalStress> {
        &self.normal_stress
    }
}

fn up(value: &Rational) -> Rational {
    sqrt_upper(value)
}

fn admitted(values: [&Rational; 2]) -> Result<(), TubeRefusal> {
    if values
        .iter()
        .any(|value| exact::bits(value) > exact::CAPACITY_BITS)
    {
        Err(TubeRefusal::ArithmeticCapacity)
    } else {
        Ok(())
    }
}

impl ResponseTube {
    /// The surface normal-stress radius from the state tube alone: the
    /// continuum's equals `N - R eta`, so the error is `G_n - R epsilon`.
    pub fn surface_normal_stress(
        &self,
        cell: usize,
        theta: u64,
        mode: usize,
        phase: usize,
    ) -> Result<Radius<PhaseSurfaceNormalStress>, TubeRefusal> {
        let record = self.cells().get(cell).ok_or(TubeRefusal::Cell)?;
        let instant = record.defect().at(theta, mode, phase)?;
        let restoring = &record.defect().constants.modes[mode].restoring;
        let state = record.state().envelope().upper();
        let radius = magnitude(&instant.normal) + up(&(exact::integer(2) * restoring)) * state;
        admitted([&radius, &radius])?;
        let window = TubeWindow::Instant { cell, theta };
        Ok(Radius::new(window, TubeAxis::Envelope, radius))
    }

    /// Pressure and normal-stress radii at the depth word `depth`, `r` in
    /// `[0, 1]`; refused without a bounded rate channel on this cell.
    pub fn stress(
        &self,
        cell: usize,
        theta: u64,
        mode: usize,
        phase: usize,
        depth: u64,
    ) -> Result<PhaseStressRadius, TubeRefusal> {
        let record = self.cells().get(cell).ok_or(TubeRefusal::Cell)?;
        let rate: &Radius<RateEnergy> = match record.rate() {
            RateCell::Bounded(rate) => rate.envelope(),
            RateCell::Unbounded(loss) => return Err(TubeRefusal::Rate(*loss)),
        };
        let r = exact::unit(depth).ok_or(TubeRefusal::Depth)?;
        let defect = record.defect();
        let instant = defect.at(theta, mode, phase)?;
        let state: &Radius<StateEnergy> = record.state().envelope();
        let (x, xr) = (state.upper(), rate.upper());
        let constants = &defect.constants;
        let constant = &constants.modes[mode];
        let (h, rho, mu) = (&constants.depth, &constants.density, &constants.viscosity);
        let (q, restoring) = (&constant.relative, &constant.restoring);
        let one = exact::integer(1);
        let two = exact::integer(2);
        let four = exact::integer(4);
        let half = exact::ratio(1, 2);
        let c_m = rho * h * h * (&half + &one / q) / (&four * mu);
        let a = up(&instant.poloidal_dual)
            + up(&(&two * &c_m)) * xr
            + up(&(restoring * h / (&two * mu))) * x;
        let n1 = up(&(h / (&four * mu))) * &a;
        let nc = up(&(q * h / mu)) * &a;
        let n2 = &nc + q * &n1 * up(&half);
        let mass = rho * h;
        let v = up(&(&two / &mass)) * xr;
        let surface_height = up(&(&two * restoring)) * x;
        let viscous_trace = &two * mu / h * &n2;
        let normal = magnitude(&instant.normal);
        let top = &surface_height + &normal + &viscous_trace;
        let gradient = &mass * &v + mu / h * (&nc + up(&two) * q * &n1) + up(&instant.vertical);
        let pressure = &top + up(&(&one - &r)) * gradient;
        let mut normal_stress = &pressure + &viscous_trace;
        if r == one {
            let surface = &normal + &surface_height;
            if surface < normal_stress {
                normal_stress = surface;
            }
        }
        admitted([&pressure, &normal_stress])?;
        let window = TubeWindow::Depth { cell, theta, depth };
        Ok(PhaseStressRadius {
            pressure: Radius::new(window, TubeAxis::Envelope, pressure),
            normal_stress: Radius::new(window, TubeAxis::Envelope, normal_stress),
        })
    }

    /// Radii for the reference's pressure and normal-stress jumps of one
    /// mode and phase across the join before `cell` at the depth word
    /// `depth`; refused across a load jump or without a bounded rate channel
    /// on either side. The tube pairs the two sides itself: a radius carries
    /// neither its tube nor its mode and phase.
    pub fn join_stress(
        &self,
        cell: usize,
        mode: usize,
        phase: usize,
        depth: u64,
    ) -> Result<PhaseStressRadius, TubeRefusal> {
        let before = cell.checked_sub(1).ok_or(TubeRefusal::Cell)?;
        let left = self.stress(before, 1.0_f64.to_bits(), mode, phase, depth)?;
        let right = self.stress(cell, 0.0_f64.to_bits(), mode, phase, depth)?;
        Ok(PhaseStressRadius {
            pressure: self.join(&left.pressure, &right.pressure)?,
            normal_stress: self.join(&left.normal_stress, &right.normal_stress)?,
        })
    }

    /// The reference's jump of one output across the join before a cell,
    /// from its radii at one depth at the end of the cell before (`left`)
    /// and the start of the cell (`right`). Pressure and normal stress of
    /// the continuum are continuous across a join with continuous load, so
    /// the jump of the reference is at most the sum of the one-sided radii.
    ///
    /// Invariant: both radii are this tube's, of one mode and phase. Every
    /// depth-keyed output is a pressure or a normal stress.
    pub(super) fn join<O>(
        &self,
        left: &Radius<O>,
        right: &Radius<O>,
    ) -> Result<Radius<O>, TubeRefusal> {
        let (
            TubeWindow::Depth {
                cell: before,
                theta: end,
                depth,
            },
            TubeWindow::Depth {
                cell,
                theta: start,
                depth: other,
            },
        ) = (left.window(), right.window())
        else {
            return Err(TubeRefusal::Key);
        };
        if before.checked_add(1) != Some(cell)
            || depth != other
            || exact::unit(end) != Some(exact::integer(1))
            || exact::unit(start) != Some(exact::zero())
        {
            return Err(TubeRefusal::Key);
        }
        let cells = self.cells();
        let (Some(previous), Some(next)) = (cells.get(before), cells.get(cell)) else {
            return Err(TubeRefusal::Cell);
        };
        let (previous, next) = (&previous.defect().identity, &next.defect().identity);
        if !same_loads(&previous.end_load, &next.start_load) {
            return Err(TubeRefusal::Rate(RateLoss::LoadJump { cell }));
        }
        let jump = left.upper() + right.upper();
        admitted([&jump, &jump])?;
        let window = TubeWindow::JoinDepth { cell, depth };
        Ok(Radius::new(window, TubeAxis::Join, jump))
    }
}
