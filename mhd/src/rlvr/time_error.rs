//! Outward bounds on the error of a backward Euler Stokes step.
//!
//! The exact flow is the one of the discrete model on the stored grid, with a fixed induction
//! during each step. A velocity error is the square root of a kinetic energy in J.
//!
//! [`StepBound`] evaluates the step equations again, at the installed velocity, pressure and
//! potential. What they leave open limits the distance to the exact backward Euler endpoint, so
//! solver tolerances and rounding are part of every bound.

use navier::cartesian::{Axis3, Grid3};

use super::{RlvrError, TaskPhysics};
use crate::{filled, transfer::visit_weights};

mod outward;

pub(super) use outward::Upper;
use outward::{Interval, floor, norm_floor};

/// An installed step and the fields that closed it.
pub(super) struct InstalledStep<'a> {
    pub(super) physics: &'a TaskPhysics,
    pub(super) grid: &'a Grid3,
    pub(super) timestep: f64,
    pub(super) induction: [f64; 3],
    pub(super) before: &'a [f64],
    pub(super) after: &'a [f64],
    pub(super) pressure: &'a [f64],
    pub(super) potential: &'a [f64],
}

/// What the exact flow could do over one step. All fields after the decays are square roots of J.
#[derive(Clone, Copy, Debug)]
pub(super) struct StepBound {
    /// Fastest viscous and Ohmic decay rates times the timestep.
    viscous_decay: Upper,
    ohmic_decay: Upper,
    /// Decay over the step of the single mode that comes closest to the installed step.
    mode_decay: f64,
    /// Kinetic energy at the installed start.
    start: Upper,
    /// Distance between the installed velocity and the exact backward Euler endpoint.
    solver: Upper,
    /// Temporal loss and viscous loss of the exact backward Euler step.
    loss: Upper,
    viscous: Upper,
    /// Its Ohmic heat in the hottest cell.
    hottest: Upper,
    /// Lower bound on its total Ohmic heat.
    ohmic_floor: f64,
    /// Kinetic energy of what that step changed beyond a single mode of `mode_decay`.
    stray: Upper,
}

/// Bounds on the viscous and Ohmic decay rates of every velocity mode, in 1/s.
///
/// The viscous stencil contributes at most `4 nu sum(1/h^2)`. The potential can only lower the
/// Ohmic power, a velocity component drives the faces of two normals, and both collocations are
/// averages of norm at most one.
fn decay_rates(
    spacing: [f64; 3],
    (density, viscosity, conductivity): (f64, f64, f64),
    induction: [f64; 3],
) -> [Upper; 2] {
    let one = Upper::exact(1.0);
    let stencil = spacing
        .map(|h| one.over(h) * one.over(h))
        .into_iter()
        .fold(Upper::ZERO, |sum, x| sum + x);
    let squares = induction.map(|b| Upper::exact(b.abs()) * Upper::exact(b.abs()));
    let largest = squares.into_iter().fold(Upper::ZERO, Upper::max);
    let field = squares.into_iter().fold(largest, |sum, x| sum + x);
    [
        Upper::exact(4.0) * Upper::exact(viscosity) * stencil,
        (Upper::exact(conductivity) * field).over(density),
    ]
}

impl StepBound {
    /// Measure the step equations at the installed fields.
    ///
    /// Let `e` be the divergence-free part of the installed velocity minus the exact backward Euler
    /// endpoint, `q` the rest, `r` the momentum residual and `s` the divergence of the current
    /// density. Testing the difference of the two systems with `e` gives
    ///
    /// `|e| <= dt |r| + dt sqrt(R / (rho sigma)) |y| + sqrt(R dt) |q| / 2`
    ///
    /// for the Ohmic rate `R`, the smallest conductivity `sigma` and the least flow `y` with
    /// divergence `s`. The least flow with a given divergence `d` is at most `L |d| / 4` on a
    /// periodic box with largest side `L`, which bounds `y` and `q`.
    pub(super) fn measure(step: &InstalledStep<'_>) -> Result<Self, RlvrError> {
        let &InstalledStep {
            physics,
            grid,
            timestep,
            induction,
            before,
            after,
            pressure,
            potential,
        } = step;
        let &TaskPhysics::PeriodicStokes {
            density,
            viscosity,
            ref conductivity,
            transfer,
            ..
        } = physics
        else {
            return Err(RlvrError::InvalidTask);
        };
        let (cells, faces) = (grid.cells(), grid.face_count());
        if [before, after, conductivity].map(<[f64]>::len) != [faces; 3]
            || [pressure, potential].map(<[f64]>::len) != [cells; 2]
        {
            return Err(RlvrError::InvalidTask);
        }
        let zeros = |len| filled(len, Interval::ZERO).map_err(|_| RlvrError::Allocation);
        let spacing = grid.spacing();
        let neighbor = |cell: usize, axis: usize, forward| {
            grid.neighbor(cell, [Axis3::X, Axis3::Y, Axis3::Z][axis], forward)
                .expect("cell of the grid")
        };
        // Difference quotient of a cell field along the normal of a face.
        let gradient = |field: &[f64], face: usize| {
            let (axis, tail) = (face / cells, face % cells);
            let head = field[neighbor(tail, axis, true)];
            (Interval::word(head) - Interval::word(field[tail])).over(spacing[axis])
        };
        let divergence = |flux: &dyn Fn(usize) -> Interval, cell: usize| {
            (0..3).fold(Interval::ZERO, |sum, axis| {
                let back = neighbor(cell, axis, false);
                let change = flux(axis * cells + cell) - flux(axis * cells + back);
                sum + change.over(spacing[axis])
            })
        };
        // Lever of a velocity component on the electric field along a face normal.
        let lever = |face: usize, component: usize| match (component + 3 - face / cells) % 3 {
            1 => induction[(component + 1) % 3],
            2 => -induction[(component + 2) % 3],
            _ => 0.0,
        };

        let mut field = zeros(faces)?;
        visit_weights(grid, transfer, |face, component, slot, weight| {
            let drive = Interval::word(after[slot]).times(weight);
            field[face] = field[face] + drive.times(lever(face, component));
        });
        for (face, field) in field.iter_mut().enumerate() {
            *field = *field - gradient(potential, face);
        }
        let current = |face: usize| field[face].times(conductivity[face]);
        // The force on the fluid is minus the transpose of the drive.
        let mut drag = zeros(faces)?;
        visit_weights(grid, transfer, |face, component, slot, weight| {
            let pull = current(face).times(weight).times(lever(face, component));
            drag[slot] = drag[slot] + pull;
        });

        let mut shear = zeros(3 * faces)?;
        for (slot, shear) in shear.iter_mut().enumerate() {
            let (axis, face) = (slot / faces, slot % faces);
            let ahead = face / cells * cells + neighbor(face % cells, axis, true);
            let change = Interval::word(after[ahead]) - Interval::word(after[face]);
            *shear = change.over(spacing[axis]);
        }
        let momentum = |face: usize| {
            let change = Interval::word(after[face]) - Interval::word(before[face]);
            let base = face / cells * cells;
            let laplacian = (0..3).fold(Interval::ZERO, |sum, axis| {
                let back = base + neighbor(face % cells, axis, false);
                let bend = shear[axis * faces + face] - shear[axis * faces + back];
                sum + bend.over(spacing[axis])
            });
            change.over(timestep) - laplacian.times(viscosity)
                + gradient(pressure, face)
                + drag[face].over(density)
        };

        let norm = |len: usize, entry: &dyn Fn(usize) -> Interval| {
            Upper::norm((0..len).map(|i| entry(i).magnitude()))
        };
        let quarter_side = (0..3)
            .map(|axis| Upper::exact(grid.shape()[axis] as f64) * Upper::exact(spacing[axis]))
            .fold(Upper::ZERO, Upper::max)
            * Upper::exact(0.25);
        let loose_velocity = quarter_side
            * norm(cells, &|cell| {
                divergence(&|face| Interval::word(after[face]), cell)
            });
        let loose_current = quarter_side * norm(cells, &|cell| divergence(&current, cell));

        let least = conductivity.iter().copied().fold(f64::INFINITY, f64::min);
        let most = conductivity.iter().copied().fold(0.0, f64::max);
        let [viscous_rate, ohmic_rate] =
            decay_rates(spacing, (density, viscosity, most), induction);
        let dt = Upper::exact(timestep);
        let half = Upper::exact(0.5);
        let volume = Upper::exact(grid.cell_volume()).sqrt();
        // Turns a velocity norm into the square root of a kinetic energy.
        let mass = Upper::exact(density).sqrt() * volume * half.sqrt();
        // Roots first, because the quotient of the squares can overflow.
        let root_least = floor(least.sqrt());
        let push = ohmic_rate
            .sqrt()
            .over(floor(density.sqrt()))
            .over(root_least);
        let velocity_error = dt * norm(faces, &momentum)
            + dt * push * loose_current
            + (Upper::exact(1.0) + half * (ohmic_rate * dt).sqrt()) * loose_velocity;
        let solver = mass * velocity_error;

        let two = Upper::exact(2.0);
        let change = |face: usize| Interval::word(after[face]) - Interval::word(before[face]);
        // A cell gets half of the heat of each of its faces.
        let hottest = (0..cells)
            .map(|cell| {
                Upper::norm((0..6).map(|side| {
                    let axis = side / 2;
                    let tail = if side % 2 == 0 {
                        cell
                    } else {
                        neighbor(cell, axis, false)
                    };
                    let face = axis * cells + tail;
                    Upper::exact(conductivity[face]).sqrt() * field[face].magnitude()
                }))
            })
            .fold(Upper::ZERO, Upper::max);
        let mode_decay = nearest_mode(before, after);
        let stray = |face: usize| change(face) + Interval::word(after[face]).times(mode_decay);
        let grown = Upper::exact(1.0) + Upper::exact(mode_decay);
        let friction =
            mass * (two * Upper::exact(viscosity)).sqrt() * norm(3 * faces, &|i| shear[i]);
        // The heat of currents that conserve charge is less by at most the heat of the least flow.
        let conserved = norm_floor(
            field
                .iter()
                .zip(conductivity)
                .map(|(field, sigma)| floor(floor(sigma.sqrt()) * field.mignitude())),
        );
        let conserved = floor(conserved - loose_current.over(root_least).get());
        let to_heat = floor(floor(timestep.sqrt()) * floor(grid.cell_volume().sqrt()));
        // A velocity error `z` dissipates at most `2 rate dt z^2` over the step.
        let extra = |rate: Upper| (two * rate * dt).sqrt() * solver;
        Ok(Self {
            viscous_decay: viscous_rate * dt,
            ohmic_decay: ohmic_rate * dt,
            mode_decay,
            start: mass * norm(faces, &|face| Interval::word(before[face])),
            solver,
            loss: mass * norm(faces, &change) + solver,
            viscous: dt.sqrt() * friction + extra(viscous_rate),
            hottest: half.sqrt()
                * (dt.sqrt() * volume * (hottest + loose_current.over(root_least))
                    + extra(ohmic_rate)),
            ohmic_floor: floor(floor(to_heat * conserved) - extra(ohmic_rate).get()),
            stray: mass * norm(faces, &stray) + grown * solver,
        })
    }

    /// Distance between the installed velocity and the exact flow from the same start.
    ///
    /// The exact flow multiplies a mode of rate `r` by `exp(-x)` with `x = r dt`, and backward Euler
    /// by `1 / (1 + x)`. The two endpoints differ by `(1 - (1 + x) exp(-x)) / x` times the change of
    /// that mode over the step. This factor is at most `x / 2` and peaks below 0.2985 at `x = 1.79`.
    /// The temporal loss is the kinetic energy of the change. Exact decay never lengthens an earlier
    /// error, so the bounds of successive steps add.
    pub(super) fn velocity_error(&self) -> Upper {
        let decay = self.viscous_decay + self.ohmic_decay;
        let factor = (Upper::exact(0.5) * decay).min(Upper::exact(0.2985));
        factor * self.loss + self.solver
    }

    /// Bound in J on the Ohmic heat that any one cell gets over the step from an exact flow that
    /// starts `earlier` away.
    ///
    /// The root of the heat in one cell obeys the triangle inequality. A cell never gets more than half
    /// of a total, because it shares each of its faces with another cell. Over the step, the exact flow
    /// takes a mode of decay `x` through `h(x, t) = (1 + x) exp(-x t)` times its backward Euler
    /// endpoint, for `t` from 0 to 1. With `m = mode_decay`, compare that flow with `h(m, t)` times the
    /// whole endpoint:
    ///
    /// - The mean square of `h(m, t)` is at most `1 + m`, because `tanh(m) <= m`.
    /// - The rest is `h(x, t) - h(m, t)` in each mode. Its mean square is at most `(x - m)^2 / 3`,
    ///   because that of the derivative of `h` by `x` is largest at `x = 0`. The square of `x - m`
    ///   times the endpoint is the energy of `stray`, and the rest makes heat no faster than the
    ///   Ohmic rate allows.
    ///
    /// No flow makes more heat than its kinetic energy at the start.
    pub(super) fn cell_heat(&self, earlier: Upper) -> Upper {
        // Only a step without a field is free of heat. An installed velocity of zero is not enough,
        // because the exact flow can still move.
        if self.ohmic_decay == Upper::ZERO {
            return Upper::ZERO;
        }
        let grown = Upper::exact(1.0) + Upper::exact(self.mode_decay);
        let rest = (Upper::exact(2.0) * self.ohmic_decay).over(3.0).sqrt() * self.stray;
        let half = Upper::exact(0.5).sqrt();
        let root = grown.sqrt() * self.hottest + half * (rest + self.carried(earlier));
        let root = root.min(half * (self.start + earlier));
        root * root
    }

    /// Lower bound in J on the total Ohmic heat of the same flow.
    ///
    /// Square roots of heats obey the triangle inequality, which gives the first candidate. The exact
    /// flow dissipates at least as much as backward Euler. The second candidate takes the largest
    /// exact viscous loss from that total.
    pub(super) fn ohmic_heat_floor(&self, earlier: Upper) -> f64 {
        let ohmic = self.ohmic_floor;
        let friction = self.apart(self.viscous_decay);
        let shifted = (friction * friction + Upper::exact(2.0) * self.viscous * friction).get();
        let split = floor(floor(floor(ohmic * ohmic) - shifted).sqrt());
        let local = split.max(floor(ohmic - self.apart(self.ohmic_decay).get()));
        let root = floor(local - self.carried(earlier).get());
        floor(root * root)
    }

    /// Bound on the root of the Ohmic heat of an exact flow that starts at `earlier`. It makes no more
    /// than its kinetic energy, nor more than its Ohmic rate allows.
    fn carried(&self, earlier: Upper) -> Upper {
        let share = (Upper::exact(2.0) * self.ohmic_decay).min(Upper::exact(1.0));
        share.sqrt() * earlier
    }

    /// Bound on the root of what the difference between the exact flow and the exact backward Euler
    /// endpoint dissipates by a mechanism of the given `decay`.
    ///
    /// In every mode the mean square of that difference over the step is at most a third of the
    /// squared change of the mode. The mechanism dissipates at most `2 decay` times the mean, and
    /// all mechanisms together no more than the temporal loss.
    fn apart(&self, decay: Upper) -> Upper {
        let share = (Upper::exact(2.0) * decay).over(3.0);
        share.min(Upper::exact(1.0)).sqrt() * self.loss
    }
}

/// Decay over the step of the mode that comes closest to it, or zero.
///
/// This is the `x` that brings `after - before + x after` closest to zero. Every bound holds for any
/// other choice as well, so it needs no outward rounding.
fn nearest_mode(before: &[f64], after: &[f64]) -> f64 {
    let largest = after.iter().fold(0.0, |m: f64, u| m.max(u.abs()));
    let (mut change, mut square) = (0.0, 0.0);
    for (old, new) in before.iter().zip(after) {
        let unit = new / largest;
        change += unit * (old / largest - unit);
        square += unit * unit;
    }
    let decay = change / square;
    if decay.is_finite() {
        decay.max(0.0)
    } else {
        0.0
    }
}

/// Bounds in J on the kinetic energies within `error` of an endpoint whose energy was rounded once
/// to `kinetic`. The upper one is infinite if it overflows.
pub(super) fn kinetic_range(kinetic: f64, error: Upper) -> [f64; 2] {
    let slowest = (kinetic.next_down().max(0.0).sqrt().next_down() - error.get()).next_down();
    let lower = if slowest > 0.0 {
        (slowest * slowest).next_down().max(0.0)
    } else {
        0.0
    };
    let fastest = Upper::rounded(kinetic).sqrt() + error;
    [lower, (fastest * fastest).get()]
}

#[cfg(test)]
mod tests;
