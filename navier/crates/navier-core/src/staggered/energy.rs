use core::array::from_fn;
use core::num::NonZeroU32;
use core::ops::AddAssign;

use super::fields::matched;
use super::layout::one;
use super::sum::jumps;
use super::wide::Wide;
use super::{Boundary, Ends, Faces, FacesPart, LayoutMismatch, Velocity, velocity_squares_in};

/// What viscosity and the walls do to the energy, per unit time.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct EnergyRates {
    /// Energy lost to viscosity. Never negative for `nu >= 0`.
    pub dissipation: f64,
    /// Work the moving walls do on the fluid; negative if they brake it.
    pub wall_power: f64,
}

/// [`EnergyRates`] of some layers, to be added up with a wider exponent than that of
/// `f64`.
#[derive(Debug, Clone, Copy)]
pub struct EnergyRatesSum {
    dissipation: Wide,
    wall_power: Wide,
}

impl EnergyRatesSum {
    pub const ZERO: Self = Self {
        dissipation: Wide::ZERO,
        wall_power: Wide::ZERO,
    };

    /// For finite inputs, rounds `(sum_i weights[i] * stages[i]) * scale / divisor`
    /// once to the nearest `f64`, breaking ties to even. The stored stage rates
    /// include rounding from the earlier layer reductions.
    pub fn weighted_total(
        stages: [Self; 3],
        weights: [u32; 3],
        scale: f64,
        divisor: NonZeroU32,
    ) -> EnergyRates {
        EnergyRates {
            dissipation: Wide::weighted_total_3(
                stages.map(|s| s.dissipation),
                weights,
                scale,
                divisor,
            ),
            wall_power: Wide::weighted_total_3(
                stages.map(|s| s.wall_power),
                weights,
                scale,
                divisor,
            ),
        }
    }

    pub fn total(self) -> EnergyRates {
        EnergyRates {
            dissipation: self.dissipation.to_f64(),
            wall_power: self.wall_power.to_f64(),
        }
    }
}

impl AddAssign for EnergyRatesSum {
    fn add_assign(&mut self, other: Self) {
        self.dissipation += other.dissipation;
        self.wall_power += other.wall_power;
    }
}

/// Half the sum of `V u^2` over the faces, with `V` the cell volume.
/// For finite velocities the exact sum times the stored volume and
/// one half rounds once to nearest, breaking ties to even.
pub fn kinetic_energy<const D: usize>(velocity: &Velocity<D>) -> f64 {
    let layout = velocity.layout();
    velocity_squares_in(velocity, 0..layout.cells()[0]).scaled_total(0.5, layout.cell_volume())
}

/// One first-axis layer's kinetic energy, rounded independently.
/// Summing rounded layers may differ from [`kinetic_energy`]. Merge
/// [`velocity_squares_in`] results to reproduce the whole-domain value.
pub fn kinetic_energy_in<const D: usize>(velocity: &Velocity<D>, layer: usize) -> f64 {
    velocity_squares_in(velocity, one(layer)).scaled_total(0.5, velocity.layout().cell_volume())
}

/// The sum of `V f u` over the faces, with `V` the cell volume, times `span`: the work of
/// a force `f` in that time.
pub fn work<const D: usize>(
    force: &Faces<D>,
    velocity: &Velocity<D>,
    span: f64,
) -> Result<f64, LayoutMismatch> {
    matched(force.layout(), velocity.layout())?;
    let rows = force.rows().zip(velocity.faces().rows());
    // The span enters first: a power can underflow where the work does not.
    let sum: f64 = rows
        .map(|((_, f), (_, u))| f.iter().zip(u).map(|(f, u)| span * f * u).sum::<f64>())
        .sum();
    Ok(velocity.layout().cell_volume() * sum)
}

/// What each row in some layers of `force` adds to [`work`], with its layer across the
/// first axis: component by component, rows in order. The cell volume is left out, as in
/// [`drag_work_rows`](super::drag_work_rows).
pub fn work_rows<const D: usize>(
    force: &FacesPart<'_, D>,
    velocity: &Velocity<D>,
    span: f64,
) -> Result<impl Iterator<Item = (usize, f64)>, LayoutMismatch> {
    matched(force.layout(), velocity.layout())?;
    let (layout, layers) = (velocity.layout(), force.layers());
    let in_layer: usize = layout.cells()[1..D - 1].iter().product();
    let rows = force.rows().zip(velocity.faces().rows_in(layers.clone()));
    Ok(rows.enumerate().map(move |(row, ((_, f), (_, u)))| {
        let layer = layers.start + row / in_layer % layers.len();
        (layer, f.iter().zip(u).map(|(f, u)| span * f * u).sum())
    }))
}

/// The two terms of the discrete identity
/// `work(viscosity, u, 1) = wall_power - dissipation`.
///
/// Neighbours a distance `h` apart dissipate `nu V (du/h)^2`, with `V` the cell
/// volume. A wall lies half a cell from the faces that slide along it: the jump
/// to the ghost is twice the jump to the wall, over half the volume, so that link
/// counts one half. Faces that lie in a wall never move, and own no link.
///
/// For finite face and ghost values, moving-wall jumps are summed exactly
/// per row before rounding once with an extended exponent. Squared jumps use
/// ordered binary64 arithmetic for ordinary rows. A row that overflows or
/// approaches underflow is recomputed from the exact differences. The
/// subsequent rate products and row additions still round.
pub fn energy_rates<const D: usize>(velocity: &Velocity<D>, nu: f64) -> EnergyRates {
    let mut sum = EnergyRatesSum::ZERO;
    for layer in 0..velocity.layout().cells()[0] {
        sum += energy_rates_in(velocity, nu, layer);
    }
    sum.total()
}

/// What one layer across the first axis adds to [`energy_rates`].
pub fn energy_rates_in<const D: usize>(
    velocity: &Velocity<D>,
    nu: f64,
    layer: usize,
) -> EnergyRatesSum {
    let layout = velocity.layout();
    let (cells, strides, ends) = (layout.cells(), layout.strides(), layout.ends());
    // Each weighted row can exceed the binary64 range before the
    // final multiplication by the cell volume.
    let rates = layout.inverse_spacing().map(|g| Wide::from(g) * g * nu);
    let mut total = [Wide::ZERO; 2];
    for (a, block) in velocity.faces().blocks().iter().enumerate() {
        // For the links to the ghosts of each axis with walls, and for the jumps to
        // them times the velocity of each wall.
        let at_walls: [_; D] = from_fn(|b| {
            let bounds = ends[b].boundaries()?;
            let share = if a == b { 1.0 } else { 0.5 };
            let push = bounds.map(|bound| match bound {
                Boundary::NoSlip(wall) if wall[a] != 0.0 => Some(rates[b] * wall[a]),
                _ => None,
            });
            Some((rates[b] * share, push))
        });
        for row in layout.rows_in(layout.first_moving(a), one(layer)) {
            let (at, m) = (layout.padded(row), cells[D - 1] - row[D - 1]);
            let line = |at: usize, len: usize| &block[at..][..len];
            let [mut dissipation, mut wall_power] = [Wide::ZERO; 2];
            for b in 0..D {
                let s = strides[b];
                // The first `low` faces of the row border a ghost behind the lower
                // wall of this axis, the last `high` one behind the upper wall.
                // Along its own axis a component borders the stored face in the
                // lower wall instead: an ordinary link.
                let all_if = |beside: bool| if beside { m } else { 0 };
                let (low, high) = if ends[b] == Ends::Periodic {
                    (0, 0)
                } else if b == D - 1 {
                    (usize::from(a != b), 1)
                } else {
                    (all_if(row[b] == 0), all_if(row[b] + 1 == cells[b]))
                };
                // Every other face owns the link to the one below.
                let (own, below) = (line(at + low, m - low), line(at + low - s, m - low));
                dissipation += rates[b] * jumps::squares(own, below);
                if let Some((drag, [lower, upper])) = at_walls[b] {
                    let end = at + m - high;
                    let first = (line(at, low), line(at - s, low), lower);
                    let last = (line(end, high), line(end + s, high), upper);
                    for (faces, ghosts, push) in [first, last] {
                        // Most rows are clear of the walls.
                        if faces.is_empty() {
                            continue;
                        }
                        dissipation += drag * jumps::squares(faces, ghosts);
                        if let Some(push) = push {
                            wall_power += push * jumps::total(faces, ghosts);
                        }
                    }
                }
            }
            total[0] += dissipation;
            total[1] += wall_power;
        }
    }
    let [dissipation, wall_power] = total.map(|sum| sum * layout.cell_volume());
    EnergyRatesSum {
        dissipation,
        wall_power,
    }
}

/// The sum over the axes of `max |u_a| / h_a`.
///
/// Centred convection by a frozen divergence-free velocity is antisymmetric, and
/// no eigenvalue exceeds this rate in size. The walls count too, though nothing
/// crosses them, so that a lid over fluid at rest already sets a rate. NaN does
/// not show here; [`kinetic_energy`] keeps it.
pub fn advective_rate<const D: usize>(velocity: &Velocity<D>) -> f64 {
    let layout = velocity.layout();
    let mut largest = [0.0_f64; D];
    for ends in layout.ends() {
        if let Some(bounds) = ends.boundaries() {
            for bound in bounds {
                if let Boundary::NoSlip(wall) = bound {
                    largest = from_fn(|a| largest[a].max(wall[a].abs()));
                }
            }
        }
    }
    for (a, row) in velocity.faces().rows() {
        largest[a] = row.iter().fold(largest[a], |most, u| most.max(u.abs()));
    }
    largest
        .iter()
        .zip(layout.inverse_spacing())
        .map(|(u, g)| u * g)
        .sum()
}
