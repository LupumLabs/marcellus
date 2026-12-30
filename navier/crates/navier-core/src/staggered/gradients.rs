use alloc::collections::TryReserveError;
use core::array::from_fn;

use super::wide::{Wide, binade};
use super::{Boundary, Cells, Ends, ExactSum, Velocity, Wall};

/// Calls `visit(cell, p, q)` for each of the four edges around each cell of a
/// row, in the plane of axes `a` and `b`. There `p` is the difference of component
/// `b` along axis `a`, and `q` that of component `a` along axis `b`, each over the
/// spacing it spans.
///
/// Summed over all cells, an edge inside the fluid counts four times and one in
/// a wall twice: its volume lies half outside. In a wall one of the differences is
/// zero, as nothing flows through it. An edge where two walls meet is left out:
/// both faces beside it are held.
fn around<const D: usize>(
    velocity: &Velocity<D>,
    [a, b]: [usize; 2],
    row: [usize; D],
    mut visit: impl FnMut(usize, f64, f64),
) {
    let layout = velocity.layout();
    let (cells, strides, ends) = (layout.cells(), layout.strides(), layout.ends());
    let (blocks, inverse) = (velocity.faces().blocks(), layout.inverse_spacing());
    let n = cells[D - 1];
    // The cells of the row whose edge at this end of `axis` lies in a wall.
    let in_wall = |axis: usize, up: usize| {
        if ends[axis] == Ends::Periodic {
            0..0
        } else if axis == D - 1 {
            up * (n - 1)..up * (n - 1) + 1
        } else if row[axis] + up == up * cells[axis] {
            0..n
        } else {
            0..0
        }
    };
    for [up_a, up_b] in [[0, 0], [0, 1], [1, 0], [1, 1]] {
        let (one, other) = (in_wall(a, up_a), in_wall(b, up_b));
        let corner = one.start.max(other.start)..one.end.min(other.end);
        let clear = if corner.is_empty() {
            0..n
        } else if corner.start == 0 {
            corner.end..n
        } else {
            0..corner.start
        };
        let at = layout.padded(row) + up_a * strides[a] + up_b * strides[b] + clear.start;
        let line = |axis: usize, at: usize| &blocks[axis][at..][..clear.len()];
        let along_a = line(b, at).iter().zip(line(b, at - strides[a]));
        let along_b = line(a, at).iter().zip(line(a, at - strides[b]));
        for ((x, (u, before)), (v, below)) in clear.clone().zip(along_a).zip(along_b) {
            visit(x, inverse[a] * (u - before), inverse[b] * (v - below));
        }
    }
}

/// Half the sum of `V w²` over the edges and components of the vorticity `w`,
/// with `V` the cell volume. An edge in a wall counts one half, and one where two
/// walls meet not at all.
///
/// The dissipation at a viscosity `nu` is `nu (2 enstrophy + sum V d²)`, up to
/// rounding, where `d` is the divergence of each cell. So it is `2 nu enstrophy`
/// for a divergence-free velocity, whatever the ends.
pub fn enstrophy<const D: usize>(velocity: &Velocity<D>) -> f64 {
    let layout = velocity.layout();
    let mut total = Wide::ZERO;
    // The components in their order: `[1, 2]`, `[0, 2]`, `[0, 1]`.
    for pair in (0..D).flat_map(|b| (0..b).map(move |a| [a, b])).rev() {
        for row in layout.rows([0; D]) {
            // The square of a vorticity can leave the range where the result does
            // not. So each row is summed in a unit near its largest.
            let mut largest = 0.0_f64;
            around(velocity, pair, row, |_, p, q| {
                largest = largest.max((p - q).abs());
            });
            let unit = binade(largest);
            let mut squares = 0.0;
            around(velocity, pair, row, |_, p, q| {
                let w = (p - q) / unit;
                squares += w * w;
            });
            total += Wide::from(unit) * unit * squares;
        }
    }
    // Half, and a quarter for each of the four edges.
    (total * layout.cell_volume() * 0.125).to_f64()
}

/// The vorticity `dv/dx - du/dy` at each cell centre: the mean of its values on
/// the four corners of the cell. Positive if counterclockwise.
///
/// A corner in one wall takes the shear at that wall. One where two walls meet
/// counts as zero, its value between still walls; a sliding wall makes the
/// vorticity singular there.
pub fn vorticity(velocity: &Velocity<2>) -> Result<Cells<2>, TryReserveError> {
    curl(velocity, [0, 1])
}

/// The three components of the vorticity `curl u` at each cell centre, each the
/// mean of its values on the four cell edges along its axis. Edges in walls are
/// as in [`vorticity`].
pub fn vorticity3(velocity: &Velocity<3>) -> Result<[Cells<3>; 3], TryReserveError> {
    Ok([
        curl(velocity, [1, 2])?,
        curl(velocity, [2, 0])?,
        curl(velocity, [0, 1])?,
    ])
}

fn curl<const D: usize>(
    velocity: &Velocity<D>,
    pair: [usize; 2],
) -> Result<Cells<D>, TryReserveError> {
    let layout = velocity.layout();
    let mut out = Cells::zeros(layout)?;
    let rows = out.values_mut().chunks_exact_mut(layout.cells()[D - 1]);
    for (row, out) in layout.rows([0; D]).zip(rows) {
        around(velocity, pair, row, |x, p, q| {
            out[x] += 0.25 * (p - q);
        });
    }
    Ok(out)
}

/// `Q = -1/2 sum_ij A_ij A_ji` at each cell centre, with `A_ij = du_i/dx_j`.
/// Positive where rotation outweighs strain.
///
/// The diagonal terms sit at the centre. Each product `A_ij A_ji` is formed on
/// the four edges around it and averaged; in a wall it is zero. The sum of `Q`
/// over the domain is minus half that of the squared divergence, up to rounding:
/// zero for a divergence-free velocity, whatever the ends.
pub fn q_criterion(velocity: &Velocity<3>) -> Result<Cells<3>, TryReserveError> {
    let layout = velocity.layout();
    let mut out = Cells::zeros(layout)?;
    let (n, strides, inverse) = (
        layout.cells()[2],
        layout.strides(),
        layout.inverse_spacing(),
    );
    let blocks = velocity.faces().blocks();
    for (row, out) in layout
        .rows([0; 3])
        .zip(out.values_mut().chunks_exact_mut(n))
    {
        let at = layout.padded(row);
        for a in 0..3 {
            let (lower, upper) = (&blocks[a][at..][..n], &blocks[a][at + strides[a]..][..n]);
            for ((out, lower), upper) in out.iter_mut().zip(lower).zip(upper) {
                let stretch = inverse[a] * (upper - lower);
                *out -= 0.5 * (stretch * stretch);
            }
        }
        for pair in [[0, 1], [0, 2], [1, 2]] {
            around(velocity, pair, row, |x, p, q| {
                out[x] -= 0.25 * (p * q);
            });
        }
    }
    Ok(out)
}

/// The mean over one wall across `axis` of `(w - u) / (h / 2)`, with `w` the
/// velocity of a no-slip wall and `u` that of the faces half a cell away, or zero on
/// a free-slip wall. `None` if the layout has no wall there.
///
/// Times the viscosity this is the tangential force per area of the wall on the
/// fluid. The entry of `axis` itself is zero. A half cell at the intersection
/// with another wall contributes no stress because its face does not move.
///
/// With finite reflected ghosts, the stress dotted with `w` and integrated
/// over all walls gives the [wall power](super::EnergyRates::wall_power) up
/// to rounding. Shear uses the prescribed speed directly, so it can remain
/// finite even when a reflected ghost overflows.
pub fn wall_shear_rate<const D: usize>(
    velocity: &Velocity<D>,
    axis: usize,
    wall: Wall,
) -> Option<[f64; D]> {
    scaled_wall_shear_rate(velocity, axis, wall, 1.0)
}

/// Multiplies the [mean shear rate](wall_shear_rate) by `scale` before
/// rounding. Pass the kinematic viscosity for the stress per unit density.
/// The mean uses the same binary64 reciprocal spacing as the stencil.
pub fn scaled_wall_shear_rate<const D: usize>(
    velocity: &Velocity<D>,
    axis: usize,
    wall: Wall,
    scale: f64,
) -> Option<[f64; D]> {
    let layout = velocity.layout();
    let [lower, upper] = layout.ends().get(axis)?.boundaries()?;
    let cells = layout.cells();
    let (beside, boundary) = match wall {
        Wall::Lower => (0, lower),
        Wall::Upper => (cells[axis] - 1, upper),
    };
    let Boundary::NoSlip(speed) = boundary else {
        return Some([0.0; D]);
    };
    let area: usize = (0..D).filter(|&b| b != axis).map(|b| cells[b]).product();
    let count = core::num::NonZeroU64::new(area as u64).expect("nonempty wall");
    let inverse = layout.inverse_spacing()[axis];
    Some(from_fn(|a| {
        if a == axis {
            return 0.0;
        }
        let block = &velocity.faces().blocks()[a];
        let mut jumps = ExactSum::ZERO;
        for mut row in layout.rows(layout.first_moving(a)) {
            // Along the last axis a row meets the wall in a single face.
            let len = if axis == D - 1 {
                row[axis] = beside;
                1
            } else if row[axis] == beside {
                cells[D - 1] - row[D - 1]
            } else {
                continue;
            };
            let at = layout.padded(row);
            // A reflected ghost 2w - u can overflow even at finite mean stress.
            for &u in &block[at..][..len] {
                jumps.add_terms([speed[a], -u]);
            }
        }
        let mut scaled = ExactSum::ZERO;
        scaled.add_scaled_exact(2.0 * inverse, &jumps, scale);
        scaled.divided_total(&[count])
    }))
}
