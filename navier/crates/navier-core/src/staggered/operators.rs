use core::array::from_fn;

use super::fields::matched;
use super::stencil;
use super::sum::{Expansion, product, two_sum};
use super::{Cells, CellsPart, FacesPart, LayoutMismatch, Velocity};

/// Overwrites `out` with the divergence of `velocity`: over each cell, the sum
/// of `(upper - lower) / h`.
pub fn divergence<'a, const D: usize>(
    velocity: &Velocity<D>,
    out: impl Into<CellsPart<'a, D>>,
) -> Result<(), LayoutMismatch> {
    let (layout, mut out) = (velocity.layout(), out.into());
    matched(layout, out.layout())?;
    let (n, strides, inverse) = (
        layout.cells()[D - 1],
        layout.strides(),
        layout.inverse_spacing(),
    );
    let blocks = velocity.faces().blocks();
    for (row, out) in layout
        .rows_in([0; D], out.layers())
        .zip(out.values_mut().chunks_exact_mut(n))
    {
        let at = layout.padded(row);
        let lower: [_; D] = from_fn(|a| &blocks[a][at..][..n]);
        let upper: [_; D] = from_fn(|a| &blocks[a][at + strides[a]..][..n]);
        stencil::divergence_row(out, inverse, |a, x| (lower[a][x], upper[a][x]));
    }
    Ok(())
}

/// Overwrites `out` with the divergence of the sum of `parts`, accumulating face
/// differences across axes in an exact expansion before dividing by cell volume into
/// `f64`. So parts that cancel, or have no divergence, leave the remaining divergence
/// accurate to within 1 ulp of `f64`.
///
/// Differences and their quotients by the spacing stay within that accuracy when all
/// non-zero intermediate expansion components (including `two_sum` remainders scaled by
/// `1 / h`) lie between 1e-220 and 1e290; subnormal intermediate components below
/// `f64::MIN_POSITIVE` may lose precision or underflow before cancellation, and values
/// above 1e290 may not be finite.
pub fn divergence_of_sum<'a, const D: usize>(
    parts: &[Velocity<D>],
    out: impl Into<CellsPart<'a, D>>,
) -> Result<(), LayoutMismatch> {
    let mut out = out.into();
    let layout = *out.layout();
    for part in parts {
        matched(part.layout(), &layout)?;
    }
    // Quotients by the spacing would round. So this adds up what passes the faces of a cell
    // and divides once by its volume. A side counts as its digits alone, from one to two, and
    // its power of two goes with the changes along it, so no shape leaves the range.
    let powers = layout
        .spacing()
        .map(|side| f64::from_bits(side.to_bits() & f64::INFINITY.to_bits()));
    let sides: [f64; D] = from_fn(|a| layout.spacing()[a] / powers[a]);
    let areas = from_fn::<_, D, _>(|a| {
        let others = (0..D).filter(|&b| b != a).map(|b| sides[b]);
        others.fold([1.0 / powers[a], 0.0], |[area, rest], side| {
            let [area, rounded] = product(area, side);
            [area, rest * side + rounded]
        })
    });
    let [v_hi, v_lo] = sides.into_iter().fold([1.0, 0.0], |[v, rest], side| {
        let mut exp = Expansion::<8>::new();
        for term in product(v, side) {
            exp.add(term);
        }
        for term in product(rest, side) {
            exp.add(term);
        }
        exp.top_two()
    });
    let (n, strides) = (layout.cells()[D - 1], layout.strides());
    for (row, out) in layout
        .rows_in([0; D], out.layers())
        .zip(out.values_mut().chunks_exact_mut(n))
    {
        let first = layout.padded(row);
        for (at, out) in (first..).zip(out) {
            // 48 slots exceed the maximum number of non-overlapping f64 components across
            // the entire IEEE-754 exponent range (40), so compressing on full retains
            // every non-zero bit across arbitrary parts and cross-axis cancellations.
            let mut sum = Expansion::<48>::new();
            for part in parts {
                let blocks = part.faces().blocks();
                for a in 0..D {
                    let block = &blocks[a];
                    let [a0, a1] = areas[a];
                    for diff in two_sum(block[at + strides[a]], -block[at]) {
                        if diff == 0.0 {
                            continue;
                        }
                        for term in product(diff, a0) {
                            sum.add(term);
                        }
                        for term in product(diff, a1) {
                            sum.add(term);
                        }
                    }
                }
            }
            let [num_hi, num_lo] = sum.top_two();
            let q = num_hi / v_hi;
            if !q.is_finite() || q == 0.0 {
                *out = q;
            } else {
                let mut rem = Expansion::<8>::new();
                rem.add(num_hi);
                rem.add(num_lo);
                for term in product(q, v_hi) {
                    rem.add(-term);
                }
                for term in product(q, v_lo) {
                    rem.add(-term);
                }
                *out = q + rem.total() / v_hi;
            }
        }
    }
    Ok(())
}

/// Subtracts the gradient of `pressure` from `out`. Wall faces keep their value:
/// no pressure drop moves them.
///
/// This gradient is minus the adjoint of [`divergence`], so pressure does no work
/// on a divergence-free velocity.
pub fn subtract_gradient<'a, const D: usize>(
    pressure: &Cells<D>,
    out: impl Into<FacesPart<'a, D>>,
) -> Result<(), LayoutMismatch> {
    let (layout, mut out) = (*pressure.layout(), out.into());
    matched(&layout, out.layout())?;
    let (layers, start) = (out.layers(), out.start());
    let (cells, inverse, p) = (layout.cells(), layout.inverse_spacing(), pressure.values());
    for (a, block) in out.blocks_mut().enumerate() {
        for row in layout.rows_in(layout.first_moving(a), layers.clone()) {
            let at = layout.padded(row) - start;
            let out = &mut block[at..][..cells[D - 1] - row[D - 1]];
            let own = &p[layout.dense(row)..];
            let wraps = row[a] == 0;
            if a == D - 1 && wraps {
                stencil::subtract_periodic(inverse[a], own, out);
            } else {
                let mut back = row;
                back[a] = if wraps { cells[a] - 1 } else { row[a] - 1 };
                let below = &p[layout.dense(back)..];
                stencil::subtract_row(inverse[a], below, own, out);
            }
        }
    }
    Ok(())
}

/// Adds minus the divergence of the momentum flux `u_b u_a`, both factors
/// averaged to the edge or cell centre where the flux acts.
///
/// The centred form does no work on a divergence-free velocity. Wall faces of
/// `out` keep their value.
pub fn add_convection<'a, const D: usize>(
    velocity: &Velocity<D>,
    out: impl Into<FacesPart<'a, D>>,
) -> Result<(), LayoutMismatch> {
    let (layout, mut out) = (velocity.layout(), out.into());
    matched(layout, out.layout())?;
    let (layers, start) = (out.layers(), out.start());
    let (n, strides) = (layout.cells()[D - 1], layout.strides());
    // Two averages, one half each.
    let quarter = layout.inverse_spacing().map(|g| 0.25 * g);
    let blocks = velocity.faces().blocks();
    for (a, out) in out.blocks_mut().enumerate() {
        for row in layout.rows_in(layout.first_moving(a), layers.clone()) {
            let (at, m) = (layout.padded(row), n - row[D - 1]);
            let out = &mut out[at - start..][..m];
            let carried = |at: usize| &blocks[a][at..][..m];
            for b in 0..D {
                let carrier = |at: usize| &blocks[b][at..][..m];
                let (up, s) = (at + strides[b], strides[a]);
                convection_row(
                    out,
                    [carried(at - strides[b]), carried(at), carried(up)],
                    [carrier(at - s), carrier(at)],
                    [carrier(up - s), carrier(up)],
                    quarter[b],
                );
            }
        }
    }
    Ok(())
}

pub(super) fn convection_row(
    out: &mut [f64],
    carried: [&[f64]; 3],
    lower: [&[f64]; 2],
    upper: [&[f64]; 2],
    quarter: f64,
) {
    let m = out.len();
    let [down, u, up] = carried.map(|row| &row[..m]);
    let ([l0, l1], [u0, u1]) = (lower.map(|row| &row[..m]), upper.map(|row| &row[..m]));
    stencil::convection_row(out, quarter, |x| {
        ([down[x], u[x], up[x]], [l0[x], l1[x]], [u0[x], u1[x]])
    });
}

/// Adds `nu` times the Laplacian of `velocity`. Wall faces of `out` keep their
/// value.
pub fn add_viscosity<'a, const D: usize>(
    velocity: &Velocity<D>,
    nu: f64,
    out: impl Into<FacesPart<'a, D>>,
) -> Result<(), LayoutMismatch> {
    let (layout, mut out) = (velocity.layout(), out.into());
    matched(layout, out.layout())?;
    let (layers, start) = (out.layers(), out.start());
    let (n, strides) = (layout.cells()[D - 1], layout.strides());
    let rates = layout.inverse_spacing().map(|g| nu * (g * g));
    let blocks = velocity.faces().blocks();
    for (a, out) in out.blocks_mut().enumerate() {
        for row in layout.rows_in(layout.first_moving(a), layers.clone()) {
            let (at, m) = (layout.padded(row), n - row[D - 1]);
            let line = |at: usize| &blocks[a][at..][..m];
            viscosity_row(
                &mut out[at - start..][..m],
                line(at),
                from_fn(|b| line(at - strides[b])),
                from_fn(|b| line(at + strides[b])),
                rates,
            );
        }
    }
    Ok(())
}

pub(super) fn viscosity_row<const D: usize>(
    out: &mut [f64],
    u: &[f64],
    down: [&[f64]; D],
    up: [&[f64]; D],
    rates: [f64; D],
) {
    let m = out.len();
    let (u, down, up) = (&u[..m], down.map(|row| &row[..m]), up.map(|row| &row[..m]));
    stencil::viscosity_row(out, u, rates, |b, x| (down[b][x], up[b][x]));
}
