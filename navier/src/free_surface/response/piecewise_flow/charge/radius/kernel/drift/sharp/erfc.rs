//! Checks that each basis moment interval contains the corresponding interval
//! in Lean's `ErfcShape.momentWords` table,
//!
//! ```text
//! lower[k][m] <= n_lo / 2^e_lo  and  n_hi / 2^e_hi <= upper[k][m]
//!                                                        k <= 80, m < 3
//! ```
//!
//! on exact words, `(n_lo, e_lo, n_hi, e_hi)` the Lean literal `momentWords`
//! at index `3 k + m` (`erfc/table.rs`, generated from it). The row implies
//! the hypothesis `moments : MomentTableRows b.lower b.upper` of
//! `sharp_checked_height_bound_slab`; with it `erfcProfile_of_rows` gives
//! `ErfcProfile` of the step shape on the basis words, which discharges the
//! shape and moment premises of the sharp rows. It does NOT grant the step
//! words (`StepAt`), the layer premise of an allowance, the pi words, or
//! anything for a shape other than `erfc(x / 2)`.
use super::super::definite::{IntervalWordsV1, signed_at_least};
use super::shape::Moments;
use super::{NODES, Sharp, SharpRefusal};
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Context, Small, decoded, visit,
};

mod table;

/// The table, word for word the Lean literal `ErfcShape.momentWords`.
pub const ERFC_MOMENT_WORDS: [(u64, u32, u64, u32); 3 * NODES] = table::MOMENT_WORDS;

/// `numerator / 2^exponent` at `2^-fractional`, `exponent <= fractional`.
fn tabled(ctx: &mut Context, numerator: u64, exponent: u32, fractional: u32) -> Sharp<Small> {
    let natural = ctx.natural::<16>(numerator)?;
    let magnitude = ctx.shift(&natural, (fractional - exponent) as usize)?;
    Ok(Small::signed(magnitude, false))
}

/// The containment of one premise interval, at the finest scale its words
/// and table words need.
fn entry(ctx: &mut Context, interval: &IntervalWordsV1, node: usize, moment: usize) -> Sharp<()> {
    let (low, low_exponent, high, high_exponent) = ERFC_MOMENT_WORDS[3 * node + moment];
    let form = SharpRefusal::Moment { node, moment };
    let mut fractional = low_exponent.max(high_exponent);
    let mut integer = 0;
    visit(interval.lower, &mut fractional, &mut integer).map_err(|_| form)?;
    visit(interval.upper, &mut fractional, &mut integer).map_err(|_| form)?;
    let lower = decoded(ctx, interval.lower, fractional)?;
    let upper = decoded(ctx, interval.upper, fractional)?;
    let floor = tabled(ctx, low, low_exponent, fractional)?;
    let ceiling = tabled(ctx, high, high_exponent, fractional)?;
    if !(signed_at_least(&floor, &lower) && signed_at_least(&upper, &ceiling)) {
        return Err(SharpRefusal::MomentTable { node, moment });
    }
    Ok(())
}

fn table_node(ctx: &mut Context, moments: &Moments, node: usize) -> Sharp<()> {
    let mut moment = 0;
    while moment < 3 {
        entry(ctx, &moments[node][moment], node, moment)?;
        moment += 1;
    }
    Ok(())
}

/// The table row on every node and moment, in order. A nonfinite word is
/// refused as `Moment`, a containment failure as `MomentTable`.
pub(super) fn moment_table(ctx: &mut Context, moments: &Moments) -> Sharp<()> {
    let mut node = 0;
    while node < NODES {
        table_node(ctx, moments, node)?;
        node += 1;
    }
    Ok(())
}
