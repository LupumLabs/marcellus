//! Enclosure row: the box handed to the definiteness certificate holds the
//! pencil `Q = lambda M + (d / t1) K + i a1 B` of the 81 hat functions on
//! `x_k = k / 5` for every moment value in the premise intervals.
//!
//! The kernel checks a proposed box instead of building one: building needs
//! outward rounding to binary64, checking needs only exact comparisons, and
//! the comparisons are literally the enclosure the Lean side consumes.
//!
//! Exact entries, `dx = 1/5`, `i = 0..=80`, `ends = {0, 80}`:
//!
//! ```text
//! 30 M_ii = 2 (ends) or 4,     30 M_{i,i-1} = 1,       M = 0 elsewhere
//! 30 K_ii = 150 (ends) or 300, 30 K_{i,i-1} = -150,    K = 0 elsewhere
//! ```
//!
//! and `[L_ij, U_ij]` the interval of the moment form of `20 B_ij`
//! (shape.rs) over the premises. These are Lean `massEntry`, `stiffnessEntry`
//! and `shearEntry` (`DriftGalerkin`, `Delta = 1/5`, row `i`, column `j`), so
//! the box holds `lam M - (a1 G - b K)`, `G = -i (H - H^T) / 2`: the `hbox` of
//! `scalar_relaxation_of_certificate` at `a = a1`, `b = d / t1`. Checks, for
//! `j < i`:
//!
//! ```text
//! floor    30 t1 floor_i <= t1 lambda 30 M_ii + d 30 K_ii
//! real     30 t1 lo <= t1 lambda 30 M_ij + d 30 K_ij <= 30 t1 hi
//! imag     20 lo <= a1 L_ij,  a1 U_ij <= 20 hi,  [L, U] the interval of 20 B_ij
//! ```
//!
//! All at one scale: words at `2^-F`, products at `2^-2F`, with `F <= 256`
//! fractional and 64 integer bits. A decoded word is below `2^320`, a form
//! below `2^338`, every product and side below `2^700`.
use super::super::definite::{HermitianBoxV1, IntervalWordsV1, signed_at_least};
use super::shape::{Bounds, Moments, evaluate, far, near};
use super::{NODES, Sharp, SharpRefusal, SharpWord, setting::named};
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Context, Small, decoded, visit,
};
use crate::free_surface::response::piecewise_flow::charge::radius::RadiusStatistics;
use crate::free_surface::response::piecewise_flow::charge::{
    CHARGE_INPUT_FRACTIONAL_BITS, CHARGE_INPUT_INTEGER_BITS, ChargeStage,
};

/// The words the enclosure reads besides the box.
pub(super) struct EnclosureWords<'a> {
    pub(super) moments: &'a Moments,
    pub(super) lambda: u64,
    pub(super) scale: u64,
    pub(super) budget: u64,
    pub(super) end: u64,
    pub(super) cell: usize,
}

const ELEMENTS: usize = NODES - 1;
const ZERO: Small = Small::ZERO;

/// Scaled words of one cell.
struct Fixed {
    fractional: u32,
    /// `t1 lambda` at `2^-2F`.
    weighted: Small,
    /// `d` at `2^-2F`.
    budget: Small,
    /// `t1` at `2^-F`.
    end: Small,
    /// `a1` at `2^-F`.
    scale: Small,
}

fn scan(word: u64, fractional: &mut u32, integer: &mut u32, refusal: SharpRefusal) -> Sharp<()> {
    visit(word, fractional, integer).map_err(|_| refusal)
}

fn scan_moments(
    moments: &Moments,
    node: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Sharp<()> {
    let mut moment = 0;
    while moment < 3 {
        let interval = &moments[node][moment];
        let refusal = SharpRefusal::Moment { node, moment };
        scan(interval.lower, fractional, integer, refusal)?;
        scan(interval.upper, fractional, integer, refusal)?;
        moment += 1;
    }
    Ok(())
}

fn scan_entries(
    matrix: &HermitianBoxV1<NODES>,
    cell: usize,
    row: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Sharp<()> {
    let mut column = 0;
    while column < row {
        let entry = &matrix.lower[row][column];
        let real = SharpRefusal::Real { cell, row, column };
        scan(entry.real.lower, fractional, integer, real)?;
        scan(entry.real.upper, fractional, integer, real)?;
        let imaginary = SharpRefusal::Imaginary { cell, row, column };
        scan(entry.imaginary.lower, fractional, integer, imaginary)?;
        scan(entry.imaginary.upper, fractional, integer, imaginary)?;
        column += 1;
    }
    Ok(())
}

fn scan_all(
    words: &EnclosureWords,
    matrix: &HermitianBoxV1<NODES>,
    fractional: &mut u32,
    integer: &mut u32,
) -> Sharp<()> {
    let mut node = 0;
    while node < NODES {
        scan_moments(words.moments, node, fractional, integer)?;
        let floor = SharpRefusal::Floor {
            cell: words.cell,
            row: node,
        };
        scan(matrix.floor[node], fractional, integer, floor)?;
        scan_entries(matrix, words.cell, node, fractional, integer)?;
        node += 1;
    }
    Ok(())
}

/// Finite words within the admitted bits; returns `F`.
fn admission(words: &EnclosureWords, matrix: &HermitianBoxV1<NODES>) -> Sharp<u32> {
    let mut fractional = 0;
    let mut integer = 0;
    let cell = words.cell;
    scan(
        words.lambda,
        &mut fractional,
        &mut integer,
        named(cell, SharpWord::Lambda),
    )?;
    scan(
        words.scale,
        &mut fractional,
        &mut integer,
        named(cell, SharpWord::Scale),
    )?;
    scan(
        words.budget,
        &mut fractional,
        &mut integer,
        SharpRefusal::Design,
    )?;
    scan(
        words.end,
        &mut fractional,
        &mut integer,
        named(cell, SharpWord::End),
    )?;
    scan_all(words, matrix, &mut fractional, &mut integer)?;
    if fractional > CHARGE_INPUT_FRACTIONAL_BITS || integer > CHARGE_INPUT_INTEGER_BITS {
        return Err(SharpRefusal::Capacity { cell });
    }
    Ok(fractional)
}

fn ordered_node(ctx: &mut Context, moments: &Moments, node: usize, fractional: u32) -> Sharp<()> {
    let mut moment = 0;
    while moment < 3 {
        let interval = &moments[node][moment];
        let lower = decoded(ctx, interval.lower, fractional)?;
        let upper = decoded(ctx, interval.upper, fractional)?;
        if !signed_at_least(&upper, &lower) {
            return Err(SharpRefusal::Moment { node, moment });
        }
        moment += 1;
    }
    Ok(())
}

/// `lo <= hi` on every moment interval.
fn ordering(ctx: &mut Context, moments: &Moments, fractional: u32) -> Sharp<()> {
    let mut node = 0;
    while node < NODES {
        ordered_node(ctx, moments, node, fractional)?;
        node += 1;
    }
    Ok(())
}

/// `a1 [L, U]` at `2^-2F`, times `w`.
fn stretched(ctx: &mut Context, fixed: &Fixed, bounds: &Bounds, w: u64) -> Sharp<Bounds> {
    let lower: Small = ctx.mul(&fixed.scale, &bounds.lower)?;
    let upper: Small = ctx.mul(&fixed.scale, &bounds.upper)?;
    Ok(Bounds {
        lower: ctx.scale(&lower, w)?,
        upper: ctx.scale(&upper, w)?,
    })
}

/// `t1 lambda 30 M + d 30 K` at `2^-2F`.
fn pencil(ctx: &mut Context, fixed: &Fixed, mass: i64, stiffness: i64) -> Sharp<Small> {
    let first = ctx.signed_scale(&fixed.weighted, mass)?;
    let second = ctx.signed_scale(&fixed.budget, stiffness)?;
    let out = ctx.add(&first, &second)?;
    Ok(out)
}

/// `30 t1 w` at `2^-2F` for a box word `w`.
fn boxed(ctx: &mut Context, fixed: &Fixed, word: u64) -> Sharp<Small> {
    let value = decoded(ctx, word, fixed.fractional)?;
    let product: Small = ctx.mul(&fixed.end, &value)?;
    let out = ctx.scale(&product, 30)?;
    Ok(out)
}

fn real(
    ctx: &mut Context,
    fixed: &Fixed,
    interval: &IntervalWordsV1,
    value: &Small,
    refusal: SharpRefusal,
) -> Sharp<()> {
    let lower = boxed(ctx, fixed, interval.lower)?;
    let upper = boxed(ctx, fixed, interval.upper)?;
    let inside = signed_at_least(value, &lower) && signed_at_least(&upper, value);
    if !inside {
        return Err(refusal);
    }
    Ok(())
}

/// `lo <= 0 <= hi`, for an entry outside the band of `M` and `K`.
fn real_zero(
    ctx: &mut Context,
    fixed: &Fixed,
    interval: &IntervalWordsV1,
    refusal: SharpRefusal,
) -> Sharp<()> {
    let lower = decoded(ctx, interval.lower, fixed.fractional)?;
    let upper = decoded(ctx, interval.upper, fixed.fractional)?;
    let inside = signed_at_least(&ZERO, &lower) && signed_at_least(&upper, &ZERO);
    if !inside {
        return Err(refusal);
    }
    Ok(())
}

/// `20 lo <= lower` and `upper <= 20 hi`, both at `2^-2F`.
fn imaginary(
    ctx: &mut Context,
    fixed: &Fixed,
    interval: &IntervalWordsV1,
    scaled: &Bounds,
    refusal: SharpRefusal,
) -> Sharp<()> {
    let fine = 2 * fixed.fractional;
    let lower = decoded(ctx, interval.lower, fine)?;
    let lower = ctx.scale(&lower, 20)?;
    let upper = decoded(ctx, interval.upper, fine)?;
    let upper = ctx.scale(&upper, 20)?;
    let inside = signed_at_least(&scaled.lower, &lower) && signed_at_least(&upper, &scaled.upper);
    if !inside {
        return Err(refusal);
    }
    Ok(())
}

/// Entries `(i, j)`, `j <= i - 2`: zero real part, `a1 w_j G_i` imaginary.
fn far_entries(
    ctx: &mut Context,
    fixed: &Fixed,
    matrix: &HermitianBoxV1<NODES>,
    row: usize,
    weights: &[Bounds; 2],
    cell: usize,
) -> Sharp<()> {
    let mut column = 0;
    while column + 2 <= row {
        let entry = &matrix.lower[row][column];
        let real = SharpRefusal::Real { cell, row, column };
        real_zero(ctx, fixed, &entry.real, real)?;
        let scaled = if column == 0 {
            &weights[0]
        } else {
            &weights[1]
        };
        let imaginary_refusal = SharpRefusal::Imaginary { cell, row, column };
        imaginary(ctx, fixed, &entry.imaginary, scaled, imaginary_refusal)?;
        column += 1;
    }
    Ok(())
}

/// Floor of row `i`, then its entries left of the diagonal.
fn row(
    ctx: &mut Context,
    fixed: &Fixed,
    words: &EnclosureWords,
    matrix: &HermitianBoxV1<NODES>,
    i: usize,
) -> Sharp<()> {
    let cell = words.cell;
    let ends = i == 0 || i == ELEMENTS;
    let (mass, stiffness) = if ends { (2, 150) } else { (4, 300) };
    let diagonal = pencil(ctx, fixed, mass, stiffness)?;
    let floor = boxed(ctx, fixed, matrix.floor[i])?;
    if !signed_at_least(&diagonal, &floor) {
        return Err(SharpRefusal::Floor { cell, row: i });
    }
    if i == 0 {
        return Ok(());
    }
    let entry = &matrix.lower[i][i - 1];
    let band = pencil(ctx, fixed, 1, -150)?;
    let refusal = SharpRefusal::Real {
        cell,
        row: i,
        column: i - 1,
    };
    real(ctx, fixed, &entry.real, &band, refusal)?;
    let bounds = evaluate(ctx, &near(i), words.moments, fixed.fractional)?;
    let scaled = stretched(ctx, fixed, &bounds, 1)?;
    let refusal = SharpRefusal::Imaginary {
        cell,
        row: i,
        column: i - 1,
    };
    imaginary(ctx, fixed, &entry.imaginary, &scaled, refusal)?;
    if i < 2 {
        return Ok(());
    }
    let shape = evaluate(ctx, &far(i), words.moments, fixed.fractional)?;
    let single = stretched(ctx, fixed, &shape, 1)?;
    let double = stretched(ctx, fixed, &shape, 2)?;
    far_entries(ctx, fixed, matrix, i, &[single, double], cell)
}

fn rows(
    ctx: &mut Context,
    fixed: &Fixed,
    words: &EnclosureWords,
    matrix: &HermitianBoxV1<NODES>,
) -> Sharp<()> {
    let mut i = 0;
    while i < NODES {
        row(ctx, fixed, words, matrix, i)?;
        i += 1;
    }
    Ok(())
}

/// Checks the enclosure on actual words. Refusal order: admission (scalar
/// words, then per node its moments and its box row), capacity, moment
/// order, then row by row the floor, the band entry and the far entries.
///
/// Success is conditional on the moment premises and grants only that every
/// pencil the premises admit lies in the box; it grants nothing about the
/// box's definiteness or the continuum.
pub(super) fn enclosure(
    words: &EnclosureWords,
    matrix: &HermitianBoxV1<NODES>,
) -> Sharp<RadiusStatistics> {
    let fractional = admission(words, matrix)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    ordering(&mut ctx, words.moments, fractional)?;
    let end = decoded(&mut ctx, words.end, fractional)?;
    let lambda = decoded(&mut ctx, words.lambda, fractional)?;
    let weighted: Small = ctx.mul(&end, &lambda)?;
    let fixed = Fixed {
        fractional,
        weighted,
        budget: decoded(&mut ctx, words.budget, 2 * fractional)?,
        end,
        scale: decoded(&mut ctx, words.scale, fractional)?,
    };
    rows(&mut ctx, &fixed, words, matrix)?;
    Ok(RadiusStatistics {
        maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
        arithmetic_operations: ctx.stats.arithmetic_operations,
        limb_work: ctx.stats.limb_work,
    })
}
