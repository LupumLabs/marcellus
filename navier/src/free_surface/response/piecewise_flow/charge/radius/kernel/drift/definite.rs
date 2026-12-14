//! Outward checker for a definiteness certificate of an interval Hermitian
//! matrix, the finite core of the sharp drift certificate.
//!
//! The caller encloses a Hermitian `A` of dimension `N` by a floor of each
//! diagonal entry and real and imaginary intervals of each strictly lower
//! entry, and proposes `P = L D L*` with `L` unit lower triangular and `D`
//! diagonal. Per row `i`, with `u_ij` the bound of `|R_ij|` for `R = A - P`:
//!
//! ```text
//! pivot     D_i >= 0
//! bound     u_ij = max(re_hi - re P_ij, re P_ij - re_lo)
//!                + max(im_hi - im P_ij, im P_ij - im_lo)          (j < i)
//! dominant  sum_{j < i} u_ij + sum_{j > i} u_ji <= floor_i - P_ii
//! ```
//!
//! Then every Hermitian `A` in the box has a diagonally dominant residual
//! and `x* A x >= x* P x >= 0`: Lean
//! `DefiniteCertificate.Certificate.certificate_nonneg`, and with
//! `A = lambda M - B` the pencil bound `pencil_le_of_certificate`. No
//! factorisation, root or division runs here.
//!
//! Words are IEEE binary64 bit patterns, decoded exactly at the finest scale
//! `2^-F` the input needs; `A` and `D_i` enter at `2^-3F`, `D_k L_ik` at
//! `2^-2F`, every product `D_k L_ik conj(L_jk)` at `2^-3F`, so every sum and
//! comparison is exact. With `F <= 256` fractional and 64 integer bits a
//! decoded word is below `2^320`, a product below `2^960`, a part of `P_ij`
//! below `2^968` and a row demand at `N = 81` below `2^977`, inside the
//! 1024-bit register. A capacity overflow at any size is a refusal, never a
//! truncation.
use crate::free_surface::response::piecewise_flow::charge::arithmetic::{
    Context, Small, decoded, parts, visit,
};
use crate::free_surface::response::piecewise_flow::charge::radius::RadiusStatistics;
use crate::free_surface::response::piecewise_flow::charge::{
    CHARGE_INPUT_FRACTIONAL_BITS, CHARGE_INPUT_INTEGER_BITS, ChargeRefusal, ChargeStage,
};
use crate::free_surface::response::residual::arithmetic::{Integer, compare};
use std::cmp::Ordering;

/// Closed interval `[lower, upper]` of binary64 bit patterns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntervalWordsV1 {
    pub lower: u64,
    pub upper: u64,
}

impl IntervalWordsV1 {
    pub const ZERO: Self = Self { lower: 0, upper: 0 };
}

/// Real and imaginary intervals of one complex entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ComplexIntervalV1 {
    pub real: IntervalWordsV1,
    pub imaginary: IntervalWordsV1,
}

impl ComplexIntervalV1 {
    pub const ZERO: Self = Self {
        real: IntervalWordsV1::ZERO,
        imaginary: IntervalWordsV1::ZERO,
    };
}

/// One complex value as two binary64 bit patterns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ComplexWordsV1 {
    pub real: u64,
    pub imaginary: u64,
}

impl ComplexWordsV1 {
    pub const ZERO: Self = Self {
        real: 0,
        imaginary: 0,
    };
}

/// Box of a Hermitian matrix of dimension `N`, by its lower triangle. The
/// words are premises of the caller.
#[derive(Clone, Copy, Debug)]
pub struct HermitianBoxV1<const N: usize> {
    /// Lower bound of each diagonal entry, which is real.
    pub floor: [u64; N],
    /// `lower[i][j]` encloses entry `(i, j)` for `j < i`; entry `(j, i)` is
    /// its conjugate. Cells with `j >= i` hold the word 0.
    pub lower: [[ComplexIntervalV1; N]; N],
}

/// Untrusted proposal `L D L*`.
#[derive(Clone, Copy, Debug)]
pub struct DefiniteCandidatesV1<const N: usize> {
    /// `multipliers[i][j]` is `L_ij` for `j < i`; `L_ii = 1` is implied.
    /// Cells with `j >= i` hold the word 0.
    pub multipliers: [[ComplexWordsV1; N]; N],
    /// `D_i`.
    pub pivots: [u64; N],
}

/// One refusal per failing check, with the row where it failed.
#[derive(Clone, Copy, Debug)]
pub enum DefiniteRefusal {
    /// A NaN or infinite word in this row of the box or the proposal.
    Nonfinite(usize),
    /// A nonzero word on or above the diagonal of `lower` or `multipliers`.
    Unused(usize),
    /// The words need more than the admitted fractional or integer bits.
    InputCapacity,
    /// `D_i < 0`.
    NegativePivot(usize),
    /// An interval of this row with `lower > upper`.
    Inverted(usize),
    /// Row `i` of the residual is not dominant on the checked bounds.
    Undominated(usize),
    Arithmetic(ChargeRefusal),
}

impl From<ChargeRefusal> for DefiniteRefusal {
    fn from(value: ChargeRefusal) -> Self {
        Self::Arithmetic(value)
    }
}

impl std::fmt::Display for DefiniteRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "definite certificate refusal: {self:?}")
    }
}

impl std::error::Error for DefiniteRefusal {}

/// Only successful exact checking constructs this result. It grants that
/// every Hermitian matrix in the borrowed box is positive semidefinite. It
/// grants nothing about how the box encloses a continuum form, no
/// eigenvalue, and no bound on the factor's conditioning.
#[derive(Clone, Copy, Debug)]
pub struct DefiniteAssessment<'m, const N: usize> {
    matrix: &'m HermitianBoxV1<N>,
    fractional_bits: u32,
    statistics: RadiusStatistics,
}

impl<'m, const N: usize> DefiniteAssessment<'m, N> {
    /// The box whose Hermitian matrices are certified.
    pub const fn matrix(&self) -> &'m HermitianBoxV1<N> {
        self.matrix
    }

    /// The common scale `F` of the decoded words.
    pub const fn fractional_bits(&self) -> u32 {
        self.fractional_bits
    }

    pub const fn statistics(&self) -> RadiusStatistics {
        self.statistics
    }
}

type Definite<T> = Result<T, DefiniteRefusal>;

const ZERO: Small = Small::ZERO;

/// `D_k L_ik` of one row, at scale `2^-2F`.
struct Weights<const N: usize> {
    real: [Small; N],
    imaginary: [Small; N],
}

/// Real and imaginary parts at scale `2^-3F`.
struct Pair {
    real: Small,
    imaginary: Small,
}

/// `left >= right` on signed values.
pub(in crate::free_surface::response::piecewise_flow::charge::radius::kernel) fn signed_at_least<
    const N: usize,
>(
    left: &Integer<N>,
    right: &Integer<N>,
) -> bool {
    let order = compare(&left.magnitude, &right.magnitude);
    match (left.negative, right.negative) {
        (false, true) => true,
        (true, false) => false,
        (false, false) => !matches!(order, Ordering::Less),
        (true, true) => !matches!(order, Ordering::Greater),
    }
}

fn scanned(word: u64, row: usize, fractional: &mut u32, integer: &mut u32) -> Definite<()> {
    visit(word, fractional, integer).map_err(|_| DefiniteRefusal::Nonfinite(row))
}

fn scanned_pivot(word: u64, row: usize, fractional: &mut u32, integer: &mut u32) -> Definite<()> {
    scanned(word, row, fractional, integer)?;
    let (mantissa, _, negative) = parts(word).map_err(|_| DefiniteRefusal::Nonfinite(row))?;
    if negative && mantissa != 0 {
        return Err(DefiniteRefusal::NegativePivot(row));
    }
    Ok(())
}

/// Cell `(i, j)`: the six words of a strictly lower cell, or zero words.
fn admission_cell<const N: usize>(
    matrix: &HermitianBoxV1<N>,
    candidates: &DefiniteCandidatesV1<N>,
    i: usize,
    j: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Definite<()> {
    let entry = &matrix.lower[i][j];
    let multiplier = &candidates.multipliers[i][j];
    if j < i {
        scanned(entry.real.lower, i, fractional, integer)?;
        scanned(entry.real.upper, i, fractional, integer)?;
        scanned(entry.imaginary.lower, i, fractional, integer)?;
        scanned(entry.imaginary.upper, i, fractional, integer)?;
        scanned(multiplier.real, i, fractional, integer)?;
        scanned(multiplier.imaginary, i, fractional, integer)?;
        return Ok(());
    }
    let unused = entry.real.lower != 0
        || entry.real.upper != 0
        || entry.imaginary.lower != 0
        || entry.imaginary.upper != 0
        || multiplier.real != 0
        || multiplier.imaginary != 0;
    if unused {
        return Err(DefiniteRefusal::Unused(i));
    }
    Ok(())
}

fn admission_cells<const N: usize>(
    matrix: &HermitianBoxV1<N>,
    candidates: &DefiniteCandidatesV1<N>,
    i: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Definite<()> {
    let mut j = 0;
    while j < N {
        admission_cell(matrix, candidates, i, j, fractional, integer)?;
        j += 1;
    }
    Ok(())
}

fn admission_row<const N: usize>(
    matrix: &HermitianBoxV1<N>,
    candidates: &DefiniteCandidatesV1<N>,
    i: usize,
    fractional: &mut u32,
    integer: &mut u32,
) -> Definite<()> {
    scanned(matrix.floor[i], i, fractional, integer)?;
    scanned_pivot(candidates.pivots[i], i, fractional, integer)?;
    admission_cells(matrix, candidates, i, fractional, integer)
}

fn admission_rows<const N: usize>(
    matrix: &HermitianBoxV1<N>,
    candidates: &DefiniteCandidatesV1<N>,
    fractional: &mut u32,
    integer: &mut u32,
) -> Definite<()> {
    let mut i = 0;
    while i < N {
        admission_row(matrix, candidates, i, fractional, integer)?;
        i += 1;
    }
    Ok(())
}

/// Finite words, zero unused cells and nonnegative pivots; returns `F`.
fn admission<const N: usize>(
    matrix: &HermitianBoxV1<N>,
    candidates: &DefiniteCandidatesV1<N>,
) -> Definite<u32> {
    let mut fractional = 0;
    let mut integer = 0;
    admission_rows(matrix, candidates, &mut fractional, &mut integer)?;
    if fractional > CHARGE_INPUT_FRACTIONAL_BITS || integer > CHARGE_INPUT_INTEGER_BITS {
        return Err(DefiniteRefusal::InputCapacity);
    }
    Ok(fractional)
}

/// `D_k L_ik` for `k < i`.
fn weigh<const N: usize>(
    ctx: &mut Context,
    candidates: &DefiniteCandidatesV1<N>,
    fractional: u32,
    i: usize,
    weights: &mut Weights<N>,
) -> Definite<()> {
    let mut k = 0;
    while k < i {
        let pivot = decoded(ctx, candidates.pivots[k], fractional)?;
        let multiplier = &candidates.multipliers[i][k];
        let real = decoded(ctx, multiplier.real, fractional)?;
        let imaginary = decoded(ctx, multiplier.imaginary, fractional)?;
        weights.real[k] = ctx.mul(&pivot, &real)?;
        weights.imaginary[k] = ctx.mul(&pivot, &imaginary)?;
        k += 1;
    }
    Ok(())
}

/// `sum_{k < i} D_k |L_ik|^2`.
fn gram<const N: usize>(
    ctx: &mut Context,
    candidates: &DefiniteCandidatesV1<N>,
    fractional: u32,
    i: usize,
    weights: &Weights<N>,
) -> Definite<Small> {
    let mut sum = ZERO;
    let mut k = 0;
    while k < i {
        let multiplier = &candidates.multipliers[i][k];
        let real = decoded(ctx, multiplier.real, fractional)?;
        let imaginary = decoded(ctx, multiplier.imaginary, fractional)?;
        let first: Small = ctx.mul(&weights.real[k], &real)?;
        let second: Small = ctx.mul(&weights.imaginary[k], &imaginary)?;
        let both = ctx.add(&first, &second)?;
        sum = ctx.add(&sum, &both)?;
        k += 1;
    }
    Ok(sum)
}

/// `sum_{k < j} D_k L_ik conj(L_jk)` from the weights of row `i`.
fn cross<const N: usize>(
    ctx: &mut Context,
    candidates: &DefiniteCandidatesV1<N>,
    fractional: u32,
    j: usize,
    weights: &Weights<N>,
) -> Definite<Pair> {
    let mut real = ZERO;
    let mut imaginary = ZERO;
    let mut k = 0;
    while k < j {
        let multiplier = &candidates.multipliers[j][k];
        let r = decoded(ctx, multiplier.real, fractional)?;
        let s = decoded(ctx, multiplier.imaginary, fractional)?;
        let rr: Small = ctx.mul(&weights.real[k], &r)?;
        let ss: Small = ctx.mul(&weights.imaginary[k], &s)?;
        let sr: Small = ctx.mul(&weights.imaginary[k], &r)?;
        let rs: Small = ctx.mul(&weights.real[k], &s)?;
        let in_phase = ctx.add(&rr, &ss)?;
        let quadrature = ctx.subtract(&sr, &rs)?;
        real = ctx.add(&real, &in_phase)?;
        imaginary = ctx.add(&imaginary, &quadrature)?;
        k += 1;
    }
    Ok(Pair { real, imaginary })
}

/// `max(hi - c, c - lo)`, refused when `lo > hi`.
fn spread(
    ctx: &mut Context,
    interval: &IntervalWordsV1,
    fractional: u32,
    center: &Small,
    row: usize,
) -> Definite<Small> {
    let lower = decoded(ctx, interval.lower, 3 * fractional)?;
    let upper = decoded(ctx, interval.upper, 3 * fractional)?;
    let ordered = signed_at_least(&upper, &lower);
    if !ordered {
        return Err(DefiniteRefusal::Inverted(row));
    }
    let above = ctx.subtract(&upper, center)?;
    let below = ctx.subtract(center, &lower)?;
    let wider = signed_at_least(&above, &below);
    Ok(if wider { above } else { below })
}

/// Bound `u_ij` of entry `(i, j)`, added to the demands of rows `i` and `j`.
#[allow(clippy::too_many_arguments)]
fn entry<const N: usize>(
    ctx: &mut Context,
    matrix: &HermitianBoxV1<N>,
    candidates: &DefiniteCandidatesV1<N>,
    fractional: u32,
    i: usize,
    j: usize,
    weights: &Weights<N>,
    demand: &mut [Small; N],
) -> Definite<()> {
    let sum = cross(ctx, candidates, fractional, j, weights)?;
    // The unit diagonal of `L` contributes `D_j L_ij`, lifted to `2^-3F`.
    let shift = fractional as usize;
    let first = &weights.real[j];
    let second = &weights.imaginary[j];
    let lifted_real = Small::signed(ctx.shift(&first.magnitude, shift)?, first.negative);
    let lifted_imaginary = Small::signed(ctx.shift(&second.magnitude, shift)?, second.negative);
    let real = ctx.add(&lifted_real, &sum.real)?;
    let imaginary = ctx.add(&lifted_imaginary, &sum.imaginary)?;
    let cell = &matrix.lower[i][j];
    let real_bound = spread(ctx, &cell.real, fractional, &real, i)?;
    let imaginary_bound = spread(ctx, &cell.imaginary, fractional, &imaginary, i)?;
    let bound = ctx.add(&real_bound, &imaginary_bound)?;
    demand[i] = ctx.add(&demand[i], &bound)?;
    demand[j] = ctx.add(&demand[j], &bound)?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn entries<const N: usize>(
    ctx: &mut Context,
    matrix: &HermitianBoxV1<N>,
    candidates: &DefiniteCandidatesV1<N>,
    fractional: u32,
    i: usize,
    weights: &Weights<N>,
    demand: &mut [Small; N],
) -> Definite<()> {
    let mut j = 0;
    while j < i {
        entry(ctx, matrix, candidates, fractional, i, j, weights, demand)?;
        j += 1;
    }
    Ok(())
}

/// Row `i`: its weights, the residual floor `floor_i - P_ii`, and the bound
/// of each strictly lower entry.
#[allow(clippy::too_many_arguments)]
fn row<const N: usize>(
    ctx: &mut Context,
    matrix: &HermitianBoxV1<N>,
    candidates: &DefiniteCandidatesV1<N>,
    fractional: u32,
    i: usize,
    demand: &mut [Small; N],
    floor: &mut [Small; N],
) -> Definite<()> {
    let mut weights = Weights {
        real: [ZERO; N],
        imaginary: [ZERO; N],
    };
    weigh(ctx, candidates, fractional, i, &mut weights)?;
    let sum = gram(ctx, candidates, fractional, i, &weights)?;
    let pivot = decoded(ctx, candidates.pivots[i], 3 * fractional)?;
    let diagonal = ctx.add(&pivot, &sum)?;
    let top = decoded(ctx, matrix.floor[i], 3 * fractional)?;
    floor[i] = ctx.subtract(&top, &diagonal)?;
    entries(ctx, matrix, candidates, fractional, i, &weights, demand)
}

fn rows<const N: usize>(
    ctx: &mut Context,
    matrix: &HermitianBoxV1<N>,
    candidates: &DefiniteCandidatesV1<N>,
    fractional: u32,
    demand: &mut [Small; N],
    floor: &mut [Small; N],
) -> Definite<()> {
    let mut i = 0;
    while i < N {
        row(ctx, matrix, candidates, fractional, i, demand, floor)?;
        i += 1;
    }
    Ok(())
}

/// `demand_i <= floor_i - P_ii` on every row.
fn dominance<const N: usize>(demand: &[Small; N], floor: &[Small; N]) -> Definite<()> {
    let mut i = 0;
    while i < N {
        let dominant = signed_at_least(&floor[i], &demand[i]);
        if !dominant {
            return Err(DefiniteRefusal::Undominated(i));
        }
        i += 1;
    }
    Ok(())
}

/// Checks the hypotheses of Lean `Certificate.Checks` on actual words, at
/// the common scale `2^-3F`: `0 <= D_i` and
/// `demand n i <= floor i - gram i` on every row, with every interval
/// ordered. Refusal order: admission (finite words, unused cells, capacity,
/// pivot signs, row by row), then ordering and arithmetic row by row, then
/// dominance from row 0.
///
/// Success is conditional on the box enclosing the caller's Hermitian
/// matrix; it then grants `0 <= x* A x` for every `A` in the box. It grants
/// no enclosure of the box, no eigenvalue and no continuum bound.
pub fn evaluate_definite_certificate<'m, const N: usize>(
    matrix: &'m HermitianBoxV1<N>,
    candidates: &DefiniteCandidatesV1<N>,
) -> Result<DefiniteAssessment<'m, N>, DefiniteRefusal> {
    let fractional = admission(matrix, candidates)?;
    let mut ctx = Context::new();
    ctx.stage = ChargeStage::Combine;
    let mut demand = [ZERO; N];
    let mut floor = [ZERO; N];
    rows(
        &mut ctx,
        matrix,
        candidates,
        fractional,
        &mut demand,
        &mut floor,
    )?;
    dominance(&demand, &floor)?;
    Ok(DefiniteAssessment {
        matrix,
        fractional_bits: fractional,
        statistics: RadiusStatistics {
            maximum_intermediate_bits: ctx.stats.maximum_intermediate_bits,
            arithmetic_operations: ctx.stats.arithmetic_operations,
            limb_work: ctx.stats.limb_work,
        },
    })
}
