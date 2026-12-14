//! Exact admission of quadratic read equality for switched matrix exponentials.
//!
//! A model supplies an initial state `x₀`, generators `Lᵢ` for
//! `x(t) = exp(-t Lᵢ)x(0)`, and a matrix `H` for the difference of the two
//! reads `xᵀ H x`. In the outer-product coordinates `X = x xᵀ` the
//! generator is `Jᵢ X = -Lᵢ X - X Lᵢᵀ` and the read is
//! `f(X) = Σₐᵦ H[a,b] X[a,b]`.
//!
//! A witness gives spanning columns `V`, seed coordinates `s`, and
//! coordinate actions `Mᵢ`. Replay checks `V s = x₀ x₀ᵀ`,
//! `Jᵢ V = V Mᵢ` and `f V = 0`. Thus the admitted read vanishes after
//! every finite word of the declared exact flows with nonnegative durations.
//! The word semantics include the initial read.
//!
//! `Max.SwitchedQuadraticRead.check_sound` proves the corresponding rational
//! replay contract for the original matrix exponential.
//! The `switched-quadratic-read` target of `proofs/extract-rust.sh` captures
//! [`verify`] and the accessors of [`Admitted`] with the pinned Charon and
//! Aeneas tools.

#![allow(
    clippy::question_mark,
    reason = "Keep refusal branches explicit for extraction."
)]

use std::{fmt, num::NonZeroU64};

pub use crate::ledger_step::{Square, Vector};

/// Largest original state dimension supported by this profile.
///
/// This bounds the outer product at 64 coordinates. Replay streams the
/// generator tables and uses no allocation.
pub const MAX_DIMENSION: usize = 8;

/// Largest number of submitted outer-product columns.
pub const MAX_COLUMNS: usize = MAX_DIMENSION * MAX_DIMENSION;

/// Rational data for one initial state and its switched flows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Model<'a> {
    /// Original coordinates. Its length gives the state dimension `n`.
    pub initial: Vector<'a>,
    /// The row-major `n × n` matrix `H`.
    pub read: Square<'a>,
    /// The row-major `n × n` generators in mode order.
    pub generators: &'a [Square<'a>],
}

/// A witness that an outer-product span is invariant and invisible to the read.
///
/// Redundant columns are allowed. The seed coordinates give the column count
/// `r`. For `r = 0` the span consists of zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Basis<'a> {
    /// The `r` row-major `n × n` column matrices, concatenated in order and
    /// encoded over one positive denominator.
    pub columns: Vector<'a>,
    /// The `r` coordinates of the initial outer product.
    pub seed: Vector<'a>,
    /// One row-major `r × r` table per generator. Entry `(c, j)` is the
    /// coefficient of basis column `c` in the image of column `j`.
    pub actions: &'a [Square<'a>],
}

/// Evidence bound to the exact model and span checked by [`verify`].
#[derive(Clone, Copy, Debug)]
pub struct Admitted<'a> {
    model: Model<'a>,
    basis: Basis<'a>,
}

impl<'a> Admitted<'a> {
    /// The checked model, including the initial state and mode order.
    pub const fn model(&self) -> &Model<'a> {
        &self.model
    }

    /// The checked spanning witness.
    pub const fn basis(&self) -> &Basis<'a> {
        &self.basis
    }
}

/// Field identified by a shape error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Table {
    /// The quadratic read matrix.
    Read,
    /// A generator at this mode index.
    Generator(usize),
    /// The concatenated column matrices.
    Columns,
    /// The list of coordinate actions.
    Actions,
    /// The coordinate action at this mode index.
    Action(usize),
}

/// Location of a checked scalar identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Equation {
    /// A seed identity at this outer-product coordinate.
    Seed(usize, usize),
    /// Read annihilation of this basis column.
    Read(usize),
    /// Generator closure at a particular column and coordinate.
    Action {
        /// Generator index in the model.
        generator: usize,
        /// Column to which the generator is applied.
        column: usize,
        /// Row and column of its outer-product matrix entry.
        coordinate: (usize, usize),
    },
}

/// A malformed submission, failed equation, or resource refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The original state has no coordinates.
    EmptyDimension,
    /// The original state dimension exceeds [`MAX_DIMENSION`].
    DimensionLimit(usize),
    /// The column count exceeds [`MAX_COLUMNS`].
    ColumnLimit(usize),
    /// A table or table list has the wrong number of entries.
    Shape {
        /// Affected table.
        table: Table,
        /// Required number of entries.
        expected: usize,
        /// Number of supplied entries.
        actual: usize,
    },
    /// A scalar equation of the submitted witness is false.
    Equation(Equation),
    /// A numerator product or partial sum did not fit in a signed 128-bit integer.
    Overflow(Equation),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyDimension => f.write_str("model has no state coordinates"),
            Self::DimensionLimit(actual) => {
                write!(
                    f,
                    "dimension supports at most {MAX_DIMENSION}, received {actual}"
                )
            }
            Self::ColumnLimit(actual) => {
                write!(
                    f,
                    "basis supports at most {MAX_COLUMNS} columns, received {actual}"
                )
            }
            Self::Shape {
                table,
                expected,
                actual,
            } => write!(
                f,
                "expected {expected} entries in {table:?}, received {actual}"
            ),
            Self::Equation(equation) => write!(f, "false basis equation at {equation:?}"),
            Self::Overflow(equation) => write!(f, "basis replay exceeds i128 at {equation:?}"),
        }
    }
}

impl std::error::Error for Error {}

/// Admit a span for the specified exact switched-flow model.
///
/// # Errors
///
/// Replay first validates sizes, then checks the seed, read, and generator
/// equations in order. A false equation refutes the supplied witness.
/// Overflow leaves the equation undecided.
pub fn verify<'a>(model: &Model<'a>, basis: &Basis<'a>) -> Result<Admitted<'a>, Error> {
    if let Err(error) = check_shapes(model, basis) {
        return Err(error);
    }
    if let Err(error) = check_seed(model, basis) {
        return Err(error);
    }
    if let Err(error) = check_read(model, basis) {
        return Err(error);
    }
    if let Err(error) = check_actions(model, basis) {
        return Err(error);
    }
    Ok(Admitted {
        model: *model,
        basis: *basis,
    })
}

fn check_length(table: Table, actual: usize, expected: usize) -> Result<(), Error> {
    if actual != expected {
        return Err(Error::Shape {
            table,
            expected,
            actual,
        });
    }
    Ok(())
}

fn check_generator_shape<'a>(
    generators: &'a [Square<'a>],
    width: usize,
    index: usize,
) -> Result<(), Error> {
    check_length(
        Table::Generator(index),
        generators[index].numerators.len(),
        width,
    )
}

fn check_action_shape<'a>(
    actions: &'a [Square<'a>],
    width: usize,
    index: usize,
) -> Result<(), Error> {
    check_length(Table::Action(index), actions[index].numerators.len(), width)
}

fn check_generator_shape_step<'a>(
    generators: &'a [Square<'a>],
    width: usize,
    count: usize,
    index: usize,
) -> Option<Result<(), Error>> {
    if index >= count {
        return Some(Ok(()));
    }
    match check_generator_shape(generators, width, index) {
        Ok(()) => None,
        Err(error) => Some(Err(error)),
    }
}

fn check_action_shape_step<'a>(
    actions: &'a [Square<'a>],
    width: usize,
    count: usize,
    index: usize,
) -> Option<Result<(), Error>> {
    if index >= count {
        return Some(Ok(()));
    }
    match check_action_shape(actions, width, index) {
        Ok(()) => None,
        Err(error) => Some(Err(error)),
    }
}

fn check_generator_shapes<'a>(generators: &'a [Square<'a>], width: usize) -> Result<(), Error> {
    let count = generators.len();
    let mut index = 0;
    loop {
        if let Some(verdict) = check_generator_shape_step(generators, width, count, index) {
            break verdict;
        }
        index += 1;
    }
}

fn check_action_shapes<'a>(actions: &'a [Square<'a>], width: usize) -> Result<(), Error> {
    let count = actions.len();
    let mut index = 0;
    loop {
        if let Some(verdict) = check_action_shape_step(actions, width, count, index) {
            break verdict;
        }
        index += 1;
    }
}

fn check_shapes(model: &Model<'_>, basis: &Basis<'_>) -> Result<(), Error> {
    let n = model.initial.numerators.len();
    let r = basis.seed.numerators.len();
    if n == 0 {
        return Err(Error::EmptyDimension);
    }
    if n > MAX_DIMENSION {
        return Err(Error::DimensionLimit(n));
    }
    if r > MAX_COLUMNS {
        return Err(Error::ColumnLimit(r));
    }

    if let Err(error) = check_length(Table::Read, model.read.numerators.len(), n * n) {
        return Err(error);
    }
    if let Err(error) = check_generator_shapes(model.generators, n * n) {
        return Err(error);
    }
    if let Err(error) = check_length(Table::Columns, basis.columns.numerators.len(), r * n * n) {
        return Err(error);
    }
    if let Err(error) = check_length(Table::Actions, basis.actions.len(), model.generators.len()) {
        return Err(error);
    }
    check_action_shapes(basis.actions, r * r)
}

fn denominator_product(left: NonZeroU64, right: NonZeroU64) -> u128 {
    (left.get() as u128) * (right.get() as u128)
}

fn magnitude(value: i128) -> u128 {
    // Adding one before negation keeps i128::MIN in range.
    if value >= 0 {
        value as u128
    } else {
        (-(value + 1)) as u128 + 1
    }
}

// Reduce positive-denominator magnitudes for comparison without a cross product.
fn reduced(numerator: u128, denominator: u128) -> (u128, u128) {
    let (mut a, mut b) = (numerator, denominator);
    while b != 0 {
        let remainder = a % b;
        a = b;
        b = remainder;
    }
    (numerator / a, denominator / a)
}

fn compare(
    left: Option<i128>,
    left_denominator: u128,
    right: Option<i128>,
    right_denominator: u128,
    equation: Equation,
) -> Result<(), Error> {
    let (Some(left), Some(right)) = (left, right) else {
        return Err(Error::Overflow(equation));
    };
    let equal = if left_denominator == right_denominator {
        left == right
    } else if (left < 0) != (right < 0) {
        false
    } else {
        let (left_numerator, left_denominator) = reduced(magnitude(left), left_denominator);
        let (right_numerator, right_denominator) = reduced(magnitude(right), right_denominator);
        left_numerator == right_numerator && left_denominator == right_denominator
    };
    if equal {
        Ok(())
    } else {
        Err(Error::Equation(equation))
    }
}

#[derive(Clone, Copy)]
struct Span {
    start: usize,
    stride: usize,
}

// Traverse entries in increasing stride order. Callers validate the span bounds.
fn dot(
    left: &[i128],
    left_span: Span,
    right: &[i128],
    right_span: Span,
    count: usize,
) -> Option<i128> {
    let mut total = 0i128;
    let mut k = 0;
    loop {
        if k >= count {
            break Some(total);
        }
        let left_entry = left[left_span.start + k * left_span.stride];
        let right_entry = right[right_span.start + k * right_span.stride];
        let Some(term) = left_entry.checked_mul(right_entry) else {
            break None;
        };
        let Some(sum) = total.checked_add(term) else {
            break None;
        };
        total = sum;
        k += 1;
    }
}

fn check_seed(model: &Model<'_>, basis: &Basis<'_>) -> Result<(), Error> {
    let actual_denominator = denominator_product(basis.columns.denominator, basis.seed.denominator);
    let expected_denominator =
        denominator_product(model.initial.denominator, model.initial.denominator);

    check_seed_entries(
        model.initial.numerators,
        basis.columns.numerators,
        basis.seed.numerators,
        actual_denominator,
        expected_denominator,
    )
}

fn check_seed_entries(
    x: &[i128],
    columns: &[i128],
    seed: &[i128],
    actual_denominator: u128,
    expected_denominator: u128,
) -> Result<(), Error> {
    let n = x.len();
    let width = n * n;
    let seed_span = Span {
        start: 0,
        stride: 1,
    };
    let mut entry = 0;
    loop {
        if entry >= width {
            break Ok(());
        }
        let row = entry / n;
        let column = entry % n;
        let components = Span {
            start: entry,
            stride: width,
        };
        let actual = dot(columns, components, seed, seed_span, seed.len());
        if let Err(error) = compare(
            actual,
            actual_denominator,
            x[row].checked_mul(x[column]),
            expected_denominator,
            Equation::Seed(row, column),
        ) {
            break Err(error);
        }
        entry += 1;
    }
}

fn check_read(model: &Model<'_>, basis: &Basis<'_>) -> Result<(), Error> {
    check_read_entries(
        model.read.numerators,
        basis.columns.numerators,
        basis.seed.numerators.len(),
    )
}

fn check_read_entries(read: &[i128], columns: &[i128], r: usize) -> Result<(), Error> {
    let width = read.len();
    let read_span = Span {
        start: 0,
        stride: 1,
    };
    let mut j = 0;
    loop {
        if j >= r {
            break Ok(());
        }
        let equation = Equation::Read(j);
        let column = Span {
            start: j * width,
            stride: 1,
        };
        let Some(numerator) = dot(columns, column, read, read_span, width) else {
            break Err(Error::Overflow(equation));
        };
        if numerator != 0 {
            break Err(Error::Equation(equation));
        }
        j += 1;
    }
}

fn generator_entry(
    generator: &[i128],
    columns: &[i128],
    start: usize,
    n: usize,
    (a, b): (usize, usize),
) -> Option<i128> {
    let mut total = 0i128;
    let mut k = 0;
    loop {
        if k >= n {
            break Some(total);
        }
        let Some(left) = generator[a * n + k].checked_mul(columns[start + k * n + b]) else {
            break None;
        };
        let Some(partial) = total.checked_sub(left) else {
            break None;
        };
        let Some(right) = columns[start + a * n + k].checked_mul(generator[b * n + k]) else {
            break None;
        };
        let Some(sum) = partial.checked_sub(right) else {
            break None;
        };
        total = sum;
        k += 1;
    }
}

fn check_mode<'a>(
    columns: Vector<'a>,
    (n, r): (usize, usize),
    generators: &'a [Square<'a>],
    actions: &'a [Square<'a>],
    mode: usize,
) -> Result<(), Error> {
    let generator = generators[mode];
    let action = actions[mode];
    let actual_denominator = denominator_product(generator.denominator, columns.denominator);
    let claimed_denominator = denominator_product(columns.denominator, action.denominator);

    check_action_entries(
        columns.numerators,
        n,
        r,
        mode,
        generator.numerators,
        action.numerators,
        (actual_denominator, claimed_denominator),
    )
}

fn check_action_entries(
    columns: &[i128],
    n: usize,
    r: usize,
    mode: usize,
    generator: &[i128],
    action: &[i128],
    (actual_denominator, claimed_denominator): (u128, u128),
) -> Result<(), Error> {
    let width = n * n;
    let mut entry = 0;
    loop {
        if entry >= columns.len() {
            break Ok(());
        }
        let j = entry / width;
        let cell = entry % width;
        let coordinate = (cell / n, cell % n);
        let components = Span {
            start: cell,
            stride: width,
        };
        let coefficients = Span {
            start: j,
            stride: r,
        };
        let actual = generator_entry(generator, columns, j * width, n, coordinate);
        let claimed = dot(columns, components, action, coefficients, r);
        if let Err(error) = compare(
            actual,
            actual_denominator,
            claimed,
            claimed_denominator,
            Equation::Action {
                generator: mode,
                column: j,
                coordinate,
            },
        ) {
            break Err(error);
        }
        entry += 1;
    }
}

fn check_actions(model: &Model<'_>, basis: &Basis<'_>) -> Result<(), Error> {
    let n = model.initial.numerators.len();
    let r = basis.seed.numerators.len();
    check_modes(basis.columns, (n, r), model.generators, basis.actions)
}

fn check_mode_step<'a>(
    columns: Vector<'a>,
    dimensions: (usize, usize),
    generators: &'a [Square<'a>],
    actions: &'a [Square<'a>],
    count: usize,
    mode: usize,
) -> Option<Result<(), Error>> {
    if mode >= count {
        return Some(Ok(()));
    }
    match check_mode(columns, dimensions, generators, actions, mode) {
        Ok(()) => None,
        Err(error) => Some(Err(error)),
    }
}

fn check_modes<'a>(
    columns: Vector<'a>,
    dimensions: (usize, usize),
    generators: &'a [Square<'a>],
    actions: &'a [Square<'a>],
) -> Result<(), Error> {
    let count = generators.len();
    let mut mode = 0;
    loop {
        if let Some(verdict) =
            check_mode_step(columns, dimensions, generators, actions, count, mode)
        {
            break verdict;
        }
        mode += 1;
    }
}
