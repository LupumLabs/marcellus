//! Exact infeasibility witnesses for finite systems of stored binary64 inequalities.
//!
//! Coordinate combinations derive a norm bound from the same rows. That bound
//! pays for a separating combination's nonzero column residual. This does not
//! establish correspondence with a PDE, the LP assembler, or extracted Rust.

use num_bigint::BigInt;
use num_rational::BigRational as Rat;

use crate::binary64::Finite;

mod arithmetic;
#[cfg(test)]
mod tests;

pub const MAX_COLUMNS: usize = 2048;
pub const MAX_ROWS: usize = 32768;
pub const MAX_TERMS: usize = 262144;
pub const MAX_WEIGHTS: usize = 131072;
pub const MAX_OPERATIONS: u64 = 4_000_000;

/// The exact real value of an admitted finite word, including subnormals.
#[derive(Debug, Clone, Copy)]
pub struct Word(Finite);

impl Word {
    pub fn from_bits(bits: u64) -> Result<Self, InputError> {
        Finite::from_bits(bits)
            .map(Self)
            .ok_or(InputError::Nonfinite)
    }

    fn zero(self) -> bool {
        self.0.magnitude().parts().0 == 0
    }

    fn positive(self) -> bool {
        !self.0.is_negative() && !self.zero()
    }

    fn exact(self) -> Rat {
        let (significand, shift) = self.0.magnitude().parts();
        let magnitude = BigInt::from(significand);
        let mut result = if shift >= 1074 {
            Rat::from_integer(magnitude << (shift - 1074))
        } else {
            Rat::new(magnitude, BigInt::from(1) << (1074 - shift))
        };
        if self.0.is_negative() {
            result = -result;
        }
        result
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InputError {
    #[error("nonfinite coefficient or weight")]
    Nonfinite,
    #[error("column count exceeds 1..=2048")]
    Columns,
    #[error("row count exceeds 1..=32768")]
    Rows,
    #[error("matrix terms must be bounded, nonzero and strictly ordered by column")]
    Terms,
    #[error("weights must be bounded, positive and strictly ordered by row")]
    Weights,
    #[error("coordinate witness exceeds 2048 columns")]
    Coordinates,
    #[error("work exceeds four million rational operations")]
    Work,
}

#[derive(Debug)]
pub struct Term {
    column: u16,
    coefficient: Word,
}

impl Term {
    pub const fn new(column: u16, coefficient: Word) -> Self {
        Self {
            column,
            coefficient,
        }
    }
}

#[derive(Debug)]
pub struct Row {
    terms: Vec<Term>,
    rhs: Word,
}

impl Row {
    pub fn new(terms: Vec<Term>, rhs: Word) -> Result<Self, InputError> {
        if terms.len() > MAX_COLUMNS
            || terms.iter().any(|term| term.coefficient.zero())
            || terms
                .windows(2)
                .any(|pair| pair[0].column >= pair[1].column)
        {
            return Err(InputError::Terms);
        }
        Ok(Self { terms, rhs })
    }
}

/// Immutable admitted rows `A x <= b`; the variables have no assumed bounds.
#[derive(Debug)]
pub struct Problem {
    columns: usize,
    rows: Vec<Row>,
}

impl Problem {
    pub fn new(columns: usize, rows: Vec<Row>) -> Result<Self, InputError> {
        if !(1..=MAX_COLUMNS).contains(&columns) {
            return Err(InputError::Columns);
        }
        if !(1..=MAX_ROWS).contains(&rows.len()) {
            return Err(InputError::Rows);
        }
        let terms: usize = rows.iter().map(|row| row.terms.len()).sum();
        if terms > MAX_TERMS
            || rows
                .iter()
                .flat_map(|row| &row.terms)
                .any(|term| usize::from(term.column) >= columns)
        {
            return Err(InputError::Terms);
        }
        Ok(Self { columns, rows })
    }

    pub fn columns(&self) -> usize {
        self.columns
    }
}

#[derive(Debug)]
pub struct Weight {
    row: u16,
    value: Word,
}

impl Weight {
    pub fn new(row: u16, value: Word) -> Result<Self, InputError> {
        if !value.positive() {
            return Err(InputError::Weights);
        }
        Ok(Self { row, value })
    }
}

/// A sparse nonnegative row combination; omitted rows have weight zero.
#[derive(Debug)]
pub struct Combination(Vec<Weight>);

impl Combination {
    pub fn new(weights: Vec<Weight>) -> Result<Self, InputError> {
        if weights.len() > MAX_ROWS || weights.windows(2).any(|pair| pair[0].row >= pair[1].row) {
            return Err(InputError::Weights);
        }
        Ok(Self(weights))
    }
}

/// For each column, combinations approximating `+e_j` and `-e_j`, in that order.
#[derive(Debug)]
pub struct Witness {
    coordinates: Vec<[Combination; 2]>,
    separating: Combination,
}

impl Witness {
    pub fn new(
        coordinates: Vec<[Combination; 2]>,
        separating: Combination,
    ) -> Result<Self, InputError> {
        if coordinates.len() > MAX_COLUMNS {
            return Err(InputError::Coordinates);
        }
        let weights: usize = coordinates
            .iter()
            .flatten()
            .chain(std::iter::once(&separating))
            .map(|combination| combination.0.len())
            .sum();
        if weights > MAX_WEIGHTS {
            return Err(InputError::Weights);
        }
        Ok(Self {
            coordinates,
            separating,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum CheckError {
    #[error("coordinate witness does not cover the problem columns")]
    Coordinates,
    #[error("witness references an absent row")]
    Row,
    #[error("rational operation allowance exhausted")]
    Operations,
    #[error("rational capacity exceeded")]
    Arithmetic,
    #[error("bounded accumulator allocation failed")]
    Allocation,
    #[error("coordinate {column} does not establish a contracting norm bound")]
    NormBound { column: usize },
    #[error("the row combination does not strictly separate")]
    NotSeparated,
}

#[derive(Debug)]
pub struct Budget {
    remaining: u64,
}

impl Budget {
    pub fn new(operations: u64) -> Result<Self, InputError> {
        if operations > MAX_OPERATIONS {
            return Err(InputError::Work);
        }
        Ok(Self {
            remaining: operations,
        })
    }

    pub fn remaining(&self) -> u64 {
        self.remaining
    }
}

/// A successful check is tied to the exact immutable problem it excludes.
///
/// ```compile_fail
/// use navier::separation::{Budget, Problem, Witness, verify};
/// fn replace(problem: &mut Problem, replacement: Problem, witness: &Witness, budget: &mut Budget) {
///     let checked = verify(problem, witness, budget).unwrap();
///     *problem = replacement;
///     let _ = checked.problem();
/// }
/// ```
#[derive(Debug)]
pub struct Verified<'a> {
    problem: &'a Problem,
    norm_bound: Rat,
    margin: Rat,
}

impl Verified<'_> {
    pub fn problem(&self) -> &Problem {
        self.problem
    }

    pub fn norm_bound(&self) -> &Rat {
        &self.norm_bound
    }

    pub fn margin(&self) -> &Rat {
        &self.margin
    }
}

struct Accumulator {
    coefficients: Vec<Rat>,
    present: Vec<bool>,
    touched: Vec<usize>,
}

impl Accumulator {
    fn new(columns: usize) -> Result<Self, CheckError> {
        let mut coefficients = Vec::new();
        let mut present = Vec::new();
        let mut touched = Vec::new();
        coefficients
            .try_reserve_exact(columns)
            .map_err(|_| CheckError::Allocation)?;
        present
            .try_reserve_exact(columns)
            .map_err(|_| CheckError::Allocation)?;
        touched
            .try_reserve_exact(columns)
            .map_err(|_| CheckError::Allocation)?;
        coefficients.resize_with(columns, || arithmetic::integer(0));
        present.resize(columns, false);
        Ok(Self {
            coefficients,
            present,
            touched,
        })
    }

    fn touch(&mut self, column: usize) {
        if !self.present[column] {
            self.present[column] = true;
            self.touched.push(column);
        }
    }

    fn combine(
        &mut self,
        problem: &Problem,
        combination: &Combination,
        arithmetic: &mut arithmetic::Arithmetic<'_>,
    ) -> Result<Rat, CheckError> {
        for column in self.touched.drain(..) {
            self.present[column] = false;
            self.coefficients[column] = arithmetic::integer(0);
        }
        let mut rhs = arithmetic::integer(0);
        for weight in &combination.0 {
            let row = &problem.rows[usize::from(weight.row)];
            let value = weight.value.exact();
            let product = arithmetic.mul(&value, &row.rhs.exact())?;
            rhs = arithmetic.add(&rhs, &product)?;
            for term in &row.terms {
                let column = usize::from(term.column);
                self.touch(column);
                let product = arithmetic.mul(&value, &term.coefficient.exact())?;
                self.coefficients[column] = arithmetic.add(&self.coefficients[column], &product)?;
            }
        }
        Ok(rhs)
    }

    fn residual(
        &mut self,
        target: Option<(usize, i64)>,
        arithmetic: &mut arithmetic::Arithmetic<'_>,
    ) -> Result<Rat, CheckError> {
        if let Some((column, sign)) = target {
            self.touch(column);
            self.coefficients[column] =
                arithmetic.sub(&self.coefficients[column], &arithmetic::integer(sign))?;
        }
        let mut norm = arithmetic::integer(0);
        for &column in &self.touched {
            let value = &self.coefficients[column];
            let magnitude = if value < &arithmetic::integer(0) {
                -value
            } else {
                value.clone()
            };
            norm = arithmetic.add(&norm, &magnitude)?;
        }
        Ok(norm)
    }
}

/// Refusal consumes reached work and grants no infeasibility claim.
pub fn verify<'a>(
    problem: &'a Problem,
    witness: &Witness,
    budget: &mut Budget,
) -> Result<Verified<'a>, CheckError> {
    if witness.coordinates.len() != problem.columns {
        return Err(CheckError::Coordinates);
    }
    if witness
        .coordinates
        .iter()
        .flatten()
        .chain(std::iter::once(&witness.separating))
        .flat_map(|combination| &combination.0)
        .any(|weight| usize::from(weight.row) >= problem.rows.len())
    {
        return Err(CheckError::Row);
    }
    let mut accumulator = Accumulator::new(problem.columns)?;
    let mut arithmetic = arithmetic::Arithmetic(budget);
    let mut bound = arithmetic::integer(0);
    let mut defect = arithmetic::integer(0);
    let one = arithmetic::integer(1);
    for (column, pair) in witness.coordinates.iter().enumerate() {
        for (combination, sign) in pair.iter().zip([1, -1]) {
            let rhs = accumulator.combine(problem, combination, &mut arithmetic)?;
            let residual = accumulator.residual(Some((column, sign)), &mut arithmetic)?;
            if residual >= one {
                return Err(CheckError::NormBound { column });
            }
            bound = bound.max(rhs);
            defect = defect.max(residual);
        }
    }
    let denominator = arithmetic.sub(&one, &defect)?;
    let norm_bound = arithmetic.div(&bound, &denominator)?;
    let rhs = accumulator.combine(problem, &witness.separating, &mut arithmetic)?;
    let residual = accumulator.residual(None, &mut arithmetic)?;
    let allowance = arithmetic.mul(&residual, &norm_bound)?;
    let separation = arithmetic.add(&rhs, &allowance)?;
    if separation >= arithmetic::integer(0) {
        return Err(CheckError::NotSeparated);
    }
    Ok(Verified {
        problem,
        norm_bound,
        margin: -separation,
    })
}
