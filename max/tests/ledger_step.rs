//! Exact step-certificate admission on the diamond word and small corpora.

use std::num::NonZeroU64;

use max::ledger_step::{
    Error, Factor, MAX_DIMENSION, PositiveRatio, Ratio, Square, Step, Table, Vector, verify,
};

const fn nz(value: u64) -> NonZeroU64 {
    match NonZeroU64::new(value) {
        Some(value) => value,
        None => panic!("zero denominator in a fixture"),
    }
}

const fn ratio(numerator: u64, denominator: u64) -> Ratio {
    Ratio {
        numerator,
        denominator: nz(denominator),
    }
}

const fn positive(numerator: u64, denominator: u64) -> PositiveRatio {
    PositiveRatio {
        numerator: nz(numerator),
        denominator: nz(denominator),
    }
}

const fn square(numerators: &[i128], denominator: u64) -> Square<'_> {
    Square {
        numerators,
        denominator: nz(denominator),
    }
}

const fn vector(numerators: &[i128], denominator: u64) -> Vector<'_> {
    Vector {
        numerators,
        denominator: nz(denominator),
    }
}

#[path = "fixtures/ledger_step_diamond.rs"]
mod diamond;

use diamond::{FIRST, FIRST_LOW, SECOND, THIRD};

// Edits of the generated steps start from their own numerators and keep their
// denominators, so a regenerated table needs no change here.
fn with_gram<'a>(step: Step<'a>, numerators: &'a [i128]) -> Step<'a> {
    Step {
        gram: Square {
            numerators,
            ..step.gram
        },
        ..step
    }
}

fn with_residual<'a>(step: Step<'a>, numerators: &'a [i128]) -> Step<'a> {
    Step {
        residual: Square {
            numerators,
            ..step.residual
        },
        ..step
    }
}

fn with_lower<'a>(step: Step<'a>, numerators: &'a [i128]) -> Step<'a> {
    Step {
        factor: Factor {
            lower: Square {
                numerators,
                ..step.factor.lower
            },
            ..step.factor
        },
        ..step
    }
}

fn with_pivots<'a>(step: Step<'a>, numerators: &'a [i128]) -> Step<'a> {
    Step {
        factor: Factor {
            pivots: Vector {
                numerators,
                ..step.factor.pivots
            },
            ..step.factor
        },
        ..step
    }
}

#[test]
fn diamond_steps_are_admitted_with_their_coefficients() {
    for step in [FIRST, SECOND, THIRD] {
        let admitted = verify(&step).unwrap();
        assert_eq!(admitted.coefficient(), step.coefficient);
        assert_eq!(admitted.dimension(), step.dimension);
        assert_eq!(admitted.step(), &step);
    }
}

// For the current generated `FIRST`, raising pivot `i` by `1000 * 2^-24`
// breaks dominance in row `i`; the rows are a property of the current tables.
#[test]
fn a_raised_pivot_breaks_dominance_in_its_row() {
    for (index, row) in [(0, 0), (1, 1), (2, 2)] {
        let mut pivots = FIRST.factor.pivots.numerators.to_vec();
        pivots[index] += 1000;
        let step = with_pivots(FIRST, &pivots);
        assert_eq!(verify(&step).unwrap_err(), Error::NotDominant { row });
    }
}

// `FIRST_LOW` is `FIRST` at a lower coefficient with the rounded exact factors
// of its `W`, emitted only when the generator finds the last exact pivot
// negative; that `W` is indefinite, so no factor can be admitted. For the current
// tables, `FIRST`'s own factor fails dominance in row 0 at that coefficient and
// the factor with the last pivot clamped to zero fails in row 2.
#[test]
fn a_coefficient_with_an_indefinite_form_is_refuted() {
    let reused = Step {
        coefficient: FIRST_LOW.coefficient,
        ..FIRST
    };
    assert_eq!(verify(&reused).unwrap_err(), Error::NotDominant { row: 0 });
    let last = FIRST_LOW.dimension - 1;
    assert_eq!(
        verify(&FIRST_LOW).unwrap_err(),
        Error::NegativePivot { index: last }
    );
    let mut clamped = FIRST_LOW.factor.pivots.numerators.to_vec();
    clamped[last] = 0;
    let clamped = with_pivots(FIRST_LOW, &clamped);
    assert_eq!(verify(&clamped).unwrap_err(), Error::NotDominant { row: 2 });
}

#[test]
fn asymmetric_tables_are_malformed() {
    let mut gram = FIRST.gram.numerators.to_vec();
    gram[1] += 1;
    let step = with_gram(FIRST, &gram);
    assert_eq!(
        verify(&step).unwrap_err(),
        Error::Asymmetric {
            table: Table::Gram,
            row: 0,
            column: 1,
        }
    );

    let n = FIRST.dimension;
    let mut residual = FIRST.residual.numerators.to_vec();
    residual[n + 2] += 1;
    assert_eq!(
        verify(&with_residual(FIRST, &residual)).unwrap_err(),
        Error::Asymmetric {
            table: Table::Residual,
            row: 1,
            column: 2,
        }
    );
}

#[test]
fn the_factor_must_be_unit_lower_triangular() {
    let n = FIRST.dimension;
    let mut above = FIRST.factor.lower.numerators.to_vec();
    above[1] = 1;
    assert_eq!(
        verify(&with_lower(FIRST, &above)).unwrap_err(),
        Error::NotUnitLower { row: 0, column: 1 }
    );
    let mut diagonal = FIRST.factor.lower.numerators.to_vec();
    diagonal[n + 1] -= 1;
    assert_eq!(
        verify(&with_lower(FIRST, &diagonal)).unwrap_err(),
        Error::NotUnitLower { row: 1, column: 1 }
    );
}

#[test]
fn zero_denominators_are_unrepresentable() {
    // Every denominator is a `NonZeroU64`, so a zero denominator cannot reach replay.
    assert_eq!(NonZeroU64::new(0), None);
}

// Extreme words for overflow controls.
const MAX: u64 = u64::MAX;
const MAX_UNIT: i128 = u64::MAX as i128;

#[test]
fn a_wide_intermediate_is_refused() {
    // The residual multiplier is about 2^257 and the factor scale 2^192.
    let max = MAX;
    let step = Step {
        dimension: 1,
        gram: square(&[0], max),
        residual: square(&[i128::MAX], max),
        read: vector(&[0], max),
        weight: positive(1, 1),
        coefficient: ratio(max, 1),
        factor: Factor {
            lower: square(&[MAX_UNIT], max),
            pivots: vector(&[0], max),
        },
    };
    assert_eq!(verify(&step).unwrap_err(), Error::Overflow);
}

#[test]
fn dimensions_are_bounded() {
    let empty = Step {
        dimension: 0,
        gram: square(&[], 1),
        residual: square(&[], 1),
        read: vector(&[], 1),
        factor: Factor {
            lower: square(&[], 1),
            pivots: vector(&[], 1),
        },
        ..FIRST
    };
    assert_eq!(verify(&empty).unwrap_err(), Error::EmptyDimension);

    let n = MAX_DIMENSION + 1;
    let squares = vec![0; n * n];
    let vectors = vec![0; n];
    let large = Step {
        dimension: n,
        gram: square(&squares, 1),
        residual: square(&squares, 1),
        read: vector(&vectors, 1),
        factor: Factor {
            lower: square(&squares, 1),
            pivots: vector(&vectors, 1),
        },
        ..FIRST
    };
    assert_eq!(
        verify(&large).unwrap_err(),
        Error::DimensionLimit {
            limit: MAX_DIMENSION,
            actual: n,
        }
    );
}

// An eight-dimensional step with `W = L diag(d) Lᵀ + E` for integer `L` and `d`
// and the tridiagonal dominant `E` with diagonal 3 and off-diagonal -1. With
// `a = 1` and `c = 1/2`, `D = W + hhᵀ + G`. `Max.LedgerStepReplay.full` repeats
// these literals.
const FULL_GRAM: [i128; 64] = [
    -1, 0, 1, -1, 0, 1, -1, 0, 0, 1, -1, 0, 1, -1, 0, 1, 1, -1, 0, 1, -1, 0, 1, -1, -1, 0, 1, -1,
    0, 1, -1, 0, 0, 1, -1, 0, 1, -1, 0, 1, 1, -1, 0, 1, -1, 0, 1, -1, -1, 0, 1, -1, 0, 1, -1, 0, 0,
    1, -1, 0, 1, -1, 0, 1,
];
const FULL_RESIDUAL: [i128; 64] = [
    8, -2, 4, 2, 2, -6, 2, 4, -2, 16, -6, 0, 8, -2, -8, -2, 4, -6, 26, -2, 4, 8, -4, 4, 2, 0, -2,
    24, -14, 4, 14, -20, 2, 8, 4, -14, 38, -18, -14, 36, -6, -2, 8, 4, -18, 58, -10, -32, 2, -8,
    -4, 14, -14, -10, 44, -18, 4, -2, 4, -20, 36, -32, -18, 84,
];
const FULL_READ: [i128; 8] = [1, -1, 2, 0, 1, -2, 1, 3];
const FULL_LOWER: [i128; 64] = [
    2, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, -2, 2, 2, 0, 0, 0, 0, 0, 4, -2, 2, 2, 0, 0, 0,
    0, 0, 4, -2, 2, 2, 0, 0, 0, -4, 0, 4, -2, 2, 2, 0, 0, 2, -4, 0, 4, -2, 2, 2, 0, -2, 2, -4, 0,
    4, -2, 2, 2,
];
const FULL_PIVOTS: [i128; 8] = [3, 6, 9, 3, 6, 9, 3, 6];

fn full(residual: &[i128]) -> Step<'_> {
    Step {
        dimension: MAX_DIMENSION,
        gram: square(&FULL_GRAM, 1),
        residual: square(residual, 2),
        read: vector(&FULL_READ, 1),
        weight: positive(1, 1),
        coefficient: ratio(1, 2),
        factor: Factor {
            lower: square(&FULL_LOWER, 2),
            pivots: vector(&FULL_PIVOTS, 3),
        },
    }
}

#[test]
fn the_largest_dimension_reaches_the_last_row_and_column() {
    let admitted = verify(&full(&FULL_RESIDUAL)).unwrap();
    assert_eq!(admitted.dimension(), MAX_DIMENSION);
    // The last row has slack 2: lowering its diagonal by 3 breaks dominance.
    let mut low = FULL_RESIDUAL;
    low[63] -= 6;
    assert_eq!(
        verify(&full(&low)).unwrap_err(),
        Error::NotDominant { row: 7 }
    );
    let mut asymmetric = FULL_RESIDUAL;
    asymmetric[55] += 1;
    let last = Error::Asymmetric {
        table: Table::Residual,
        row: 6,
        column: 7,
    };
    assert_eq!(verify(&full(&asymmetric)).unwrap_err(), last);
}

#[test]
fn table_lengths_must_match_the_dimension() {
    let n = FIRST.dimension;
    let step = Step {
        read: Vector {
            numerators: &FIRST.read.numerators[..n - 1],
            ..FIRST.read
        },
        ..FIRST
    };
    assert_eq!(
        verify(&step).unwrap_err(),
        Error::Shape {
            table: Table::Read,
            expected: n,
            actual: n - 1,
        }
    );
}

#[test]
fn errors_are_reported_in_the_documented_order() {
    // Repair one defect at a time; each repair exposes the next check. With the
    // current tables, raising the last pivot of `FIRST` by `1000 * 2^-24` fails
    // dominance in row 2.
    let n = FIRST.dimension;
    let short = vec![0; n * n - 1];
    let mut asymmetric = FIRST.gram.numerators.to_vec();
    asymmetric[2 * n + 1] -= 1;
    let mut upper = FIRST.factor.lower.numerators.to_vec();
    upper[2] = 5;
    let mut negative = FIRST.factor.pivots.numerators.to_vec();
    negative[1] = -1;
    negative[2] = -2;
    let mut raised = FIRST.factor.pivots.numerators.to_vec();
    raised[2] += 1000;
    let mut step = with_pivots(
        with_lower(with_gram(with_residual(FIRST, &short), &asymmetric), &upper),
        &negative,
    );
    step.dimension = MAX_DIMENSION + 1;
    let limit = Error::DimensionLimit {
        limit: MAX_DIMENSION,
        actual: MAX_DIMENSION + 1,
    };
    assert_eq!(verify(&step).unwrap_err(), limit);
    step.dimension = n;
    let shape = Error::Shape {
        table: Table::Residual,
        expected: n * n,
        actual: n * n - 1,
    };
    assert_eq!(verify(&step).unwrap_err(), shape);
    step.residual = FIRST.residual;
    let asymmetric = Error::Asymmetric {
        table: Table::Gram,
        row: 1,
        column: 2,
    };
    assert_eq!(verify(&step).unwrap_err(), asymmetric);
    step.gram = FIRST.gram;
    let lower = Error::NotUnitLower { row: 0, column: 2 };
    assert_eq!(verify(&step).unwrap_err(), lower);
    step.factor.lower = FIRST.factor.lower;
    assert_eq!(
        verify(&step).unwrap_err(),
        Error::NegativePivot { index: 1 }
    );
    step.factor.pivots = with_pivots(FIRST, &raised).factor.pivots;
    assert_eq!(verify(&step).unwrap_err(), Error::NotDominant { row: 2 });
    step.factor.pivots = FIRST.factor.pivots;
    assert!(verify(&step).is_ok());
}

#[test]
fn scans_report_the_first_entry_in_row_major_order() {
    let n = FIRST.dimension;
    let mut both = FIRST.gram.numerators.to_vec();
    both[2] += 4;
    both[n + 2] += 6;
    let step = with_gram(FIRST, &both);
    let first = Error::Asymmetric {
        table: Table::Gram,
        row: 0,
        column: 2,
    };
    assert_eq!(verify(&step).unwrap_err(), first);

    let mut gram = FIRST.gram.numerators.to_vec();
    gram[n + 2] += 6;
    let mut residual = FIRST.residual.numerators.to_vec();
    residual[1] += 1;
    let step = with_residual(with_gram(FIRST, &gram), &residual);
    let gram_first = Error::Asymmetric {
        table: Table::Gram,
        row: 1,
        column: 2,
    };
    assert_eq!(verify(&step).unwrap_err(), gram_first);

    let zeros = vec![0; n - 1];
    let step = Step {
        read: vector(&zeros, 1),
        factor: Factor {
            pivots: vector(&zeros, 1),
            ..FIRST.factor
        },
        ..FIRST
    };
    let read_first = Error::Shape {
        table: Table::Read,
        expected: n,
        actual: n - 1,
    };
    assert_eq!(verify(&step).unwrap_err(), read_first);
}

// Rows run in order: a refuted row ends replay before a later overflow, and
// an overflow ends replay before a later refutation. Within a row, overflow
// takes precedence over a refutation.
#[test]
fn residual_rows_fail_in_order() {
    let max = MAX;
    let wide = i128::MAX;
    let two = |gram, residual| Step {
        dimension: 2,
        gram: square(gram, max),
        residual: square(residual, max),
        read: vector(&[0, 0], max),
        weight: positive(1, 1),
        coefficient: ratio(max, 1),
        factor: Factor {
            lower: square(&[MAX_UNIT, 0, 0, MAX_UNIT], max),
            pivots: vector(&[0, 0], max),
        },
    };
    let late_wide = [0, 0, 0, wide];
    let early_wide = [wide, 0, 0, 0];
    let off_wide = [0, wide, wide, 0];
    assert_eq!(
        verify(&two(&[1, 0, 0, 0], &late_wide)).unwrap_err(),
        Error::NotDominant { row: 0 }
    );
    assert_eq!(
        verify(&two(&[-1, 0, 0, 0], &late_wide)).unwrap_err(),
        Error::Overflow
    );
    assert_eq!(
        verify(&two(&[0, 0, 0, 1], &early_wide)).unwrap_err(),
        Error::Overflow
    );
    // Row 0 has a representable negative diagonal before an overflowing entry.
    assert_eq!(
        verify(&two(&[1, 0, 0, 0], &off_wide)).unwrap_err(),
        Error::Overflow
    );
}

#[test]
fn errors_display_their_location() {
    let error = Error::Asymmetric {
        table: Table::Residual,
        row: 1,
        column: 2,
    };
    assert_eq!(
        error.to_string(),
        "Residual differs from its transpose at (1, 2)"
    );
    assert_eq!(
        Error::NotDominant { row: 2 }.to_string(),
        "residual row 2 fails diagonal dominance"
    );
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q {
    numerator: i128,
    denominator: i128,
}

const fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}

impl Q {
    const ZERO: Self = Self::new(0, 1);

    const fn new(numerator: i128, denominator: i128) -> Self {
        let divisor = gcd(numerator, denominator);
        let sign = if denominator < 0 { -1 } else { 1 };
        Self {
            numerator: sign * numerator / divisor,
            denominator: sign * denominator / divisor,
        }
    }

    const fn add(self, rhs: Self) -> Self {
        Self::new(
            self.numerator * rhs.denominator + rhs.numerator * self.denominator,
            self.denominator * rhs.denominator,
        )
    }

    const fn sub(self, rhs: Self) -> Self {
        self.add(Self::new(-rhs.numerator, rhs.denominator))
    }

    const fn mul(self, rhs: Self) -> Self {
        Self::new(
            self.numerator * rhs.numerator,
            self.denominator * rhs.denominator,
        )
    }

    const fn div(self, rhs: Self) -> Self {
        Self::new(
            self.numerator * rhs.denominator,
            self.denominator * rhs.numerator,
        )
    }
}

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % bound
    }

    fn between(&mut self, low: i128, high: i128) -> i128 {
        low + self.below((high - low + 1) as u64) as i128
    }
}

// Owned tables for one step of the corpus.
#[derive(Clone)]
struct Instance {
    n: usize,
    gram: Vec<i128>,
    gram_denominator: u64,
    residual: Vec<i128>,
    residual_denominator: u64,
    read: Vec<i128>,
    read_denominator: u64,
    weight: (u64, u64),
    coefficient: (u64, u64),
    lower: Vec<i128>,
    lower_denominator: u64,
    pivots: Vec<i128>,
    pivot_denominator: u64,
}

impl Instance {
    fn step(&self) -> Step<'_> {
        Step {
            dimension: self.n,
            gram: square(&self.gram, self.gram_denominator),
            residual: square(&self.residual, self.residual_denominator),
            read: vector(&self.read, self.read_denominator),
            weight: positive(self.weight.0, self.weight.1),
            coefficient: ratio(self.coefficient.0, self.coefficient.1),
            factor: Factor {
                lower: square(&self.lower, self.lower_denominator),
                pivots: vector(&self.pivots, self.pivot_denominator),
            },
        }
    }

    // `2c uᵀDu - a (h·u)² - uᵀGu / a`, which is `uᵀWu`.
    fn form(&self, u: &[i128]) -> Q {
        let n = self.n;
        let quadratic = |table: &[i128], denominator: u64| {
            let mut sum = 0;
            for i in 0..n {
                for j in 0..n {
                    sum += u[i] * table[i * n + j] * u[j];
                }
            }
            Q::new(sum, denominator as i128)
        };
        let read = (0..n).map(|i| self.read[i] * u[i]).sum::<i128>();
        let read = Q::new(read, self.read_denominator as i128);
        let a = Q::new(self.weight.0 as i128, self.weight.1 as i128);
        let c = Q::new(self.coefficient.0 as i128, self.coefficient.1 as i128);
        let spread = Q::new(2, 1)
            .mul(c)
            .mul(quadratic(&self.residual, self.residual_denominator));
        let gram = quadratic(&self.gram, self.gram_denominator).div(a);
        spread.sub(a.mul(read).mul(read)).sub(gram)
    }
}

// Build `D` so that `W = L diag(d) Lᵀ + E` for a dominant integer `E`.
fn constructed(rng: &mut Lcg) -> Instance {
    let n = rng.between(1, 3) as usize;
    let lower_denominator = [1, 2, 4][rng.below(3) as usize];
    let pivot_denominator = rng.between(1, 3) as u64;
    let mut lower = vec![0; n * n];
    let mut pivots = vec![0; n];
    let mut excess = vec![0; n * n];
    for i in 0..n {
        lower[i * n + i] = lower_denominator as i128;
        for j in 0..i {
            lower[i * n + j] = rng.between(-3, 3);
            let off = rng.between(-1, 1);
            excess[i * n + j] = off;
            excess[j * n + i] = off;
        }
        pivots[i] = rng.between(0, 4);
    }
    for i in 0..n {
        let cover = (0..n).filter(|&j| j != i).map(|j| excess[i * n + j].abs());
        excess[i * n + i] = cover.sum::<i128>() + rng.between(0, 1);
    }
    let gram_denominator = rng.between(1, 2) as u64;
    let read_denominator = rng.between(1, 2) as u64;
    let mut gram = vec![0; n * n];
    let mut read = vec![0; n];
    for i in 0..n {
        read[i] = rng.between(-2, 2);
        for j in 0..=i {
            let entry = rng.between(-2, 2);
            gram[i * n + j] = entry;
            gram[j * n + i] = entry;
        }
    }
    let weight = (rng.between(1, 3) as u64, rng.between(1, 2) as u64);
    let coefficient = (rng.between(1, 3) as u64, rng.between(1, 2) as u64);
    let a = Q::new(weight.0 as i128, weight.1 as i128);
    let c = Q::new(coefficient.0 as i128, coefficient.1 as i128);
    let mut entries = vec![Q::ZERO; n * n];
    for i in 0..n {
        for j in 0..n {
            let mut w = Q::new(excess[i * n + j], 1);
            for k in 0..n {
                let l = Q::new(lower[i * n + k] * lower[j * n + k], 1);
                let scale = (lower_denominator * lower_denominator * pivot_denominator) as i128;
                w = w.add(l.mul(Q::new(pivots[k], scale)));
            }
            let h = Q::new(
                read[i] * read[j],
                (read_denominator * read_denominator) as i128,
            );
            let g = Q::new(gram[i * n + j], gram_denominator as i128);
            entries[i * n + j] = w.add(a.mul(h)).add(g.div(a)).div(Q::new(2, 1).mul(c));
        }
    }
    let residual_denominator = entries
        .iter()
        .fold(1, |l, q| l / gcd(l, q.denominator) * q.denominator);
    let residual = entries
        .iter()
        .map(|q| q.numerator * (residual_denominator / q.denominator))
        .collect();
    Instance {
        n,
        gram,
        gram_denominator,
        residual,
        residual_denominator: residual_denominator as u64,
        read,
        read_denominator,
        weight,
        coefficient,
        lower,
        lower_denominator,
        pivots,
        pivot_denominator,
    }
}

fn perturbed(rng: &mut Lcg, mut instance: Instance) -> Instance {
    let n = instance.n;
    let i = rng.below(n as u64) as usize;
    let j = rng.below(n as u64) as usize;
    let delta = if rng.below(2) == 0 { -1 } else { 1 };
    match rng.below(3) {
        0 => instance.pivots[i] = (instance.pivots[i] + delta).max(0),
        1 => {
            instance.residual[i * n + j] += delta;
            if i != j {
                instance.residual[j * n + i] += delta;
            }
        }
        _ => instance.coefficient.0 = instance.coefficient.0.saturating_sub(1),
    }
    instance
}

fn grid(n: usize) -> impl Iterator<Item = Vec<i128>> {
    let side = 5usize;
    (0..side.pow(n as u32)).map(move |mut code| {
        let mut u = vec![0; n];
        for entry in &mut u {
            *entry = (code % side) as i128 - 2;
            code /= side;
        }
        u
    })
}

// Admission must imply `a (h·u)² + uᵀGu / a <= 2c uᵀDu` at every grid point.
#[test]
fn admission_implies_the_split_inequality_on_a_corpus() {
    let mut rng = Lcg(0x5eed_1ed6_e05e_7e9a);
    let (mut admitted, mut refuted) = (0, 0);
    for _ in 0..400 {
        let base = constructed(&mut rng);
        assert!(
            verify(&base.step()).is_ok(),
            "constructed {:?}",
            base.step()
        );
        let variant = perturbed(&mut rng, base.clone());
        for instance in [base, variant] {
            match verify(&instance.step()) {
                Ok(verdict) => {
                    admitted += 1;
                    assert_eq!(verdict.dimension(), instance.n);
                    for u in grid(instance.n) {
                        let form = instance.form(&u);
                        assert!(form.numerator >= 0, "{u:?} gives {form:?}");
                    }
                }
                Err(Error::NotDominant { .. }) => refuted += 1,
                Err(error) => panic!("unexpected {error:?}"),
            }
        }
    }
    assert!(
        admitted >= 400 && refuted > 0,
        "{admitted} admitted, {refuted} refuted"
    );
}
