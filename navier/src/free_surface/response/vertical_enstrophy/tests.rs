use super::super::{
    Cancellation, Limits, MAX_VERTICAL, Method, Operator, Parameters, ProbeSide, Traction,
    VerticalOrder,
};
use super::*;
use num_bigint::BigInt;
use num_rational::BigRational as Rational;

fn integer(value: i64) -> Rational {
    Rational::from_integer(value.into())
}

fn binary_scale(integer: Rational, exponent: i32) -> Rational {
    let factor = Rational::from_integer(BigInt::from(1) << exponent.unsigned_abs() as usize);
    if exponent < 0 {
        integer / factor
    } else {
        integer * factor
    }
}

fn exact_word(word: u64) -> Rational {
    let exponent = ((word >> 52) & 0x7ff) as i32;
    let fraction = word & ((1 << 52) - 1);
    let (mantissa, power) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1 << 52), exponent - 1075)
    };
    let signed = if word >> 63 == 0 {
        mantissa as i64
    } else {
        -(mantissa as i64)
    };
    binary_scale(integer(signed), power)
}

fn exact_ratio(ratio: VerticalEnstrophyRatio<'_>) -> Rational {
    let numerator = ratio
        .numerator()
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::from(0), |n, &limb| (n << 64) + limb);
    let rational = Rational::new(numerator, ratio.odd_denominator().into());
    binary_scale(rational, ratio.binary_exponent())
}

fn temporal_value(row: &RowWords, i: usize, theta: &Rational) -> Rational {
    let old = exact_word(row.source_transverse[i]);
    let first = exact_word(row.stage_transverse[0][i]);
    if row.temporal.stages == 1 {
        return &old + theta * (first - &old);
    }
    let last = exact_word(row.stage_transverse[1][i]);
    let linear = (integer(9) * &first - integer(8) * &old - &last) / integer(2);
    let quadratic = (integer(6) * &old - integer(9) * first + integer(3) * last) / integer(2);
    old + theta * (linear + theta * quadratic)
}

// Use the orthogonal shifted Legendre basis instead of multiplying monomials.
fn oracle(words: &VerticalEnstrophyWords, mode: usize) -> Rational {
    let theta = exact_word(words.time.bits());
    let [cosine, sine] = &words.rows[mode];
    let area = [cosine, sine]
        .into_iter()
        .map(|row| {
            let mut legendre = std::array::from_fn::<_, { MAX_VERTICAL + 1 }, _>(|_| integer(0));
            let linear = temporal_value(row, 0, &theta) / integer(2);
            legendre[0] = linear.clone();
            legendre[1] = linear;
            for i in 1..row.order[1] {
                let delta = temporal_value(row, i, &theta) / integer((4 * i + 2) as i64);
                legendre[i - 1] -= &delta;
                legendre[i + 1] += delta;
            }
            legendre
                .into_iter()
                .enumerate()
                .map(|(i, coefficient)| coefficient.pow(2) / integer((2 * i + 1) as i64))
                .sum::<Rational>()
        })
        .sum::<Rational>();
    let [nx, ny] = cosine.integer_wave.map(i64::from);
    let squared = nx * nx + ny * ny;
    let h = exact_word(cosine.parameters[0]);
    let k0 = exact_word(cosine.parameters[5]);
    area * h * k0.pow(4) * integer(squared * squared) / integer(2)
}

fn operator(order: usize) -> Operator {
    Operator::new(
        Parameters::new([1.25, 1.5, 0.1, 1.0, 0.2, 0.7]).unwrap(),
        VerticalOrder::new(2, order).unwrap(),
    )
    .unwrap()
}

fn zero_receipt(operator: &Operator, method: Method) -> Receipt<'_> {
    let mut state = operator.rest(0.0).unwrap();
    let cell = operator
        .traction_cell(0.0, 0.05, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
        .unwrap();
    state
        .prepare(
            &cell,
            method,
            Limits::default(),
            &mut Budget::new(10_000_000),
        )
        .unwrap()
        .commit()
}

#[test]
fn original_context_and_atomic_debit() {
    let op = operator(1);
    let mut receipt = zero_receipt(&op, Method::BackwardEuler);
    receipt.source[2].transverse[0][1] = -0.0;
    let time = CellLocalTime::new(-0.0).unwrap();
    let mut short = Budget::new(VERTICAL_ENSTROPHY_WORK_BOUND - 1);
    assert_eq!(
        receipt.vertical_enstrophy(time, &mut short).unwrap_err(),
        VerticalEnstrophyRefusal::Budget,
    );
    assert_eq!(short.remaining(), VERTICAL_ENSTROPHY_WORK_BOUND - 1);

    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(VERTICAL_ENSTROPHY_WORK_BOUND, cancellation);
    assert_eq!(
        receipt
            .vertical_enstrophy(time, &mut cancelled)
            .unwrap_err(),
        VerticalEnstrophyRefusal::Cancelled,
    );
    assert_eq!(cancelled.remaining(), 0);

    let mut budget = Budget::new(VERTICAL_ENSTROPHY_WORK_BOUND);
    let result = receipt.vertical_enstrophy(time, &mut budget).unwrap();
    assert_eq!(budget.remaining(), 0);
    assert!(std::ptr::eq(result.receipt(), &receipt));
    assert_eq!(result.time().bits(), (-0.0_f64).to_bits());
    assert_eq!(result.time().side(), ProbeSide::StartRight);
    assert_eq!(result.words().time, time);
    for mode in 0..MODES {
        for phase in 0..2 {
            assert_eq!(
                result.words().rows[mode][phase],
                receipt
                    .capture(mode, phase, 0, Equation::Kinematic)
                    .unwrap()
            );
        }
        assert!(result.mode(mode).unwrap().numerator().is_zero());
    }
    assert!(result.mode(MODES).is_none());
    assert!(result.total().numerator().is_zero());
}

#[test]
fn temporal_methods_and_all_eight_shapes_match_orthogonal_form() {
    let op = operator(MAX_VERTICAL);
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut receipt = zero_receipt(&op, method);
        for mode in 0..MODES {
            for phase in 0..2 {
                for i in 0..MAX_VERTICAL {
                    let sign = if (mode + phase + i) % 2 == 0 {
                        1.0
                    } else {
                        -1.0
                    };
                    let old = (2 * i + mode + 1) as f64 / 8.0;
                    let first = (mode * i + phase + 2) as f64 / 16.0;
                    receipt.source[mode].transverse[i][phase] = sign * old;
                    receipt.stages[0][mode].transverse[i][phase] = -sign * first;
                    receipt.stages[1][mode].transverse[i][phase] = sign * (old + first);
                }
            }
        }
        for time in [0.0, 1.0 / 3.0, 0.5, 1.0] {
            let result = receipt
                .vertical_enstrophy(
                    CellLocalTime::new(time).unwrap(),
                    &mut Budget::new(VERTICAL_ENSTROPHY_WORK_BOUND),
                )
                .unwrap();
            let mut total = integer(0);
            for mode in 0..MODES {
                let expected = oracle(result.words(), mode);
                let actual = result.mode(mode).unwrap();
                assert_eq!(actual.odd_denominator(), 8_442_559_125);
                assert_eq!(actual.binary_exponent(), result.total().binary_exponent());
                assert_eq!(exact_ratio(actual), expected);
                total += expected;
            }
            assert_eq!(exact_ratio(result.total()), total);
        }
    }
}

#[test]
fn exact_cancellation_preserves_a_subnormal_coordinate() {
    let op = operator(MAX_VERTICAL);
    let mut receipt = zero_receipt(&op, Method::RadauIIA);
    let i = MAX_VERTICAL - 1;
    let large = 2.0_f64.powi(900);
    receipt.source[0].transverse[i][0] = 5.0 * large;
    receipt.stages[0][0].transverse[i][0] = large;
    receipt.stages[1][0].transverse[i][0] = large;
    // At theta=1/2 the high-order coordinate above cancels exactly. In the
    // other mode its final vertex alone gives a subnormal / 8 coordinate.
    receipt.stages[1][2].transverse[i][1] = f64::from_bits(1);
    let result = receipt
        .vertical_enstrophy(
            CellLocalTime::new(0.5).unwrap(),
            &mut Budget::new(VERTICAL_ENSTROPHY_WORK_BOUND),
        )
        .unwrap();
    assert!(result.mode(0).unwrap().numerator().is_zero());
    assert!(result.mode(1).unwrap().numerator().is_zero());
    assert!(!result.mode(2).unwrap().numerator().is_zero());
    assert_eq!(exact_ratio(result.total()), oracle(result.words(), 2));
}

#[test]
fn widest_word_charts_remain_exact() {
    let op = operator(MAX_VERTICAL);
    let receipt = zero_receipt(&op, Method::RadauIIA);
    let mut words = capture_words(&receipt, CellLocalTime::from_bits(1).unwrap()).unwrap();
    // Exercise kernel capacity beyond the rounded solver's operating range.
    for row in words.rows.iter_mut().flatten() {
        row.parameters[0] = f64::MAX.to_bits();
        row.parameters[5] = f64::MAX.to_bits();
        row.source_transverse[0] = f64::MAX.to_bits();
        row.source_transverse[MAX_VERTICAL - 1] = (-f64::MAX).to_bits();
        row.stage_transverse[0][0] = f64::MAX.to_bits();
        row.stage_transverse[1][0] = 1;
    }
    let wide = kernel::evaluate(&words).unwrap();
    let ratio = |numerator| VerticalEnstrophyRatio {
        numerator,
        binary_exponent: wide.binary_exponent,
    };
    for (mode, numerator) in wide.modes.iter().enumerate() {
        assert_eq!(exact_ratio(ratio(numerator)), oracle(&words, mode));
    }
    assert_eq!(
        exact_ratio(ratio(&wide.total)),
        (0..MODES).map(|mode| oracle(&words, mode)).sum(),
    );

    for row in words.rows.iter_mut().flatten() {
        row.parameters[0] = 1;
        row.parameters[5] = 1;
        row.source_transverse = [0; MAX_VERTICAL];
        row.stage_transverse[0] = [0; MAX_VERTICAL];
    }
    let tiny = kernel::evaluate(&words).unwrap();
    let result = VerticalEnstrophyRatio {
        numerator: &tiny.total,
        binary_exponent: tiny.binary_exponent,
    };
    assert!(!result.numerator().is_zero());
    assert_eq!(result.binary_exponent(), -11_827);
    assert_eq!(
        exact_ratio(result),
        (0..MODES).map(|mode| oracle(&words, mode)).sum()
    );
}
