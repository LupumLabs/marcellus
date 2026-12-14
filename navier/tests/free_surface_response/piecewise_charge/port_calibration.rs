use super::port::{BENCHMARK, approximate, exact, upper, wave_numbers, words};
use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::{
    RadiusRefusal, RadiusWordsV1,
    kernel::port::{
        PortRefusal,
        calibration::{
            CALIBRATION_MAX_STARTS, CalibratedAllowance, CalibrationCandidates, CalibrationRefusal,
            FractionV1, HeldOutStartV1, LevelV1, evaluate_calibration,
        },
    },
};
use proptest::prelude::*;

const CELLS: usize = 8;

type Run = Result<CalibratedAllowance<CELLS>, CalibrationRefusal>;

fn level(p: u32, q: u32, u: u32, w: u32) -> LevelV1 {
    LevelV1 {
        epsilon: FractionV1 {
            numerator: p,
            denominator: q,
        },
        delta: FractionV1 {
            numerator: u,
            denominator: w,
        },
    }
}

fn parameters() -> [u64; 6] {
    Parameters::new(BENCHMARK).unwrap().bits()
}

fn fraction(value: FractionV1) -> Q {
    Q::new(
        BigInt::from(value.numerator),
        BigInt::from(value.denominator),
    )
}

/// Row `n` of Pascal's triangle, by addition only.
fn pascal(n: usize) -> Vec<BigInt> {
    let mut row = vec![BigInt::from(1)];
    for _ in 0..n {
        let mut next = vec![BigInt::from(1); row.len() + 1];
        for k in 1..row.len() {
            next[k] = &row[k - 1] + &row[k];
        }
        row = next;
    }
    row
}

/// `Pr(Bin(n, epsilon) <= n - r) <= delta`, in rationals.
fn level_holds(level: &LevelV1, n: usize, r: usize) -> bool {
    let epsilon = fraction(level.epsilon);
    let complement = q(1) - &epsilon;
    let row = pascal(n);
    let tail: Q = (0..=n - r)
        .map(|k| {
            Q::from_integer(row[k].clone()) * epsilon.pow(k as i32) * complement.pow((n - k) as i32)
        })
        .sum();
    tail <= fraction(level.delta)
}

/// Least `n` whose rank `n - drop` meets the level.
fn least_starts(level: &LevelV1, drop: usize) -> usize {
    (drop + 1..)
        .find(|&n| level_holds(level, n, n - drop))
        .unwrap()
}

fn silent() -> HeldOutStartV1<CELLS> {
    HeldOutStartV1 {
        integrals: [[RadiusWordsV1::ZERO; 3]; CELLS],
    }
}

/// Every start has zero residual, so only the level and rank range decide.
fn quiet<const S: usize>(level: &LevelV1, rank: usize) -> Run {
    let starts = [silent(); S];
    let candidates = CalibrationCandidates {
        threshold: words(1.0),
        issued: [words(1.0); CELLS],
    };
    evaluate_calibration(
        level,
        rank,
        &parameters(),
        &wave_numbers(),
        &starts,
        &[words(1.0); CELLS],
        &candidates,
    )
}

fn quiet_at(n: usize, level: &LevelV1, rank: usize) -> Run {
    match n {
        1 => quiet::<1>(level, rank),
        2 => quiet::<2>(level, rank),
        3 => quiet::<3>(level, rank),
        5 => quiet::<5>(level, rank),
        8 => quiet::<8>(level, rank),
        13 => quiet::<13>(level, rank),
        19 => quiet::<19>(level, rank),
        29 => quiet::<29>(level, rank),
        30 => quiet::<30>(level, rank),
        50 => quiet::<50>(level, rank),
        58 => quiet::<58>(level, rank),
        59 => quiet::<59>(level, rank),
        89 => quiet::<89>(level, rank),
        90 => quiet::<90>(level, rank),
        92 => quiet::<92>(level, rank),
        93 => quiet::<93>(level, rank),
        129 => quiet::<129>(level, rank),
        130 => quiet::<130>(level, rank),
        200 => quiet::<200>(level, rank),
        255 => quiet::<255>(level, rank),
        _ => unreachable!("{n}"),
    }
}

const SIZES: [usize; 20] = [
    1, 2, 3, 5, 8, 13, 19, 29, 30, 50, 58, 59, 89, 90, 92, 93, 129, 130, 200, 255,
];

#[test]
fn maximum_rule_at_twentieth_twentieth_needs_fifty_nine_starts() {
    let tolerance = level(1, 20, 1, 20);
    assert!(level_holds(&tolerance, 59, 59));
    assert!(!level_holds(&tolerance, 58, 58));
    let result = quiet::<59>(&tolerance, 59).unwrap();
    assert_eq!((result.starts(), result.rank()), (59, 59));
    assert_eq!(result.level(), tolerance);
    assert!(matches!(
        quiet::<58>(&tolerance, 58),
        Err(CalibrationRefusal::SampleTooSmall)
    ));
    // 19 starts give a marginal 95 % bound only: the tolerance level refuses.
    assert!(matches!(
        quiet::<19>(&tolerance, 19),
        Err(CalibrationRefusal::SampleTooSmall)
    ));
}

#[test]
fn maximum_rule_at_twentieth_hundredth_needs_ninety_starts() {
    let tolerance = level(1, 20, 1, 100);
    assert!(level_holds(&tolerance, 90, 90));
    assert!(!level_holds(&tolerance, 89, 89));
    assert!(quiet::<90>(&tolerance, 90).is_ok());
    assert!(matches!(
        quiet::<89>(&tolerance, 89),
        Err(CalibrationRefusal::SampleTooSmall)
    ));
}

#[test]
fn dropping_the_maximum_needs_more_starts() {
    let tolerance = level(1, 20, 1, 20);
    let least = least_starts(&tolerance, 1);
    assert_eq!(least, 93);
    assert!(quiet::<93>(&tolerance, 92).is_ok());
    // The maximum meets the level at 92 starts; rank 91 does not.
    assert!(quiet::<92>(&tolerance, 92).is_ok());
    assert!(matches!(
        quiet::<92>(&tolerance, 91),
        Err(CalibrationRefusal::InsufficientLevel)
    ));
    let strict = level(1, 20, 1, 100);
    assert_eq!(least_starts(&strict, 1), 130);
    assert!(quiet::<130>(&strict, 129).is_ok());
    assert!(matches!(
        quiet::<129>(&strict, 128),
        Err(CalibrationRefusal::InsufficientLevel)
    ));
}

#[test]
fn largest_sample_fits_the_register() {
    // epsilon = 1 / (2^32 - 1), delta = 1 - epsilon: the widest level words.
    let top = u32::MAX;
    let wide = level(1, top, top - 1, top);
    let result = quiet::<CALIBRATION_MAX_STARTS>(&wide, CALIBRATION_MAX_STARTS).unwrap();
    assert!(result.statistics().maximum_intermediate_bits <= 8200);
    // Rank one folds all 255 binomial terms; it fails the level, not capacity.
    assert!(matches!(
        quiet::<CALIBRATION_MAX_STARTS>(&wide, 1),
        Err(CalibrationRefusal::InsufficientLevel)
    ));
    assert!(matches!(
        quiet::<256>(&wide, 256),
        Err(CalibrationRefusal::SampleCapacity)
    ));
}

/// Mode-zero wave word with `qhat / (2 rho) = 2^-10`, so `Ba = I / 32` exactly.
fn square_waves() -> [RadiusWordsV1; 3] {
    let mut waves = wave_numbers();
    waves[0] = words(1000.0 / 512.0);
    waves
}

const CELL: usize = 3;
const SIGMA: f64 = 0.5;

/// Start `k` has `I = (k + 1) / 4` on mode zero of one cell: score `(k + 1) / 64`.
fn ladder<const S: usize>() -> [HeldOutStartV1<CELLS>; S] {
    let mut starts = [silent(); S];
    for (k, start) in starts.iter_mut().enumerate() {
        start.integrals[CELL][0] = words((k + 1) as f64 / 4.0);
    }
    starts
}

fn tight(threshold: f64) -> CalibrationCandidates<CELLS> {
    CalibrationCandidates {
        threshold: words(threshold),
        issued: [words(threshold * SIGMA); CELLS],
    }
}

fn run<const S: usize>(
    tolerance: &LevelV1,
    rank: usize,
    starts: &[HeldOutStartV1<CELLS>; S],
    candidates: &CalibrationCandidates<CELLS>,
) -> Result<CalibratedAllowance<CELLS>, CalibrationRefusal> {
    evaluate_calibration(
        tolerance,
        rank,
        &parameters(),
        &square_waves(),
        starts,
        &[words(SIGMA); CELLS],
        candidates,
    )
}

fn previous(value: f64) -> f64 {
    f64::from_bits(value.to_bits() - 1)
}

fn next(value: f64) -> f64 {
    f64::from_bits(value.to_bits() + 1)
}

#[test]
fn rank_flips_when_one_more_start_exceeds_the_threshold() {
    let tolerance = level(1, 20, 1, 20);
    let mut starts = ladder::<59>();
    // Ties are covered: the threshold equals the largest score.
    let result = run(&tolerance, 59, &starts, &tight(59.0 / 64.0)).unwrap();
    assert_eq!(result.threshold(), words(59.0 / 64.0));
    assert_eq!(result.issued(), [words(59.0 / 128.0); CELLS]);
    starts[58].integrals[CELL][0] = words(next(59.0 / 4.0));
    assert!(matches!(
        run(&tolerance, 59, &starts, &tight(59.0 / 64.0)),
        Err(CalibrationRefusal::InsufficientRank(58))
    ));
    // A tie at the top: two starts cross together.
    starts[58].integrals[CELL][0] = words(58.0 / 4.0);
    assert!(run(&tolerance, 59, &starts, &tight(58.0 / 64.0)).is_ok());
    assert!(matches!(
        run(&tolerance, 59, &starts, &tight(previous(58.0 / 64.0))),
        Err(CalibrationRefusal::InsufficientRank(57))
    ));
}

#[test]
fn threshold_at_the_rank_order_statistic_flips_exactly() {
    let tolerance = level(1, 5, 1, 20);
    let starts = ladder::<59>();
    for rank in [59, 58, 57, 56] {
        assert!(level_holds(&tolerance, 59, rank));
        let at = rank as f64 / 64.0;
        let result = run(&tolerance, rank, &starts, &tight(at)).unwrap();
        assert_eq!(result.rank(), rank);
        assert!(matches!(
            run(&tolerance, rank, &starts, &tight(previous(at))),
            Err(CalibrationRefusal::InsufficientRank(covered)) if covered == rank - 1
        ));
    }
}

#[test]
fn issue_flips_at_the_exact_product() {
    let tolerance = level(1, 20, 1, 20);
    let starts = ladder::<59>();
    let mut candidates = tight(59.0 / 64.0);
    assert!(run(&tolerance, 59, &starts, &candidates).is_ok());
    candidates.issued[6] = words(previous(59.0 / 128.0));
    assert!(matches!(
        run(&tolerance, 59, &starts, &candidates),
        Err(CalibrationRefusal::InsufficientIssue(6))
    ));
    // A zero threshold on silent starts admits only zero words.
    let calm = [silent(); 59];
    let mut zero = CalibrationCandidates {
        threshold: RadiusWordsV1::ZERO,
        issued: [RadiusWordsV1::ZERO; CELLS],
    };
    assert!(run(&tolerance, 59, &calm, &zero).is_ok());
    zero.issued[2] = words(1.0e-9);
    assert!(matches!(
        run(&tolerance, 59, &calm, &zero),
        Err(CalibrationRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::NonzeroForZero
        )))
    ));
}

#[test]
fn refusals_name_the_failed_premise() {
    let tolerance = level(1, 20, 1, 20);
    for bad in [
        level(0, 20, 1, 20),
        level(20, 20, 1, 20),
        level(21, 20, 1, 20),
        level(1, 20, 0, 20),
        level(1, 20, 20, 20),
        level(1, 0, 1, 20),
        level(1, 20, 1, 0),
    ] {
        assert!(matches!(
            quiet::<59>(&bad, 59),
            Err(CalibrationRefusal::LevelRange)
        ));
    }
    for rank in [0, 60] {
        assert!(matches!(
            quiet::<59>(&tolerance, rank),
            Err(CalibrationRefusal::RankRange)
        ));
    }

    let starts = ladder::<59>();
    let candidates = tight(59.0 / 64.0);
    let check = |parameters: &[u64; 6],
                 waves: &[RadiusWordsV1; 3],
                 scales: &[RadiusWordsV1; CELLS],
                 candidates: &CalibrationCandidates<CELLS>| {
        evaluate_calibration(
            &tolerance, 59, parameters, waves, &starts, scales, candidates,
        )
    };
    let scales = [words(SIGMA); CELLS];
    assert!(check(&parameters(), &square_waves(), &scales, &candidates).is_ok());

    // A wave-number word below k0 |n|: 1.565 < 0.7 sqrt 5.
    let mut low = square_waves();
    low[2] = words(1.565);
    assert!(matches!(
        check(&parameters(), &low, &scales, &candidates),
        Err(CalibrationRefusal::InsufficientWaveNumber(2))
    ));
    low = square_waves();
    low[0] = words(previous(0.7));
    assert!(matches!(
        check(&parameters(), &low, &scales, &candidates),
        Err(CalibrationRefusal::InsufficientWaveNumber(0))
    ));

    let mut dropped = scales;
    dropped[5] = RadiusWordsV1::ZERO;
    assert!(matches!(
        check(&parameters(), &square_waves(), &dropped, &candidates),
        Err(CalibrationRefusal::ZeroScale(5))
    ));

    let loose = CalibrationCandidates {
        threshold: RadiusWordsV1 {
            significand: 1,
            exponent: 0,
        },
        ..candidates
    };
    assert!(matches!(
        check(&parameters(), &square_waves(), &scales, &loose),
        Err(CalibrationRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::Noncanonical
        )))
    ));

    let mut negative = parameters();
    negative[1] = (-1000.0_f64).to_bits();
    assert!(matches!(
        check(&negative, &square_waves(), &scales, &candidates),
        Err(CalibrationRefusal::Port(PortRefusal::NonpositiveParameter))
    ));
    let mut infinite = parameters();
    infinite[5] = f64::INFINITY.to_bits();
    assert!(matches!(
        check(&infinite, &square_waves(), &scales, &candidates),
        Err(CalibrationRefusal::Port(PortRefusal::NonfiniteParameter))
    ));

    // Extreme exponents refuse on capacity; nothing wraps.
    let tiny = RadiusWordsV1 {
        significand: 1 << 63,
        exponent: -1024,
    };
    let huge = RadiusWordsV1 {
        significand: 1 << 63,
        exponent: 1024,
    };
    let mut deep = ladder::<59>();
    deep[0].integrals[CELL] = [tiny, tiny, huge];
    let fine = CalibrationCandidates {
        threshold: tiny,
        issued: [tiny; CELLS],
    };
    assert!(matches!(
        evaluate_calibration(
            &tolerance,
            59,
            &parameters(),
            &square_waves(),
            &deep,
            &[tiny; CELLS],
            &fine,
        ),
        Err(CalibrationRefusal::Port(PortRefusal::Radius(
            RadiusRefusal::Arithmetic(ChargeRefusal::ArithmeticCapacity(_))
        )))
    ));
}

/// Independent exact statement of the rank and issue checks.
struct Oracle {
    density: Q,
}

impl Oracle {
    fn new() -> Self {
        Self {
            density: word(parameters()[1]),
        }
    }

    /// `Ba_j^2 = sum_m (qhat_m / rho) I_m^2 / 2`.
    fn cost_square(&self, waves: &[RadiusWordsV1; 3], integrals: &[RadiusWordsV1; 3]) -> Q {
        (0..3)
            .map(|m| exact(waves[m]) / &self.density * exact(integrals[m]).pow(2) / q(2))
            .sum()
    }

    fn covered(
        &self,
        waves: &[RadiusWordsV1; 3],
        starts: &[HeldOutStartV1<CELLS>],
        scales: &[RadiusWordsV1; CELLS],
        threshold: RadiusWordsV1,
    ) -> usize {
        let t = exact(threshold);
        starts
            .iter()
            .filter(|start| {
                (0..CELLS).all(|j| {
                    self.cost_square(waves, &start.integrals[j]) <= (&t * exact(scales[j])).pow(2)
                })
            })
            .count()
    }
}

const PROPERTY_STARTS: usize = 24;

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// The level decision and its refusal kind are exactly the rational tail.
    #[test]
    fn level_matches_the_binomial_oracle(
        size in 0..SIZES.len(),
        q_word in 2_u32..200,
        p_fraction in 0.0_f64..1.0,
        w_word in 2_u32..1000,
        u_fraction in 0.0_f64..1.0,
        rank_fraction in 0.0_f64..1.0,
    ) {
        let n = SIZES[size];
        let p = 1 + ((q_word - 1) as f64 * p_fraction) as u32 % (q_word - 1);
        let u = 1 + ((w_word - 1) as f64 * u_fraction) as u32 % (w_word - 1);
        let rank = 1 + (n as f64 * rank_fraction) as usize % n;
        let tolerance = level(p, q_word, u, w_word);
        let maximum = level_holds(&tolerance, n, n);
        let expected = level_holds(&tolerance, n, rank);
        let actual = quiet_at(n, &tolerance, rank);
        prop_assert_eq!(actual.is_ok(), expected, "{:?}", actual.err());
        match actual {
            Err(CalibrationRefusal::SampleTooSmall) => prop_assert!(!maximum),
            Err(CalibrationRefusal::InsufficientLevel) => prop_assert!(maximum),
            Err(other) => prop_assert!(false, "{:?}", other),
            Ok(result) => prop_assert_eq!(result.rank(), rank),
        }
    }

    /// Acceptance is exactly level, rank count and issue, in rationals.
    #[test]
    fn acceptance_matches_the_rational_oracle(
        integrals in prop::collection::vec(0.0_f64..1.0e-2, PROPERTY_STARTS * CELLS * 3),
        silence in prop::collection::vec(any::<bool>(), PROPERTY_STARTS * CELLS * 3),
        scales in prop::array::uniform8(0.5_f64..2.0),
        threshold in 0.0_f64..6.0e-4,
        short in prop::option::weighted(0.3, 0..CELLS),
        rank in 8_usize..=PROPERTY_STARTS,
        wave_slack in prop::array::uniform3(0.0_f64..0.5),
    ) {
        let oracle = Oracle::new();
        let nominal = [0.7, 1.4, 0.7 * 5.0_f64.sqrt() * (1.0 + 1.0e-15)];
        let waves = [0, 1, 2].map(|m| words(nominal[m] * (1.0 + wave_slack[m])));
        let mut starts = [silent(); PROPERTY_STARTS];
        for (k, start) in starts.iter_mut().enumerate() {
            for (j, cell) in start.integrals.iter_mut().enumerate() {
                for (m, integral) in cell.iter_mut().enumerate() {
                    let index = (k * CELLS + j) * 3 + m;
                    let value = if silence[index] { 0.0 } else { integrals[index] };
                    *integral = words(value);
                }
            }
        }
        let scales = scales.map(words);
        // The least word at or above each product; one cell may fall one word short.
        let mut issued = [0, 1, 2, 3, 4, 5, 6, 7].map(|j| {
            upper(
                &(exact(words(threshold)) * exact(scales[j])),
                threshold * approximate(scales[j]),
            )
        });
        if let Some(j) = short
            && issued[j].significand != 0
        {
            issued[j] = words(previous(approximate(issued[j])));
        }
        let candidates = CalibrationCandidates {
            threshold: words(threshold),
            issued,
        };
        let tolerance = level(1, 2, 1, 2);
        let covered = oracle.covered(&waves, &starts, &scales, candidates.threshold);
        let issued = (0..CELLS).all(|j| {
            exact(candidates.issued[j]) >= exact(candidates.threshold) * exact(scales[j])
        });
        let expected =
            level_holds(&tolerance, PROPERTY_STARTS, rank) && covered >= rank && issued;
        let actual = evaluate_calibration(
            &tolerance, rank, &parameters(), &waves, &starts, &scales, &candidates,
        );
        prop_assert_eq!(actual.is_ok(), expected, "{:?} covered {}", actual.err(), covered);
        if let Err(CalibrationRefusal::InsufficientRank(count)) = actual {
            prop_assert_eq!(count, covered);
        }
        if let Ok(result) = actual {
            prop_assert_eq!(result.issued(), candidates.issued);
        }
    }
}
