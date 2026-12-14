//! The producer end to end: witnesses for named acquisitions against an
//! independent high-precision evaluation of the same field, decided by the
//! committed kernel.

use super::super::ExposureMomentRefusal;
use super::super::contract::{MomentWords, produce};
use super::super::reference::{Real, dyadic, exact, q};
use super::super::space::BASIS;
use super::tables::{Cell, Fixture, exact_space, exact_time};
use crate::free_surface::response::exposure_covariance::{
    EXPOSURE_TURN_Q64, ExposureClaim, ExposureEvidence, ExposureIdentity, ExposurePart,
    ExposureRefusal, ExposureTolerance, ExposureVerdict, ExposureWitness, ExposureWord,
    MomentEvidence, kernel,
};
use crate::free_surface::response::{HorizontalObservationMask, MODES, WAVES};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use proptest::prelude::*;

const TURN: u128 = EXPOSURE_TURN_Q64;

/// `[E r, E s, E[r s], E[s^2], E[r^2]]` from the corner space reference and
/// the exact time reference.
fn exact_moments(identity: &ExposureIdentity) -> [Real; 5] {
    let rectangle = identity.rectangle;
    let (space_mean, space_pair) =
        exact_space(rectangle.origin.map(|c| c.word()), rectangle.span_q64);
    let (time_mean, time_pair) = exact_time(identity);
    let retained = identity.mask.retained();
    let mut out = [
        Real::zero(),
        Real::zero(),
        Real::zero(),
        Real::zero(),
        Real::zero(),
    ];
    for a in 0..BASIS {
        let mean = space_mean[a].mul_q(&time_mean[a]);
        let slot = if retained[a / 2] { 0 } else { 1 };
        out[slot] = out[slot].add(&mean);
        for b in 0..BASIS {
            let term = space_pair[a][b].mul_q(&time_pair[a][b]);
            let slot = match (retained[a / 2], retained[b / 2]) {
                (true, true) => 4,
                (true, false) => 2,
                (false, false) => 3,
                (false, true) => continue,
            };
            out[slot] = out[slot].add(&term);
        }
    }
    out
}

/// `sum_b max |K h|` over cells and nodes: the slope amplitude scale `S`.
fn amplitude_scale(identity: &ExposureIdentity) -> f64 {
    let k0 = f64::from_bits(identity.lineage.parameters.bits()[5]);
    let d = identity.direction.map(f64::from_bits);
    let mut total = 0.0;
    for b in 0..BASIS {
        let n = WAVES[b / 2];
        let factor = (k0 * (d[0] * f64::from(n[0]) + d[1] * f64::from(n[1]))).abs();
        let mut largest: f64 = 0.0;
        for cell in identity.lineage.cells.iter() {
            let mut nodes = vec![cell.source_height, cell.stage_height[0]];
            if cell.stages == 2 {
                nodes.push(cell.stage_height[1]);
            }
            for words in nodes {
                largest = largest.max(f64::from_bits(words[b / 2][b % 2]).abs());
            }
        }
        total += factor * largest;
    }
    total
}

fn words_of(found: &MomentWords) -> [[i64; 2]; 4] {
    [
        found.retained_mean,
        found.omitted_mean,
        found.cross,
        found.omitted_square,
    ]
}

/// Checks containment and returns the largest word width at `2^-q`.
fn check(identity: &ExposureIdentity, q: u32) -> i64 {
    checked(identity, q).unwrap()
}

/// As `check`, through the public `moment_witness`, or `None` after checking
/// that a range refusal is genuine: the exact value of the named word, or the
/// exact variance for `RetainedVariance`, reaches `2^(62 - q)` in magnitude
/// up to the word radii, far below `2^-30` here.
fn checked(identity: &ExposureIdentity, q: u32) -> Option<i64> {
    let exact = exact_moments(identity);
    let variance = exact[4].sub(&exact[0].mul(&exact[0]));
    let witness = match identity.moment_witness(q) {
        Ok(witness) => witness,
        Err(ExposureMomentRefusal::Range(word)) => {
            let value = match word {
                ExposureWord::RetainedMean => &exact[0],
                ExposureWord::OmittedMean => &exact[1],
                ExposureWord::Cross => &exact[2],
                ExposureWord::OmittedSquare => &exact[3],
                ExposureWord::RetainedVariance => &variance,
                other => panic!("unexpected range refusal {other:?}"),
            };
            let [low, high] = value.ends();
            let limit = dyadic(1, q) * Q::from_integer(BigInt::from(1) << 62) - dyadic(1, 30);
            assert!(high >= limit || -low >= limit, "{word:?} refused at q={q}");
            return None;
        }
        Err(other) => panic!("{other:?}"),
    };
    assert!(*witness.identity() == *identity);
    let ExposureEvidence::Moments(words) = witness.evidence() else {
        panic!("not moments")
    };
    assert_eq!(words.fractional_bits(), q);
    let found = [
        words.retained_mean(),
        words.omitted_mean(),
        words.cross(),
        words.omitted_square(),
    ];
    // The adapter carries the kernel's words in their places.
    let raw = produce(identity, q).unwrap();
    assert_eq!(found, words_of(&raw));
    assert_eq!(words.retained_variance_upper(), Some(raw.retained_variance));
    for (k, words) in found.iter().enumerate() {
        let words = [i128::from(words[0]), i128::from(words[1])];
        assert!(exact[k].inside(words, q), "moment {k} at q={q}: {words:?}");
    }
    // v_hi bounds the exact variance.
    let [_, upper] = variance.ends();
    assert!(upper <= dyadic(raw.retained_variance.into(), q), "variance");
    // The consumer admits every produced word.
    assert_eq!(kernel::admit_moments(&words), Ok(()));
    found.iter().map(|w| w[1] - w[0]).max()
}

fn evidence(found: &MomentWords) -> MomentEvidence {
    MomentEvidence::new(
        found.fractional_bits,
        found.retained_mean,
        found.omitted_mean,
        found.cross,
        found.omitted_square,
        Some(found.retained_variance),
    )
    .unwrap()
}

/// Half the widest Q62 moment word, and the amplitude scale `S`, unless a
/// word leaves the Q62 range.
fn radius(identity: &ExposureIdentity) -> Option<(f64, f64)> {
    let widest = checked(identity, 62)?;
    Some((widest as f64 / 2f64.powi(63), amplitude_scale(identity)))
}

#[test]
fn raw_moment_radii_scale_with_the_squared_amplitude() {
    // Deterministic draws of the fixture strategy. The radius has a part in
    // S^2 (phases and window factors against the time tables) and a floor
    // (the Q46 cell means against the space tables); both are reported.
    let mut runner = proptest::test_runner::TestRunner::deterministic();
    let strategy = super::tables::fixtures();
    let mut relative = 0.0_f64;
    let mut absolute = 0.0_f64;
    let mut measured = 0;
    for _ in 0..24 {
        let tree = strategy.new_tree(&mut runner).unwrap();
        let fixture = proptest::strategy::ValueTree::current(&tree);
        let Some((radius, s)) = radius(&fixture.identity()) else {
            continue;
        };
        measured += 1;
        absolute = absolute.max(radius);
        if s >= 0.25 {
            relative = relative.max(radius / (s * s));
        }
    }
    eprintln!(
        "worst raw radius: 2^{:.2} S^2 for S >= 1/4, 2^{:.2} overall",
        relative.log2(),
        absolute.log2()
    );
    assert!(measured >= 20, "{measured}");
    assert!(relative <= 2f64.powi(-39) && absolute <= 2f64.powi(-40));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn witnesses_enclose_the_exact_moments(fixture in super::tables::fixtures(), q in prop::sample::select(vec![24_u32, 48, 62])) {
        let identity = fixture.identity();
        // Large random amplitudes may leave the Q62 range: refused, and
        // checked to be genuine, with nothing further to decide.
        let Some(widest) = checked(&identity, q) else {
            return Ok(());
        };
        // Raw moment radius against the squared slope amplitude, at Q62.
        if q == 62 {
            let s = amplitude_scale(&identity);
            let radius = widest as f64 / 2f64.powi(63);
            prop_assert!(radius <= 2f64.powi(-37) * s * s + 2f64.powi(-39), "radius {} S {}", radius, s);
        }
        // Decide at tolerances well above and below the exact correction and
        // check each verdict against the reference interval of DeltaV.
        if q == 48 {
            let correction = exact_correction(&identity);
            let size = correction.value().abs();
            let [low, high] = correction.ends();
            for (eps, expected) in [
                (1.5 * size + 2f64.powi(-30), Some(ExposureVerdict::Accept)),
                (0.5 * size, (size > 2f64.powi(-28)).then_some(ExposureVerdict::Violation)),
            ] {
                let words = (eps * 2f64.powi(48)) as i64;
                let found = decide(&identity, q, words);
                let eps = dyadic(words.into(), 48);
                match found {
                    ExposureVerdict::Accept => prop_assert!(-&eps <= low && high <= eps),
                    ExposureVerdict::Violation => prop_assert!(high < -&eps || low > eps),
                    ExposureVerdict::Unresolved => {}
                }
                if let Some(expected) = expected {
                    prop_assert_eq!(found, expected);
                }
            }
        }
    }
}

/// `DeltaV = 2 (E[r s] - E r E s) + E[s^2] - (E s)^2` from the references.
fn exact_correction(identity: &ExposureIdentity) -> Real {
    let [r, s, rs, ss, _] = exact_moments(identity);
    let m = rs.sub(&r.mul(&s));
    m.scale(2).add(&ss.sub(&s.mul(&s)))
}

/// The kernel's verdict on the produced witness at `tolerance / 2^q`.
fn decide(identity: &ExposureIdentity, q: u32, tolerance: i64) -> ExposureVerdict {
    let witness = ExposureWitness::new(
        identity.clone(),
        ExposureEvidence::Moments(evidence(&produce(identity, q).unwrap())),
    );
    let claim = ExposureClaim::new(
        identity.clone(),
        ExposureTolerance::new(tolerance, q).unwrap(),
    );
    claim.decide(&witness).unwrap().verdict()
}

// ---- Acceptance controls ----

/// Span `(2^63, 2^64)`, direction `(0, 1)`, `k0 = 1`, one Euler cell, shutter
/// `[0, 1]`, mask `0b010`; `a_(0,2) = (1/16, 0)`, `a_(1,2) = (1/32, 0)` and
/// `a_(1,0) = 0`, the omitted stage height `stage` (constant at `1/32`).
fn control(origin: u64, stage: f64) -> Fixture {
    let mut heights = [[[0.0; 2]; MODES]; 3];
    for node in &mut heights {
        node[1] = [1.0 / 16.0, 0.0];
        node[2] = [1.0 / 32.0, 0.0];
    }
    heights[1][2] = [stage, 0.0];
    Fixture {
        k0: 1.0,
        direction: [0.0, 1.0],
        cells: vec![Cell {
            radau: false,
            duration: 1.0,
            heights,
        }],
        mask: [false, true, false],
        origin: [origin, 0],
        span: [1 << 63, TURN],
        shutter: [0.0, 1.0],
    }
}

const BITS: u32 = 40;

/// The kernel's verdict on the producer's witness for `fixture` at `eps`.
fn verdict(fixture: &Fixture, eps: &Q) -> ExposureVerdict {
    let identity = fixture.identity();
    let witness = ExposureWitness::new(
        identity.clone(),
        ExposureEvidence::Moments(evidence(&produce(&identity, BITS).unwrap())),
    );
    let scaled = eps * Q::from_integer(BigInt::from(1) << BITS);
    let tolerance =
        ExposureTolerance::new(scaled.floor().to_integer().try_into().unwrap(), BITS).unwrap();
    ExposureClaim::new(identity, tolerance)
        .decide(&witness)
        .unwrap()
        .verdict()
}

/// `a + b / pi` at both ends of the reference pi.
fn with_pi(a: Q, b: Q) -> [Q; 2] {
    let inverse = super::super::reference::pi().recip();
    let [low, high] = inverse.ends();
    let ends = [&a + &b * &low, &a + &b * &high];
    if ends[0] <= ends[1] {
        ends
    } else {
        [ends[1].clone(), ends[0].clone()]
    }
}

#[test]
fn p1_window_covariance_decides_both_ways() {
    // E r = E s = 0, E[r s] = -1/(64 pi), E[s^2] = 1/256, v = 1/64.
    let fixture = control(1 << 62, 1.0 / 32.0);
    let identity = fixture.identity();
    let found = produce(&identity, BITS).unwrap();
    assert_eq!([found.retained_mean, found.omitted_mean], [[0, 0]; 2]);
    let cross = with_pi(q(0, 1), q(-1, 64));
    let words = |w: [i64; 2]| [dyadic(w[0].into(), BITS), dyadic(w[1].into(), BITS)];
    assert!(words(found.cross)[0] <= cross[0] && cross[1] <= words(found.cross)[1]);
    let square = words(found.omitted_square);
    assert!(square[0] <= q(1, 256) && q(1, 256) <= square[1]);
    assert!(dyadic(found.retained_variance.into(), BITS) >= q(1, 64));
    check(&identity, BITS);
    // DeltaV = 1/256 - 1/(32 pi) = -0.0060409.
    assert_eq!(verdict(&fixture, &q(1, 128)), ExposureVerdict::Accept);
    assert_eq!(verdict(&fixture, &q(5, 1024)), ExposureVerdict::Violation);
}

#[test]
fn p2_the_shift_alone_flips_p1() {
    // Origin (0, 0): E[r s] = 0, DeltaV = 1/256.
    let fixture = control(0, 1.0 / 32.0);
    check(&fixture.identity(), BITS);
    assert_eq!(verdict(&fixture, &q(5, 1024)), ExposureVerdict::Accept);
    // The witness for one window is refused for the other's claim.
    let witness = ExposureWitness::new(
        fixture.identity(),
        ExposureEvidence::Moments(evidence(&produce(&fixture.identity(), BITS).unwrap())),
    );
    let claim = ExposureClaim::new(
        control(1 << 62, 1.0 / 32.0).identity(),
        ExposureTolerance::new(5 << (BITS - 10), BITS).unwrap(),
    );
    assert_eq!(
        claim.decide(&witness).unwrap_err(),
        ExposureRefusal::Mismatch(ExposurePart::Rectangle)
    );
}

#[test]
fn p3_time_variance_of_the_omitted_amplitude_is_kept() {
    // Omitted stage height 3/32: E[r s] = -1/(32 pi), E[s^2] = 13/768,
    // DeltaV = -0.0029673; Accept at 1/256.
    let fixture = control(1 << 62, 3.0 / 32.0);
    let identity = fixture.identity();
    let found = produce(&identity, BITS).unwrap();
    let square = [
        dyadic(found.omitted_square[0].into(), BITS),
        dyadic(found.omitted_square[1].into(), BITS),
    ];
    assert!(square[0] <= q(13, 768) && q(13, 768) <= square[1]);
    check(&identity, BITS);
    assert_eq!(verdict(&fixture, &q(1, 256)), ExposureVerdict::Accept);
    // The square of the mean amplitude, 1/64, drops the time variance and
    // decides -0.0042694 a violation.
    let wrong = MomentEvidence::new(
        BITS,
        found.retained_mean,
        found.omitted_mean,
        found.cross,
        [1 << (BITS - 6), 1 << (BITS - 6)],
        Some(found.retained_variance),
    )
    .unwrap();
    let witness = ExposureWitness::new(identity.clone(), ExposureEvidence::Moments(wrong));
    let claim = ExposureClaim::new(
        identity,
        ExposureTolerance::new(1 << (BITS - 8), BITS).unwrap(),
    );
    assert_eq!(
        claim.decide(&witness).unwrap().verdict(),
        ExposureVerdict::Violation
    );
}

#[test]
fn p4_full_torus_means_vanish_and_tiny_windows_stay_tight() {
    let mut torus = control(1 << 62, 3.0 / 32.0);
    torus.span = [TURN, TURN];
    torus.mask = [true, false, false];
    torus.direction = [1.0, 1.0];
    let found = produce(&torus.identity(), 62).unwrap();
    assert_eq!(
        [found.retained_mean, found.omitted_mean, found.cross],
        [[0, 0]; 3]
    );
    check(&torus.identity(), 62);
    let mut tiny = torus.clone();
    tiny.span = [1, 1];
    let widest = check(&tiny.identity(), 62);
    assert!(widest <= 1 << 26, "{widest}");
}

#[test]
fn half_period_shifts_flip_the_omitted_sign() {
    // Half a turn in x flips the odd-x mode (1, 2) and keeps (0, 2):
    // E[r s] changes sign, E[s^2] does not, and the verdict at 1/128 flips.
    let base = control(1 << 62, 1.0 / 32.0);
    let shifted = control((1 << 62) + (1 << 63), 1.0 / 32.0);
    let [a, b] = [&base, &shifted].map(|f| produce(&f.identity(), BITS).unwrap());
    assert!(a.cross[1] < 0 && b.cross[0] > 0);
    assert!((a.cross[0] + b.cross[1]).abs() <= 4 && (a.cross[1] + b.cross[0]).abs() <= 4);
    check(&shifted.identity(), BITS);
    assert_eq!(verdict(&base, &q(1, 128)), ExposureVerdict::Accept);
    assert_eq!(verdict(&shifted, &q(1, 128)), ExposureVerdict::Violation);
}

#[test]
fn a_mask_change_on_the_same_history_changes_the_verdict() {
    // Retaining mode (1, 2) too leaves no omitted slope: DeltaV = 0.
    let base = control(1 << 62, 1.0 / 32.0);
    let mut kept = base.clone();
    kept.mask = [false, true, true];
    assert_eq!(verdict(&base, &q(5, 1024)), ExposureVerdict::Violation);
    assert_eq!(verdict(&kept, &q(5, 1024)), ExposureVerdict::Accept);
    let found = produce(&kept.identity(), BITS).unwrap();
    assert_eq!(
        [found.omitted_mean, found.cross, found.omitted_square],
        [[0, 0]; 3]
    );
    let witness =
        ExposureWitness::new(kept.identity(), ExposureEvidence::Moments(evidence(&found)));
    let claim = ExposureClaim::new(
        base.identity(),
        ExposureTolerance::new(5 << (BITS - 10), BITS).unwrap(),
    );
    assert_eq!(
        claim.decide(&witness).unwrap_err(),
        ExposureRefusal::Mismatch(ExposurePart::Mask)
    );
}

#[test]
fn distinct_nonzero_means_keep_their_places() {
    // A window of 2^-40 turns at y = 1/16 with direction y, where
    // -sqrt 2 sin(pi / 4) = -1: E r is near -1/8 (mode (0, 2), slope
    // amplitude 1/8) and E s near -1/16 (mode (1, 2), amplitude 1/16).
    let mut fixture = control(12_345 << 20, 1.0 / 32.0);
    fixture.origin[1] = 1 << 60;
    fixture.span = [1 << 24, 1 << 24];
    let identity = fixture.identity();
    check(&identity, 62);
    let ExposureEvidence::Moments(words) = identity.moment_witness(62).unwrap().evidence() else {
        panic!("not moments")
    };
    let middle = |w: [i64; 2]| (w[0] / 2 + w[1] / 2) as f64 / 2f64.powi(62);
    let [r, s] = [words.retained_mean(), words.omitted_mean()].map(middle);
    assert!(
        (r + 0.125).abs() < 1e-6 && (s + 0.0625).abs() < 1e-6,
        "{r} {s}"
    );
}

#[test]
fn a_moment_inside_one_grid_cell_is_floored_below_and_ceiled_above() {
    // The window of `distinct_nonzero_means_keep_their_places` at q = 0: each
    // moment lies strictly between two integers n and n + 1, and so does its
    // Q62 enclosure, so the words are [n, n + 1]. Rounding the lower end up
    // and the upper end down would give [n + 1, n], reversed.
    let mut fixture = control(12_345 << 20, 1.0 / 32.0);
    fixture.origin[1] = 1 << 60;
    fixture.span = [1 << 24, 1 << 24];
    let identity = fixture.identity();
    check(&identity, 0);
    let ExposureEvidence::Moments(words) = identity.moment_witness(0).unwrap().evidence() else {
        panic!("not moments")
    };
    let exact = exact_moments(&identity);
    // The integer below an exact value strictly inside one unit cell.
    let cell = |value: &Real| {
        let [low, high] = value.ends();
        let below = low.floor();
        assert!(below < low && high < &below + Q::from_integer(1.into()));
        i64::try_from(below.to_integer()).unwrap()
    };
    let found = [
        words.retained_mean(),
        words.omitted_mean(),
        words.cross(),
        words.omitted_square(),
    ];
    for (k, words) in found.iter().enumerate() {
        let n = cell(&exact[k]);
        assert_eq!(*words, [n, n + 1], "moment {k}");
    }
    // The E r words hold zero, so v_hi is E[r^2] rounded up.
    assert!(found[0][0] <= 0 && 0 <= found[0][1]);
    assert_eq!(words.retained_variance_upper(), Some(cell(&exact[4]) + 1));
}

#[test]
fn a_large_retained_second_moment_need_not_fit_a_word() {
    // r = 2 sqrt 2 cos(2 pi x) on a window of 2^-40 turns around x = 0, no
    // omitted slope: E r = 2.83 and v near zero fit at q = 60, where the word
    // limit is 4, while E[r^2] = 8 does not and is no evidence word.
    let mut fixture = control(0, 0.0);
    fixture.direction = [1.0, 0.0];
    fixture.mask = [true, false, false];
    fixture.span = [1 << 24, TURN];
    fixture.origin = [0_u64.wrapping_sub(1 << 23), 0];
    fixture.cells[0].heights = [[[0.0, 2.0], [0.0; 2], [0.0; 2]]; 3];
    let identity = fixture.identity();
    let found = produce(&identity, 60).unwrap();
    assert_eq!(
        [found.omitted_mean, found.cross, found.omitted_square],
        [[0, 0]; 3]
    );
    assert!(found.retained_mean[0] > 2 << 60 && found.retained_variance < 1 << 30);
    check(&identity, 60);
    // At q = 61 the mean itself leaves the range.
    assert_eq!(
        produce(&identity, 61).unwrap_err(),
        ExposureMomentRefusal::Range(ExposureWord::RetainedMean)
    );
}

#[test]
fn nearly_constant_retained_fields_keep_a_small_variance_bound() {
    // A window of 2^-40 turns: r is nearly constant, E[r^2] and (E r)^2
    // nearly cancel, and v_hi stays within the word radii of the exact
    // variance.
    let mut fixture = control(12_345 << 20, 1.0 / 32.0);
    fixture.origin[1] = 1 << 60;
    fixture.span = [1 << 24, 1 << 24];
    fixture.direction = [0.3, 1.0];
    let identity = fixture.identity();
    let found = produce(&identity, 62).unwrap();
    let exact = exact_moments(&identity);
    let variance = exact[4].sub(&exact[0].mul(&exact[0]));
    let [low, _] = variance.ends();
    check(&identity, 62);
    let mean = Real::exact(&dyadic(found.retained_mean[1].into(), 62)).value();
    assert!(mean.abs() > 1e-3, "{mean}");
    assert!(dyadic(found.retained_variance.into(), 62) - low <= dyadic(1, 36));
}

#[test]
fn producer_refusals_are_typed() {
    let fixture = control(1 << 62, 1.0 / 32.0);
    assert_eq!(
        produce(&fixture.identity(), 63).unwrap_err(),
        ExposureMomentRefusal::FractionalBits
    );
    // k0 = 64 scales every product moment by 4096: E[r s] = -64/pi needs
    // 2^67.4 at q = 62 and is refused there, not at 48.
    let mut large = fixture.clone();
    large.k0 = 64.0;
    assert_eq!(
        produce(&large.identity(), 62).unwrap_err(),
        ExposureMomentRefusal::Range(ExposureWord::Cross)
    );
    check(&large.identity(), 48);
    // A time refusal passes through unchanged.
    let mut nan = fixture.clone();
    nan.cells[0].heights[0][2][1] = f64::NAN;
    assert_eq!(
        produce(&nan.identity(), 40).unwrap_err(),
        ExposureMomentRefusal::Height { cell: 0 }
    );
    assert_eq!(
        HorizontalObservationMask::from_bits(0b010).unwrap(),
        fixture.identity().mask
    );
    assert_eq!(exact(1.0_f64.to_bits()), q(1, 1));
}

#[test]
fn each_out_of_range_word_is_named() {
    use ExposureWord::{OmittedMean, RetainedMean, RetainedVariance};
    // A window of 2^-40 turns at y = 1/16 with k0 = 64 and direction y: mode
    // (0, 2) has slope amplitude 8 and E r near -8, refused at q = 62.
    let mut window = control(12_345 << 20, 1.0 / 32.0);
    window.origin[1] = 1 << 60;
    window.span = [1 << 24, 1 << 24];
    window.k0 = 64.0;
    let range = |fixture: &Fixture, q| produce(&fixture.identity(), q).unwrap_err();
    assert_eq!(
        range(&window, 62),
        ExposureMomentRefusal::Range(RetainedMean)
    );
    // Retaining only mode (1, 0), which has no y slope, moves it to E s.
    window.mask = [true, false, false];
    assert_eq!(
        range(&window, 62),
        ExposureMomentRefusal::Range(OmittedMean)
    );
    check(&window.identity(), 52);
    // On the full torus the means and E[r s] vanish, E[s^2] is tiny and
    // E[r^2] = 16 for the retained x slope of mode (1, 0) at amplitude 4.
    let mut torus = control(0, 1e-6);
    torus.span = [TURN, TURN];
    torus.direction = [1.0, 0.0];
    torus.mask = [true, false, false];
    torus.k0 = 64.0;
    for node in &mut torus.cells[0].heights {
        node[0] = [1.0 / 16.0, 0.0];
        node[2] = [1e-6, 0.0];
    }
    // The mean is zero, so v_hi is E[r^2] and leaves the range at q = 62.
    assert_eq!(
        range(&torus, 62),
        ExposureMomentRefusal::Range(RetainedVariance)
    );
    let found = produce(&torus.identity(), 57).unwrap();
    assert!(dyadic(found.retained_variance.into(), 57) >= q(16, 1));
    check(&torus.identity(), 57);
    // Omitting that mode instead moves the energy to E[s^2], refused through
    // the public entry at q = 62 and admitted at 57.
    torus.mask = [false, true, true];
    let omitted = torus.identity();
    assert_eq!(
        omitted.moment_witness(62).unwrap_err(),
        ExposureMomentRefusal::Range(ExposureWord::OmittedSquare)
    );
    assert!(omitted.moment_witness(57).is_ok());
    check(&omitted, 57);
}
