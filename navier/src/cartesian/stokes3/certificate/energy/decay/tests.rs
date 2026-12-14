use super::super::super::bernstein::{
    BERNSTEIN_SCHEMA, BernsteinBounds, BernsteinReferenceData, ControlScale, PhysicalSupport,
};
use super::super::super::tests::{big, doubled_problem, problem, r};
use super::super::ParitySector;
use super::super::basis::canonical;
use super::*;
use crate::cartesian::RationalTurn3;
use num_rational::BigRational;
use proptest::prelude::*;
use std::num::NonZeroU64;

type Q = CertificateRational;

const RADIUS: u32 = 7;
const CELLS: u32 = 4;

fn scale() -> ControlScale {
    ControlScale::new(-8, NonZeroU64::new(25).unwrap()).unwrap()
}

/// `v(t) = U` on `CELLS` cells of `1/20`, with control `g` of the row of the
/// first datum mode multiplied by `factor(g)`; zero supplied bounds, which
/// admission does not compare.
fn reference(factor: impl Fn(usize) -> i64) -> BernsteinReference {
    let problem = problem();
    let support = PhysicalSupport::new(&problem, RADIUS).unwrap();
    let rows = support.frequencies().len();
    let mut datum = vec![[0_i64; 3]; rows];
    let mut first = None;
    for mode in problem.modes() {
        let sine = mode.sine();
        let (rep, sign) = canonical(sine.frequency().map(i64::from)).unwrap();
        let row = support
            .frequencies()
            .iter()
            .position(|f| *f == rep)
            .unwrap();
        first.get_or_insert(row);
        for (slot, v) in datum[row].iter_mut().zip(sine.velocity()) {
            let half = Q::exact(v).half().unwrap();
            *slot = scale()
                .pack(&if sign < 0 { half.negate() } else { half })
                .unwrap();
        }
    }
    let first = first.unwrap();
    let count = BERNSTEIN_DEGREE * CELLS as usize + 1;
    let mut controls = datum.repeat(count);
    for g in 0..count {
        let m = &mut controls[g * rows + first];
        *m = m.map(|x| x * factor(g));
    }
    let zero = BernsteinBounds {
        velocity: Q::zero(),
        derivative: Q::zero(),
        base: Q::zero(),
    };
    let mut data = BernsteinReferenceData {
        schema: BERNSTEIN_SCHEMA.to_owned(),
        problem: problem.id().as_bytes().to_vec(),
        support: RADIUS,
        cells: CELLS,
        width: r(1, 20),
        horizon: r(i128::from(CELLS), 20),
        analytic_radius: r(1, 50),
        scale: scale(),
        modes: support.frequencies().to_vec(),
        controls,
        bounds: vec![zero; CELLS as usize],
        defects: vec![Q::zero(); CELLS as usize],
        digest: [0; 32],
    };
    data.digest = data.record_digest().unwrap();
    BernsteinReference::new(&problem, data).unwrap()
}

fn cutoff(problem: &TerminalProblem3) -> EnergyCutoff {
    EnergyCutoff::new(problem, &r(12, 1)).unwrap()
}

fn frame<'a>(
    problem: &'a TerminalProblem3,
    reference: &'a BernsteinReference,
) -> ReferenceDecay<'a> {
    ReferenceDecay::new(
        problem,
        reference,
        cutoff(problem),
        r(1, 4),
        AnchorNorm::Centre,
    )
    .unwrap()
}

fn anchor(boundary: usize, level: Q, cells: Range<usize>) -> DecayAnchor {
    DecayAnchor {
        boundary,
        level,
        cells,
        cosine: SchurWitness::new(0, Vec::new()),
        sine: SchurWitness::new(0, Vec::new()),
    }
}

/// `floor(sqrt(x))`, exactly.
fn floor_sqrt(x: u128) -> u128 {
    let mut root = 0_u128;
    for bit in (0..64).rev() {
        let candidate = root | (1 << bit);
        if candidate.checked_mul(candidate).is_some_and(|s| s <= x) {
            root = candidate;
        }
    }
    root
}

#[test]
fn the_spread_of_known_controls_is_exact() {
    let w = |x: i128| Enclosure::integer(x).unwrap().upper();
    // `3 |(3, 4, 0)| + 2 |(0, 0, -2)|` at the second control.
    let anchor = [[1, 1, 1], [0, 0, 1]];
    let controls = [[1, 1, 1], [0, 0, 1], [4, 5, 1], [0, 0, -1]];
    let spread = spread(&[w(3), w(2)], &anchor, &controls).unwrap();
    assert_eq!(spread.to_rational().unwrap(), r(19, 1));
    assert_eq!(
        super::spread(&[w(3), w(2)], &anchor, &controls[..2])
            .unwrap()
            .to_rational()
            .unwrap(),
        Q::zero()
    );
}

#[test]
fn a_constant_curve_transfers_nothing() {
    let problem = problem();
    let reference = reference(|_| 1);
    let decay = frame(&problem, &reference);
    for boundary in [0, 2, CELLS as usize] {
        let cells = 0..CELLS as usize;
        assert_eq!(decay.transfer(boundary, cells), Ok(Q::zero()));
    }
    assert_eq!(decay.centre(0), decay.centre(CELLS as usize));
}

/// Doubling the first datum mode from control 7 on: the transfer from `U`
/// is `2 (2^-8/25) q |m|` on the cells past the first, `0` on the first.
#[test]
fn the_transfer_reads_the_moved_controls() {
    let problem = problem();
    let reference = reference(|g| if g >= 7 { 2 } else { 1 });
    let decay = frame(&problem, &reference);
    assert_eq!(decay.transfer(0, 0..1), Ok(Q::zero()));
    let moved = decay.transfer(0, 1..2).unwrap();
    assert_eq!(decay.transfer(0, 0..4).unwrap(), moved);
    // `2 q_1 |v_1/2| = q_1 |v_1|`, the first datum term of `H_0(U)`.
    let datum = EnergyCentre::datum(&problem).unwrap();
    let first = EnergyCentre::new(&problem, datum.rows()[..1].to_vec()).unwrap();
    let exact = big(first.h0_upper());
    let bound = big(&moved);
    assert!(bound >= exact * BigRational::new(999_999.into(), 1_000_000.into()));
    assert!(bound <= big(first.h0_upper()) * BigRational::new(1_000_001.into(), 1_000_000.into()));
    // From the end, where the mode is doubled, the first cell moves.
    assert_eq!(decay.transfer(4, 2..4), Ok(Q::zero()));
    assert_eq!(decay.transfer(4, 0..1).unwrap(), moved);
}

/// Boundary `j < C` reads control `0` of cell `j`, `j = C` control `6` of
/// cell `C - 1`: with control `g` scaled by `g + 1`, each centre carries
/// the factor of the global control `6 j`.
#[test]
fn the_anchor_control_is_the_global_control_six_j() {
    let problem = problem();
    let reference = reference(|g| g as i64 + 1);
    let decay = frame(&problem, &reference);
    let cells = CELLS as usize;
    assert_eq!(
        decay.anchor_control(2),
        Ok(AnchorControl {
            cell: 2,
            control: 0
        })
    );
    assert_eq!(
        decay.anchor_control(cells),
        Ok(AnchorControl {
            cell: cells - 1,
            control: BERNSTEIN_DEGREE
        })
    );
    assert_eq!(
        decay.anchor_control(cells + 1),
        Err(CertificateRefusal::DecayShape)
    );
    let datum = decay.centre(0).unwrap();
    for j in [1, cells] {
        let factor = (BERNSTEIN_DEGREE * j + 1) as i128;
        let centre = decay.centre(j).unwrap();
        let scaled = datum
            .rows()
            .iter()
            .zip(centre.rows())
            .filter(|(a, b)| a.velocity != b.velocity)
            .all(|(a, b)| {
                a.velocity.iter().zip(b.velocity).all(|(x, y)| {
                    big(&Q::exact(y))
                        == big(&Q::exact(*x)) * BigRational::from_integer(factor.into())
                })
            });
        assert!(scaled);
        assert_ne!(centre, datum);
    }
}

/// The centre at the datum boundary is `U`'s rows in the translated frame:
/// each representative `s k_j` carries `s v_j` and phase `s phi_j`.
#[test]
fn the_anchor_centre_at_zero_is_the_datum() {
    let problem = problem();
    let reference = reference(|_| 1);
    let centre = frame(&problem, &reference).centre(0).unwrap();
    assert_eq!(centre.rows().len(), 3);
    for mode in problem.modes() {
        let sine = mode.sine();
        let (rep, sign) = canonical(sine.frequency().map(i64::from)).unwrap();
        let row = centre
            .rows()
            .iter()
            .find(|row| row.frequency == rep)
            .unwrap();
        let velocity = sine
            .velocity()
            .map(|v| ExactRational3::new(sign as i128 * v.numerator(), v.denominator()).unwrap());
        assert_eq!(row.velocity, velocity);
        let phase = sine.phase();
        let expected = if sign < 0 && phase.numerator() != 0 {
            RationalTurn3::new(phase.denominator() - phase.numerator(), phase.denominator())
                .unwrap()
        } else {
            phase
        };
        assert_eq!(row.phase, expected);
    }
}

#[test]
fn shape_capacity_and_coverage_are_refused_in_order() {
    let problem = problem();
    let reference = reference(|_| 1);
    let decay = frame(&problem, &reference);
    let level = r(3, 10);
    let certify = |anchors: &[DecayAnchor]| decay.certify(anchors);
    assert_eq!(certify(&[]), Err(CertificateRefusal::DecayShape));
    for bad in [
        anchor(5, level.clone(), 0..4),
        anchor(0, level.clone(), 2..2),
    ] {
        assert_eq!(certify(&[bad]), Err(CertificateRefusal::DecayShape));
    }
    assert_eq!(
        certify(&[anchor(0, level.clone(), 0..5)]),
        Err(CertificateRefusal::DecayShape)
    );
    assert_eq!(decay.centre(5), Err(CertificateRefusal::DecayShape));
    assert_eq!(decay.transfer(0, 3..5), Err(CertificateRefusal::DecayShape));
    let many = vec![anchor(0, level.clone(), 0..4); DECAY_ANCHORS + 1];
    assert_eq!(certify(&many), Err(CertificateRefusal::Capacity));
    // A gap at cell 1, an overlap at cell 1, a short tiling at cell 3.
    let gap = [
        anchor(0, level.clone(), 0..1),
        anchor(2, level.clone(), 2..4),
    ];
    let overlap = [
        anchor(0, level.clone(), 0..2),
        anchor(1, level.clone(), 1..4),
    ];
    let short = [anchor(0, level.clone(), 0..3)];
    for (anchors, cell) in [(&gap[..], 1), (&overlap[..], 1), (&short[..], 3)] {
        assert_eq!(
            certify(anchors),
            Err(CertificateRefusal::DecayCoverage { cell })
        );
    }
}

#[test]
fn levels_and_transfers_are_refused_before_any_witness() {
    let problem = problem();
    let reference = reference(|g| if g >= 7 { 2 } else { 1 });
    let decay = frame(&problem, &reference);
    let moved = decay.transfer(0, 1..2).unwrap();
    // `a_1 = 1/5 < 1/4`.
    let low = [anchor(0, r(3, 10), 0..1), anchor(1, r(1, 5), 1..4)];
    assert_eq!(
        decay.certify(&low),
        Err(CertificateRefusal::DecayLevel { anchor: 1 })
    );
    // Anchor `U` across the move: `a_0 - Delta/2 < 1/4` for `a_0 = 1/4 + Delta/4`.
    let level = r(1, 4).add(&moved.half().unwrap().half().unwrap()).unwrap();
    let across = [anchor(0, level.clone(), 0..4)];
    assert_eq!(
        decay.certify(&across),
        Err(CertificateRefusal::DecayTransfer { anchor: 0 })
    );
    // Exactly `a_0 - Delta/2 = a` passes the transfer; the empty witness is
    // the first refusal after it.
    let exact = r(1, 4).add(&moved.half().unwrap()).unwrap();
    let tight = [anchor(0, exact.clone(), 0..4)];
    assert_eq!(
        decay.certify(&tight),
        Err(CertificateRefusal::EnergyWitnessShape {
            sector: ParitySector::Cosine
        })
    );
    // `U` on the first cell, the doubled control `12` on the rest.
    let split = [anchor(0, r(3, 10), 0..1), anchor(2, exact.clone(), 1..4)];
    assert_eq!(
        decay.certify(&split),
        Err(CertificateRefusal::EnergyWitnessShape {
            sector: ParitySector::Cosine
        })
    );
}

#[test]
fn the_frame_refuses_its_operands() {
    let problem = problem();
    let reference = reference(|_| 1);
    let new = |problem: &TerminalProblem3, cutoff, rate, norm| {
        ReferenceDecay::new(problem, &reference, cutoff, rate, norm).map(|_| ())
    };
    let other = doubled_problem();
    assert_eq!(
        new(&other, cutoff(&other), r(1, 4), AnchorNorm::Centre),
        Err(CertificateRefusal::ProblemMismatch)
    );
    assert_eq!(
        new(&problem, cutoff(&other), r(1, 4), AnchorNorm::Centre),
        Err(CertificateRefusal::ProblemMismatch)
    );
    for rate in [Q::zero(), r(-1, 4)] {
        assert_eq!(
            new(&problem, cutoff(&problem), rate, AnchorNorm::Centre),
            Err(CertificateRefusal::DecayRate)
        );
    }
    let tiny = Q::new(1, u128::MAX).unwrap();
    let wide = tiny.multiply(&tiny).unwrap().multiply(&tiny).unwrap();
    assert_eq!(
        new(&problem, cutoff(&problem), wide.clone(), AnchorNorm::Centre),
        Err(CertificateRefusal::OperandWidth)
    );
    assert_eq!(
        new(
            &problem,
            cutoff(&problem),
            r(1, 4),
            AnchorNorm::Fixed(Box::new(wide))
        ),
        Err(CertificateRefusal::OperandWidth)
    );
    // A fixed `H*` below `H_0(U) = 3.6245` is refused at assembly.
    let decay = ReferenceDecay::new(
        &problem,
        &reference,
        cutoff(&problem),
        r(1, 4),
        AnchorNorm::Fixed(Box::new(r(18, 5))),
    )
    .unwrap();
    assert_eq!(
        decay.matrices(0, &r(3, 10)).map(|_| ()),
        Err(CertificateRefusal::EnergyCentreNorm)
    );
    let centre = decay.centre(0).unwrap();
    assert_eq!(decay.h_star(&centre), Ok(r(18, 5)));
    let own = frame(&problem, &reference).h_star(&centre).unwrap();
    assert!(own.compare(centre.h0_upper()).unwrap() != Ordering::Less);
    assert!(
        own.subtract(centre.h0_upper())
            .unwrap()
            .compare(&r(1, 1 << 32))
            .unwrap()
            != Ordering::Greater
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    /// For integer weights and controls, `sum_l w_l |b_l(j/64) - a_l|_2` at
    /// every sample is at most the spread: exact integers with
    /// `64^6 B_k(j/64) = C(6, k) j^k (64 - j)^(6 - k)` and a floored root.
    #[test]
    fn the_spread_dominates_sampled_differences(
        weights in proptest::collection::vec(1_i128..1000, 1..5),
        seed in proptest::collection::vec(-(1_i64 << 20)..(1 << 20), 7 * 3 * 4),
        anchor in proptest::collection::vec(-(1_i64 << 20)..(1 << 20), 3 * 4),
    ) {
        let rows = weights.len();
        let w: Vec<_> = weights
            .iter()
            .map(|w| Enclosure::integer(*w).unwrap().upper())
            .collect();
        let controls: Vec<[i64; 3]> = (0..7 * rows)
            .map(|i| std::array::from_fn(|a| seed[(3 * i + a) % seed.len()]))
            .collect();
        let anchor: Vec<[i64; 3]> = (0..rows)
            .map(|i| std::array::from_fn(|a| anchor[3 * i + a]))
            .collect();
        let upper = spread(&w, &anchor, &controls).unwrap().to_rational().unwrap();
        let binomial = [1_i128, 6, 15, 20, 15, 6, 1];
        let total = 1_i128 << 36;
        for j in 0..=64_i128 {
            let mut sample = 0_i128;
            for (row, weight) in weights.iter().enumerate() {
                let mut value = anchor[row].map(|a| -total * i128::from(a));
                for (k, c) in binomial.iter().enumerate() {
                    let basis = c * j.pow(k as u32) * (64 - j).pow(6 - k as u32);
                    for (slot, m) in value.iter_mut().zip(controls[k * rows + row]) {
                        *slot += basis * i128::from(m);
                    }
                }
                let square: u128 = value.iter().map(|x| x.unsigned_abs().pow(2)).sum();
                sample += weight * floor_sqrt(square) as i128;
            }
            let scaled = r(sample, 1 << 36);
            prop_assert!(scaled.compare(&upper).unwrap() != Ordering::Greater);
        }
    }
}
