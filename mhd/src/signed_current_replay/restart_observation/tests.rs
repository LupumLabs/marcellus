use super::{Fixture, ReplayError, Verdict, kernel, shared_record};
use std::num::NonZeroU16;

fn fixture(scale: u16, noise_numerator: u32) -> Fixture {
    Fixture::new(NonZeroU16::new(scale).unwrap(), noise_numerator).unwrap()
}

#[test]
fn exact_midpoint_certifies_physical_hull_and_leaves_psd_open() {
    let fixture = fixture(1, 0);
    assert_eq!(fixture.heat_denominator(), 64);
    let query = fixture.query(4, 4);
    let (physical, psd) = query.bounds();

    assert_eq!(physical.query(), query);
    assert_eq!(psd.query(), query);
    assert_eq!(physical.numerators(), (0, 8));
    assert_eq!(psd.numerators(), (0, 9));
    assert_eq!(physical.verdict(), Verdict::Certified);
    assert_eq!(psd.verdict(), Verdict::Unresolved);

    let tighter = fixture.query(4, 3);
    assert_eq!(tighter.bounds().0.verdict(), Verdict::Unresolved);
    for (mantissas, heat) in [([1, 1, 1], 0), ([1, 1, -1], 8), ([-1, -1, 1], 8)] {
        let witness = query.replay_signed(mantissas).unwrap();
        assert_eq!(witness.query(), query);
        assert_eq!(witness.mantissas(), mantissas);
        assert_eq!(witness.heat_numerator(), heat);
        assert!(!witness.refutes());
        assert!(tighter.replay_signed(mantissas).unwrap().refutes());
    }
}

#[test]
fn positive_noise_replays_the_thirteen_twelfths_corners() {
    let fixture = fixture(12, 25);
    assert_eq!(fixture.scale().get(), 12);
    assert_eq!(fixture.noise_numerator(), 25);
    assert_eq!(fixture.heat_denominator(), 9_216);

    let query = fixture.query(676, 676);
    assert_eq!(query.fixture(), fixture);
    assert_eq!(query.candidate_numerator(), 676);
    assert_eq!(query.tolerance_numerator(), 676);
    let (physical, psd) = query.bounds();
    assert_eq!(physical.numerators(), (0, 1_352));
    assert_eq!(psd.numerators(), (0, 1_521));
    assert_eq!(physical.verdict(), Verdict::Certified);
    assert_eq!(psd.verdict(), Verdict::Unresolved);

    let equal = query.replay_signed([-13, -13, -13]).unwrap();
    let mixed = query.replay_signed([13, 13, -13]).unwrap();
    assert_eq!(equal.heat_numerator(), 0);
    assert_eq!(mixed.heat_numerator(), 1_352);
    assert!(!equal.refutes());
    assert!(!mixed.refutes());
    assert!(
        fixture
            .query(676, 675)
            .replay_signed([13, 13, -13])
            .unwrap()
            .refutes()
    );
}

#[test]
fn signed_witness_requires_the_entire_closed_meter_record() {
    let query = fixture(12, 25).query(0, 0);
    for (mantissas, coordinate, mantissa) in [
        ([10, 13, -13], 0, 10),
        ([13, 0, -13], 1, 0),
        ([13, -13, -14], 2, -14),
    ] {
        assert_eq!(
            query.replay_signed(mantissas),
            Err(ReplayError::IncompatibleMeter {
                coordinate,
                mantissa,
            })
        );
    }

    // The squared magnitudes are exactly at the lower meter edge 5² − 9.
    let lower = fixture(5, 9).query(0, 0);
    assert_eq!(
        lower.replay_signed([-4, -4, -4]).unwrap().heat_numerator(),
        0
    );
    assert!(!lower.replay_signed([4, 4, 4]).unwrap().refutes());
}

#[test]
fn closed_contact_is_unresolved_and_strict_separation_is_outside() {
    let fixture = fixture(1, 0);
    for (candidate, tolerance, verdict) in [
        (-4, 4, Verdict::Unresolved),
        (12, 4, Verdict::Unresolved),
        (-5, 4, Verdict::DefinitelyOutside),
        (13, 4, Verdict::DefinitelyOutside),
    ] {
        assert_eq!(
            fixture.query(candidate, tolerance).bounds().0.verdict(),
            verdict
        );
    }

    let query = fixture.query(0, 0);
    assert_eq!(query.bounds().0.verdict(), Verdict::Unresolved);
    assert!(!query.replay_signed([1, 1, 1]).unwrap().refutes());
    assert!(query.replay_signed([1, 1, -1]).unwrap().refutes());
}

#[test]
fn maximum_scale_and_noise_keep_full_integer_precision() {
    let scale = NonZeroU16::new(u16::MAX).unwrap();
    let scale_squared = 4_294_836_225;
    for numerator in [scale_squared, u32::MAX] {
        assert_eq!(
            Fixture::new(scale, numerator),
            Err(ReplayError::NoiseOutOfRange {
                numerator,
                denominator: u64::from(scale_squared),
            })
        );
    }

    let fixture = Fixture::new(scale, scale_squared - 1).unwrap();
    assert_eq!(fixture.heat_denominator(), 274_869_518_400);
    let query = fixture.query(i64::MIN, u64::MAX);
    let (physical, psd) = query.bounds();
    assert_eq!(physical.numerators(), (0, 68_717_379_592));
    assert_eq!(psd.numerators(), (0, 77_307_052_041));
    assert_eq!(physical.verdict(), Verdict::Certified);
    let witness = query.replay_signed([i16::MIN, i16::MAX, i16::MIN]).unwrap();
    assert_eq!(witness.heat_numerator(), 8_589_672_450);
    assert!(!witness.refutes());
}

#[test]
fn interval_kernel_handles_extreme_signed_candidates_and_unsigned_tolerances() {
    assert_eq!(
        kernel::interval_verdict(i64::MIN, i64::MAX, i64::MIN, u64::MAX),
        Verdict::Certified
    );
    assert_eq!(
        kernel::interval_verdict(i64::MIN, i64::MAX, i64::MAX, u64::MAX - 1),
        Verdict::Unresolved
    );
    assert_eq!(
        kernel::interval_verdict(i64::MIN, i64::MIN, i64::MAX, u64::MAX - 1),
        Verdict::DefinitelyOutside
    );
}

#[test]
fn shared_endpoint_record_distinguishes_joint_and_marginal_overlap() {
    // A tick is 1/24, with quarter increments and endpoint radii 1/12 and 1/8.
    assert!(shared_record([6, 0], [0, 0], 2));
    assert!(shared_record([0, 6], [0, 0], 2));
    assert!(!shared_record([6, 6], [0, 0], 2));
    assert!(shared_record([6, 6], [0, 0], 3));
    assert!(shared_record([0, 0], [6, 6], 3));
    assert!(shared_record([6, -6], [0, 0], 2));
    assert!(shared_record([-6, 6], [0, 0], 2));
    assert!(!shared_record([6, -6], [0, 0], 1));
    assert!(shared_record([-6, 6], [-6, 6], 0));
    assert!(!shared_record([-6, 6], [-6, 5], 0));
}

#[test]
fn shared_endpoint_record_widens_each_difference_and_the_radius() {
    let p = [i32::MAX, i32::MAX];
    let q = [i32::MIN, i32::MIN];
    assert!(!shared_record(p, q, 2_147_483_647));
    assert!(shared_record(p, q, 2_147_483_648));
    assert!(shared_record(q, p, u32::MAX));

    let p = [i32::MAX, i32::MIN];
    let q = [i32::MIN, i32::MAX];
    assert!(!shared_record(p, q, 1_073_741_823));
    assert!(shared_record(p, q, 1_073_741_824));
}
