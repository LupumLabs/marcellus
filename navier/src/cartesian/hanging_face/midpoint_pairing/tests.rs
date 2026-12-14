use super::{
    HangingFaceNormal, HangingFaceObservationWidth, HangingFacePairingInterval,
    HangingFaceSymmetricWitness,
};

// Exact profile conversion and directed endpoints for uniform1_b24.json.
const SOLVER_WITNESS: HangingFaceSymmetricWitness = HangingFaceSymmetricWitness {
    potential_bubble: 3,
    stream_y: 16,
    stream_xxy: -12_884_901_888,
    stream_yyy: 4_294_967_292,
};

#[test]
fn solver_midpoint_encloses_both_orientations_at_each_width() {
    use HangingFaceNormal::{CoarseToFine, FineToCoarse};
    use HangingFaceObservationWidth::{
        Eighth, Half, Quarter, Sixteenth, SixtyFourth, ThirtySecond,
    };

    for (width, lower) in [
        (Half, 17_592_186_021_958),
        (Quarter, 4_398_046_505_398),
        (Eighth, 1_099_511_626_343),
        (Sixteenth, 274_877_906_585),
        (ThirtySecond, 68_719_476_646),
        (SixtyFourth, 17_179_869_161),
    ] {
        let upper = lower + 1;
        let forward = HangingFacePairingInterval::new(lower, upper).unwrap();
        let reversed = HangingFacePairingInterval::new(-upper, -lower).unwrap();
        assert!(SOLVER_WITNESS.check_midpoint_pairing(width, CoarseToFine, forward));
        assert!(SOLVER_WITNESS.check_midpoint_pairing(width, FineToCoarse, reversed));
        assert!(!SOLVER_WITNESS.check_midpoint_pairing(width, CoarseToFine, reversed));
        for word in [lower, upper] {
            let singleton = HangingFacePairingInterval::new(word, word).unwrap();
            assert!(!SOLVER_WITNESS.check_midpoint_pairing(width, CoarseToFine, singleton));
        }
    }
}

#[test]
fn pairing_checks_inclusive_zero_and_refuses_disordered_words() {
    use HangingFaceNormal::{CoarseToFine, FineToCoarse};
    use HangingFaceObservationWidth::Half;

    let witness = HangingFaceSymmetricWitness {
        potential_bubble: 0,
        stream_y: i64::MIN,
        stream_xxy: 12_884_901_888,
        stream_yyy: -4_294_967_296,
    };
    let zero = HangingFacePairingInterval::new(0, 0).unwrap();
    assert!(witness.check_midpoint_pairing(Half, CoarseToFine, zero));
    assert!(witness.check_midpoint_pairing(Half, FineToCoarse, zero));
    assert!(HangingFacePairingInterval::new(1, 0).is_none());
}

#[test]
fn pairing_widens_before_arithmetic_on_extreme_words() {
    use HangingFaceNormal::{CoarseToFine, FineToCoarse};
    use HangingFaceObservationWidth::SixtyFourth;

    let full = HangingFacePairingInterval::new(i64::MIN, i64::MAX).unwrap();
    let witness = HangingFaceSymmetricWitness {
        potential_bubble: i64::MIN,
        stream_y: 0,
        stream_xxy: i64::MAX,
        stream_yyy: i64::MIN,
    };
    assert!(SOLVER_WITNESS.check_midpoint_pairing(SixtyFourth, CoarseToFine, full));
    assert!(!witness.check_midpoint_pairing(SixtyFourth, CoarseToFine, full));
    assert!(!witness.check_midpoint_pairing(SixtyFourth, FineToCoarse, full));
}
