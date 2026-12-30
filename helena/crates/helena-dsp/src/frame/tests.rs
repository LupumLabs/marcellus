use super::*;

fn nz(n: usize) -> NonZeroUsize {
    NonZeroUsize::new(n).unwrap()
}

#[test]
fn new_rejects_degenerate_window() {
    assert!(matches!(
        FrameSpec::new(nz(1), nz(1)),
        Err(DspError::Validation(_))
    ));
    assert!(FrameSpec::new(nz(2), nz(1)).is_ok());
}

#[test]
fn new_rejects_hop_over_window() {
    assert!(matches!(
        FrameSpec::new(nz(16), nz(17)),
        Err(DspError::HopExceedsWindow {
            window: 16,
            hop: 17
        })
    ));
    // hop == window is accepted (frames abut but a periodic-Hann frame still
    // overlaps its neighbor through the shared boundary tap).
    assert!(FrameSpec::new(nz(16), nz(16)).is_ok());
    assert!(FrameSpec::new(nz(16), nz(15)).is_ok());
}

#[test]
fn from_window_uses_quarter_hop() {
    assert_eq!(FrameSpec::from_window(nz(1024)).unwrap().hop().get(), 256);
    assert_eq!(FrameSpec::from_window(nz(2048)).unwrap().hop().get(), 512);
    // Below four samples the quarter hop floors to the minimum of one.
    assert_eq!(FrameSpec::from_window(nz(2)).unwrap().hop().get(), 1);
}

#[test]
fn bins_is_half_window_plus_one() {
    assert_eq!(FrameSpec::new(nz(16), nz(4)).unwrap().bins(), 9);
    assert_eq!(FrameSpec::new(nz(1024), nz(256)).unwrap().bins(), 513);
}

#[test]
fn boundary_starts_match_source_shape() {
    // Mirrors `helena-eval`'s and `helena-train`'s framing: leading `1-window`,
    // hop-aligned interior, trailing flush.
    let spec = FrameSpec::new(nz(4), nz(2)).unwrap();
    // len 10, window 4, hop 2: interior 0,2,4,6; final flush is 6 (already
    // present), so no extra trailing frame.
    assert_eq!(
        spec.frame_starts(10, FramePolicy::PeriodicHannBoundary),
        vec![-3, 0, 2, 4, 6]
    );
}

#[test]
fn boundary_appends_flush_frame_when_grid_misses_end() {
    let spec = FrameSpec::new(nz(4), nz(3)).unwrap();
    // len 10, window 4, hop 3: interior 0,3,6 (6+4=10 fits); last interior 6 ==
    // len-window 6, so no flush. Use a length where the grid misses the end.
    let spec2 = FrameSpec::new(nz(4), nz(3)).unwrap();
    // len 9, window 4, hop 3: interior 0,3 (3+4=7<=9, next 6 -> 6+4=10>9 stop);
    // last interior 3 != len-window 5, so flush at 5.
    assert_eq!(
        spec2.frame_starts(9, FramePolicy::PeriodicHannBoundary),
        vec![-3, 0, 3, 5]
    );
    let _ = spec;
}

#[test]
fn interior_starts_have_no_boundary_or_flush() {
    let spec = FrameSpec::new(nz(4), nz(3)).unwrap();
    // len 9, window 4, hop 3: only 0 and 3 (fully inside), no leading/flush.
    assert_eq!(spec.frame_starts(9, FramePolicy::Interior), vec![0, 3]);
}

#[test]
fn too_short_signal_yields_no_frames() {
    let spec = FrameSpec::new(nz(8), nz(2)).unwrap();
    assert!(
        spec.frame_starts(4, FramePolicy::PeriodicHannBoundary)
            .is_empty()
    );
    assert!(spec.frame_starts(4, FramePolicy::Interior).is_empty());
    assert_eq!(spec.frame_count(4, FramePolicy::PeriodicHannBoundary), 0);
    assert_eq!(spec.frame_count(4, FramePolicy::Interior), 0);
}

#[test]
fn padded_starts_shift_by_window_minus_one() {
    let spec = FrameSpec::new(nz(4), nz(2)).unwrap();
    let signal = spec.frame_starts(10, FramePolicy::PeriodicHannBoundary);
    let padded = spec.padded_frame_starts(10, FramePolicy::PeriodicHannBoundary);
    // The leading `1-window` maps to padded index 0, every other by `window - 1`.
    assert_eq!(padded[0], 0);
    for (s, p) in signal.iter().zip(&padded) {
        assert_eq!(*p as isize, s + 3);
    }
}

#[test]
fn frame_count_matches_frame_starts_len() {
    for &(window, hop) in &[(4usize, 2usize), (4, 3), (8, 5), (16, 16), (5, 1)] {
        let spec = FrameSpec::new(nz(window), nz(hop)).unwrap();
        for len in 0..64 {
            for policy in [FramePolicy::PeriodicHannBoundary, FramePolicy::Interior] {
                assert_eq!(
                    spec.frame_count(len, policy),
                    spec.frame_starts(len, policy).len(),
                    "window {window} hop {hop} len {len} policy {policy:?}"
                );
            }
        }
    }
}

#[test]
fn serde_round_trips_through_constructor() {
    let spec = FrameSpec::from_window(nz(1024)).unwrap();
    let json = serde_json::to_string(&spec).unwrap();
    let back: FrameSpec = serde_json::from_str(&json).unwrap();
    assert_eq!(spec, back);
}

#[test]
fn serde_rejects_invalid_hop() {
    // window 16, hop 32 fails the same invariant as the constructor.
    let bad = r#"{"window":16,"hop":32}"#;
    assert!(serde_json::from_str::<FrameSpec>(bad).is_err());
}

#[test]
fn serde_rejects_unknown_field() {
    let bad = r#"{"window":16,"hop":4,"extra":1}"#;
    assert!(serde_json::from_str::<FrameSpec>(bad).is_err());
}

// A window in `2..=64` and a hop in `1..=window`, so every generated spec is
// valid by construction.
fn valid_spec() -> impl proptest::strategy::Strategy<Value = FrameSpec> {
    use proptest::prelude::*;
    (2usize..=64).prop_flat_map(|window| {
        (Just(window), 1usize..=window).prop_map(|(window, hop)| {
            FrameSpec::new(nz(window), nz(hop)).expect("generated spec is valid")
        })
    })
}

proptest::proptest! {
    #[test]
    fn count_agrees_with_starts_both_policies(spec in valid_spec(), len in 0usize..256) {
        for policy in [FramePolicy::PeriodicHannBoundary, FramePolicy::Interior] {
            proptest::prop_assert_eq!(
                spec.frame_count(len, policy),
                spec.frame_starts(len, policy).len()
            );
        }
    }

    #[test]
    fn no_interior_start_exceeds_len(spec in valid_spec(), len in 0usize..256) {
        // Interior frames lie fully inside the signal: 0 <= start and
        // start + window <= len for every start.
        let window = spec.window().get() as isize;
        for start in spec.frame_starts(len, FramePolicy::Interior) {
            proptest::prop_assert!(start >= 0);
            proptest::prop_assert!(start + window <= len as isize);
        }
    }

    #[test]
    fn boundary_starts_stay_in_padded_range(spec in valid_spec(), len in 0usize..256) {
        // In padded coordinates every start is a valid slice origin: it is
        // non-negative and its window fits inside the padded signal of length
        // len + (window - 1).
        let window = spec.window().get();
        let padded_len = len + (window - 1);
        for start in spec.padded_frame_starts(len, FramePolicy::PeriodicHannBoundary) {
            proptest::prop_assert!(start + window <= padded_len);
        }
    }

    #[test]
    fn policies_differ_only_at_the_boundaries(spec in valid_spec(), len in 0usize..256) {
        // The boundary policy is the interior policy plus a leading frame and
        // possibly a trailing flush frame: its interior (all but first and any
        // flush) equals the interior policy's starts exactly.
        let interior = spec.frame_starts(len, FramePolicy::Interior);
        let boundary = spec.frame_starts(len, FramePolicy::PeriodicHannBoundary);
        if interior.is_empty() {
            // Too short to host a frame: both are empty.
            proptest::prop_assert!(boundary.is_empty());
        } else {
            let window = spec.window().get() as isize;
            // First boundary frame is the leading `1 - window` boundary frame.
            proptest::prop_assert_eq!(boundary[0], 1 - window);
            // Strip the leading boundary frame; the next `interior.len()` starts
            // are exactly the interior policy's starts.
            proptest::prop_assert_eq!(&boundary[1..1 + interior.len()], &interior[..]);
            // Anything beyond that is at most one flush frame at `len - window`.
            let extra = &boundary[1 + interior.len()..];
            proptest::prop_assert!(extra.len() <= 1);
            if let Some(&flush) = extra.first() {
                proptest::prop_assert_eq!(flush, len as isize - window);
            }
        }
    }
}
