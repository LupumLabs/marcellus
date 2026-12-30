use super::*;
use crate::{
    Axis3, StepBudget, TransverseTransfer,
    case::{Case, grid},
    io::tests::temp_test_dir,
};
use proptest::prelude::*;

const SITES: usize = 27;
const EXACT: Limits = Limits {
    sites: SITES,
    bytes: 104 + 32 * SITES as u64,
};

fn case() -> Case {
    Case::uniform(
        grid([3; 3], [3.0; 3]).unwrap(),
        2.0,
        0.125,
        1.0,
        [0.0, 1.0, 0.0],
    )
    .unwrap()
}

fn bytes(frame: Frame<'_>) -> Vec<u8> {
    let mut out = Vec::new();
    frame.write_to(&mut out).unwrap();
    out
}

fn replace_word(data: &mut [u8], offset: usize, word: u64) {
    data[offset..offset + 8].copy_from_slice(&word.to_le_bytes());
    let (body, tail) = data.split_at_mut(data.len() - 32);
    let mut hash = Sha256::new();
    hash.update(body);
    tail.copy_from_slice(&hash.finalize());
}

#[test]
fn v1_periodic_frame_matches_an_independent_little_endian_fixture() {
    // Model and trailer bytes computed independently with hashlib.sha256.
    let mut frame = b"MHDSTATE\x01\0\0\0\x01\0\0\0".to_vec();
    frame.extend(27_u64.to_le_bytes());
    frame.extend([
        0x6d, 0xd4, 0xe8, 0xb3, 0xfb, 0x0f, 0xd4, 0xf8, 0xc8, 0x66, 0x60, 0x23, 0x5f, 0xc3, 0x87,
        0xf3, 0x22, 0x2a, 0xf7, 0x9d, 0x3b, 0x93, 0x1c, 0x2b, 0x28, 0x8c, 0x4b, 0xe2, 0xc6, 0xe4,
        0x4d, 0x5e,
    ]);
    frame.extend(1.25_f64.to_le_bytes());
    frame.extend(0x0001_0002_0003_0004_u64.to_le_bytes());
    for value in [-0.0_f64, 2.0, -3.0, 0.0] {
        frame.extend(value.to_le_bytes().repeat(27));
    }
    frame.extend([
        0xdf, 0xbe, 0x85, 0x26, 0x67, 0x97, 0xaa, 0x60, 0x5d, 0xba, 0x4b, 0xc0, 0x86, 0x6d, 0xd5,
        0xcc, 0xdb, 0xe0, 0x85, 0x1f, 0x69, 0x7b, 0x60, 0x2b, 0x85, 0xd8, 0x98, 0x75, 0x6e, 0xe2,
        0xf8, 0x96,
    ]);
    let case = case();
    let state = read_periodic(&frame[..], case.model(), EXACT, 0.0).unwrap();
    assert_eq!(state.step(), 0x0001_0002_0003_0004);
    assert_eq!(state.time(), 1.25);
    let expected = case.uniform_state([-0.0, 2.0, -3.0], 1.25).unwrap();
    assert_eq!(state.velocity(), expected.velocity());
    assert_eq!(state.pressure(), expected.pressure());
    assert_eq!(bytes(Frame::periodic(&state)), frame);
}

#[test]
fn known_model_over_either_limit_leaves_the_stream_untouched() {
    let case = case();
    for limits in [
        Limits {
            sites: SITES - 1,
            ..EXACT
        },
        Limits { bytes: 0, ..EXACT },
        Limits {
            bytes: EXACT.bytes - 1,
            ..EXACT
        },
    ] {
        let mut input = io::Cursor::new([0; HEADER]);
        assert!(matches!(
            read_periodic(&mut input, case.model(), limits, 0.0),
            Err(LoadError::Capacity)
        ));
        assert_eq!(input.position(), 0);
    }
}

#[test]
fn periodic_restart_matches_uninterrupted_fields_and_receipts() {
    let case = case();
    let limits = case.limits();
    let init = case
        .state_from_fn(
            |axis, p| match axis {
                Axis3::Z => p[1] - 1.5,
                _ => 0.0,
            },
            0.0,
        )
        .unwrap()
        .velocity()
        .to_vec();
    let model = Arc::new(case.into_model());
    let mut original = model.state(init, 0.0, 0.0).unwrap();
    let dt = 0.015625;
    let budget = || StepBudget::new(100_000_000);
    for _ in 0..3 {
        original.advance(dt, limits, &mut budget()).unwrap();
    }
    let saved = bytes(Frame::periodic(&original));
    assert_eq!(saved.len() as u64, EXACT.bytes);
    assert_eq!(&saved[..16], b"MHDSTATE\x01\0\0\0\x01\0\0\0");
    let mut borrowed = read_periodic(&saved[..], &model, EXACT, 1e-12).unwrap();
    let mut owned = read_owned(&saved[..], Arc::clone(&model), EXACT, 1e-12).unwrap();
    assert_eq!(bytes(Frame::owned(&owned)), saved);
    assert!(
        borrowed
            .advance(dt, limits, &mut StepBudget::new(0))
            .is_err()
    );
    assert_eq!(bytes(Frame::periodic(&borrowed)), saved);
    for step in 4..=6 {
        let induction = [0.0, if step == 5 { -0.25 } else { 1.0 }, 0.0];
        let a = original
            .advance_with_induction(dt, induction, limits, &mut budget())
            .unwrap();
        let b = borrowed
            .advance_with_induction(dt, induction, limits, &mut budget())
            .unwrap();
        let c = owned
            .advance_with_induction(dt, induction, limits, &mut budget())
            .unwrap();
        assert_eq!((a.step(), b.step(), c.step()), (step, step, step));
        assert_eq!(a.energy(), b.energy());
        assert_eq!(a.energy(), c.energy());
        assert_eq!(a.cell_ohmic_heat(), b.cell_ohmic_heat());
        assert_eq!(a.cell_ohmic_heat(), c.cell_ohmic_heat());
        let expected = bytes(Frame::periodic(&original));
        assert_eq!(bytes(Frame::periodic(&borrowed)), expected);
        assert_eq!(bytes(Frame::owned(&owned)), expected);
    }
}

#[test]
fn signed_zero_and_nonzero_pressure_cross_streaming_block_boundaries() {
    let shape = [11, 10, 11];
    let model = Case::uniform(grid(shape, [1.0; 3]).unwrap(), 1.0, 0.125, 1.0, [0.0; 3]).unwrap();
    let n = model.model().grid().cells();
    let state = model.uniform_state([-0.0, 0.0, 0.0], -0.0).unwrap();
    let mut frame = bytes(Frame::periodic(&state));
    replace_word(&mut frame, HEADER + 24 * n, (-0.0_f64).to_bits());
    replace_word(&mut frame, HEADER + 24 * n + 8 * 1025, 3.5_f64.to_bits());
    let limits = Limits {
        sites: n,
        bytes: frame.len() as u64,
    };
    let restored = read_periodic(&frame[..], model.model(), limits, -0.0).unwrap();
    assert_eq!(restored.pressure()[1025], 3.5);
    assert_eq!(restored.time().to_bits(), (-0.0_f64).to_bits());
    assert_eq!(restored.velocity()[0].to_bits(), (-0.0_f64).to_bits());
    let path = temp_test_dir("restart");
    let file = path.join("test.mhd");
    Frame::periodic(&restored).save(&file).unwrap();
    assert_eq!(std::fs::read(file).unwrap(), frame);
}

#[test]
fn every_incomplete_prefix_extra_bytes_and_mismatched_models_are_rejected() {
    let case = case();
    let state = case.uniform_state([0.0; 3], 0.0).unwrap();
    let frame = bytes(Frame::periodic(&state));
    let decode = |input: &[u8]| read_periodic(input, case.model(), EXACT, 0.0);
    for end in 0..frame.len() {
        assert!(decode(&frame[..end]).is_err());
    }
    let mut suffixed = frame.clone();
    suffixed.push(0);
    assert!(matches!(decode(&suffixed[..]), Err(LoadError::Trailing)));
    let mut damaged = frame.clone();
    damaged[HEADER] ^= 1;
    assert!(matches!(decode(&damaged[..]), Err(LoadError::Checksum)));
    for i in [0, 8, 12, 16, 24, 56, 64, HEADER + 1, frame.len() - 1] {
        let mut corrupted = frame.clone();
        corrupted[i] ^= 1;
        assert!(decode(&corrupted[..]).is_err());
    }
    let other = self::case()
        .into_model()
        .with_transverse_transfer(TransverseTransfer::OrientedQuadratic);
    assert!(matches!(
        read_periodic(&frame[..], &other, EXACT, 0.0),
        Err(LoadError::Model)
    ));
    for limits in [
        Limits {
            sites: SITES - 1,
            ..EXACT
        },
        Limits {
            bytes: EXACT.bytes - 1,
            ..EXACT
        },
    ] {
        assert!(matches!(
            read_periodic(&frame[..HEADER], case.model(), limits, 0.0),
            Err(LoadError::Capacity)
        ));
    }
}

#[test]
fn intact_checksum_cannot_admit_bad_physics_or_wrap_a_counter() {
    let case = case();
    let state = case.uniform_state([0.0; 3], 0.0).unwrap();
    let saved = bytes(Frame::periodic(&state));
    let decode = |input: &[u8]| read_periodic(input, case.model(), EXACT, 0.0);
    for offset in [56, HEADER, HEADER + 24 * SITES + 8] {
        let mut bad = saved.clone();
        replace_word(&mut bad, offset, f64::NAN.to_bits());
        assert!(matches!(decode(&bad[..]),Err(LoadError::NonFinite(i)) if i==offset as u64));
    }
    for d in [-1.0, f64::INFINITY, f64::NAN] {
        assert!(matches!(
            read_periodic(&saved[..], case.model(), EXACT, d),
            Err(LoadError::Limit)
        ));
    }
    let mut bad = saved.clone();
    replace_word(&mut bad, HEADER + 24 * SITES, 1.0_f64.to_bits());
    assert!(matches!(decode(&bad[..]), Err(LoadError::Gauge)));
    let mut bad = saved.clone();
    replace_word(&mut bad, HEADER, 1.0_f64.to_bits());
    assert!(matches!(
        decode(&bad[..]),
        Err(LoadError::Periodic(Error::SourceDivergence { .. }))
    ));
    let mut terminal = saved;
    replace_word(&mut terminal, 64, u64::MAX);
    let mut loaded = decode(&terminal[..]).unwrap();
    let mut credits = case.budget().unwrap();
    let before = credits.remaining();
    assert!(loaded.advance(0.01, case.limits(), &mut credits).is_err());
    assert_eq!(credits.remaining(), before);
    assert_eq!(bytes(Frame::periodic(&loaded)), terminal);
}

#[test]
fn owned_buffered_writer_reports_the_sink_failure_before_returning() {
    let case = case();
    let state = case.uniform_state([0.0; 3], 0.0).unwrap();
    let mut sink = [0u8; 1];
    let writer = io::BufWriter::with_capacity(EXACT.bytes as usize + 1, &mut sink[..]);
    let error = Frame::periodic(&state).write_to(writer).unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::WriteZero);
    assert_eq!(sink[0], MAGIC[0]);
}

#[test]
fn impossible_declared_counts_stop_at_the_header_even_with_maximal_limits() {
    let case = case();
    let state = case.uniform_state([0.0; 3], 0.0).unwrap();
    let limits = Limits {
        sites: usize::MAX,
        bytes: u64::MAX,
    };
    for count in [0, u64::MAX] {
        let mut saved = bytes(Frame::periodic(&state));
        saved[16..24].copy_from_slice(&count.to_le_bytes());
        let mut source = io::Cursor::new(saved);
        assert!(matches!(
            read_periodic(&mut source, case.model(), limits, 0.0),
            Err(LoadError::Capacity)
        ));
        assert_eq!(source.position(), HEADER as u64);
    }
}

#[test]
fn short_reads_finish_only_at_clean_eof_and_short_writes_propagate() {
    struct Source<'a> {
        bytes: &'a [u8],
        interrupt: bool,
        fail_at_eof: bool,
    }
    impl Read for Source<'_> {
        fn read(&mut self, dst: &mut [u8]) -> io::Result<usize> {
            if self.bytes.is_empty() {
                if std::mem::take(&mut self.interrupt) {
                    return Err(io::ErrorKind::Interrupted.into());
                }
                if self.fail_at_eof {
                    return Err(io::ErrorKind::TimedOut.into());
                }
            }
            let n = dst.len().min(7);
            self.bytes.read(&mut dst[..n])
        }
    }
    let case = case();
    let state = case.uniform_state([0.5; 3], 1.0).unwrap();
    let saved = bytes(Frame::periodic(&state));
    let decode = |fail_at_eof| {
        let source = Source {
            bytes: &saved,
            interrupt: true,
            fail_at_eof,
        };
        read_periodic(source, case.model(), EXACT, 0.0)
    };
    assert_eq!(bytes(Frame::periodic(&decode(false).unwrap())), saved);
    assert!(matches!(decode(true), Err(LoadError::Read(e)) if e.kind() == io::ErrorKind::TimedOut));
    for n in [0, HEADER, saved.len() - 1] {
        let mut prefix = vec![0; n];
        let err = Frame::periodic(&state)
            .write_to(&mut prefix[..])
            .unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::WriteZero);
        assert_eq!(prefix, saved[..n]);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn arbitrary_finite_uniform_velocities_round_trip(x in any::<u64>(),y in any::<u64>(),z in any::<u64>()) {
        let velocity = [x,y,z].map(f64::from_bits);
        prop_assume!(velocity.iter().all(|v|v.is_finite()));
        let case = case();
        let state = case.uniform_state(velocity,0.0).unwrap();
        let frame = bytes(Frame::periodic(&state));
        let restored = read_periodic(&frame[..],case.model(),EXACT,0.0).unwrap();
        prop_assert_eq!(bytes(Frame::periodic(&restored)),frame);
    }

    #[test]
    fn rechecksummed_words_either_fail_or_preserve_the_admitted_bytes(
        i in 7..(9 + 4 * SITES), word in any::<u64>(),
    ) {
        let case = case();
        let mut frame = bytes(Frame::periodic(&case.uniform_state([0.0; 3],0.0).unwrap()));
        replace_word(&mut frame, 8 * i, word);
        let result = read_periodic(&frame[..], case.model(), EXACT, 0.0);
        if let Ok(state) = result {
            prop_assert_eq!(bytes(Frame::periodic(&state)), frame);
            prop_assert!(state.time().is_finite() && state.time() >= 0.0);
            prop_assert!(state.pressure()[0] == 0.0 && state.pressure().iter().all(|v| v.is_finite()));
            prop_assert!(state.velocity().iter().all(|v| v.is_finite()));
            prop_assert_eq!(state.divergence(), 0.0);
        }
    }

    #[test]
    fn arbitrary_corruption_is_rejected(position in 0..EXACT.bytes as usize, mask in 1u8..=255) {
        let case=case();
        let mut frame=bytes(Frame::periodic(&case.uniform_state([1.0;3],2.5).unwrap()));
        frame[position]^=mask;
        prop_assert!(read_periodic(&frame[..],case.model(),EXACT,1.0).is_err());
    }
}

mod hall;
