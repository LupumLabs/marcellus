use super::{bytes, replace_word};
use crate::{
    hall_ct::{
        HallCtBudget, HallCtControl, HallCtError, HallCtGridLimits, HallCtLimits, HallCtModel,
        HallCtState, HallCtWorkspace,
        certify::{BranchCertifyConfig, CertifyError, LiveBranchStep, certify_midpoint_branch},
        coupled::{
            CoupledHallError, CoupledHallLimits, CoupledHallModel, CoupledHallSpec,
            CoupledHallState, CoupledHallWorkspace,
        },
    },
    io::checkpoint::{CoupledBounds, Frame, HEADER, Limits, LoadError, read_coupled, read_hall},
};
use proptest::prelude::*;
use std::{num::NonZeroU32, sync::Arc};

const GRID: HallCtGridLimits = HallCtGridLimits { max_sites: 4 };
const HALL: Limits = Limits::new(4, 104 + 4 * 24);
const BOTH: Limits = Limits::new(4, 104 + 4 * 56);
const BOUNDS: CoupledBounds = CoupledBounds {
    velocity_divergence: 1e-12,
    magnetic_divergence: 1e-12,
    mean_pressure: 1e-12,
};
const DT: f64 = 1.0 / 64.0;

fn coupled(guide: [f64; 3], eta: f64) -> Arc<CoupledHallModel> {
    CoupledHallSpec::uniform([4, 1, 1], [1.0; 3], guide, 1.0, 1.0, 0.125, 0.25, eta, GRID)
        .unwrap()
        .build(GRID)
        .unwrap()
}

fn hall() -> Arc<HallCtModel> {
    Arc::clone(coupled([1.0, 1.0, 0.0], 0.0).induction())
}

fn flux() -> Vec<[f64; 3]> {
    vec![
        [1.0, 1.125, -0.0],
        [1.0, 1.0, 0.125],
        [1.0, 0.875, 0.0],
        [1.0, 1.0, -0.125],
    ]
}

fn initial(model: Arc<CoupledHallModel>) -> CoupledHallState {
    CoupledHallState::new(model, vec![[0.0, 0.125, 0.25]; 4], flux(), -0.5, 0.0, 0.0).unwrap()
}

#[test]
fn v1_hall_and_coupled_frames_match_independent_little_endian_fixtures() {
    // Model and trailer bytes computed with Python struct.pack and hashlib.sha256.
    let model = coupled([1.0, 1.0, 0.0], 0.125);
    let step = 0x0001_0002_0003_0004_u64;
    let velocity = [
        [-0.0_f64, 1.0, -2.0],
        [-0.0, 3.0, -4.0],
        [-0.0, 5.0, -6.0],
        [-0.0, 7.0, -8.0],
    ];
    let pressure = [1.0_f64, -1.0, -2.0, 2.0];
    let magnetic = flux();
    let mut hall = b"MHDSTATE\x01\0\0\0\x02\0\0\0".to_vec();
    let mut both = b"MHDSTATE\x01\0\0\0\x03\0\0\0".to_vec();
    hall.extend(4_u64.to_le_bytes());
    both.extend(4_u64.to_le_bytes());
    hall.extend([
        0xe3, 0xe3, 0x18, 0x1f, 0xd3, 0x5a, 0x8a, 0x7e, 0x20, 0x7c, 0x42, 0x46, 0xde, 0x47, 0xff,
        0x77, 0xc3, 0x2c, 0x96, 0xc9, 0xed, 0xec, 0x18, 0x9d, 0xb5, 0x5b, 0xb2, 0xa7, 0x1c, 0xeb,
        0xdb, 0x94,
    ]);
    both.extend([
        0x21, 0x1b, 0xd9, 0x0c, 0x51, 0xca, 0x56, 0x21, 0x88, 0x1e, 0x04, 0xc9, 0xed, 0x02, 0x83,
        0x97, 0x61, 0x97, 0xc0, 0xdb, 0x77, 0x56, 0x52, 0x74, 0x39, 0xec, 0xfb, 0x8b, 0x40, 0x78,
        0x16, 0xa9,
    ]);
    for data in [&mut hall, &mut both] {
        data.extend((-0.5_f64).to_le_bytes());
        data.extend(step.to_le_bytes());
    }
    both.extend(velocity.into_iter().flatten().flat_map(f64::to_le_bytes));
    for row in &magnetic {
        for x in row {
            hall.extend(x.to_le_bytes());
            both.extend(x.to_le_bytes());
        }
    }
    both.extend(pressure.into_iter().flat_map(f64::to_le_bytes));
    hall.extend([
        0x63, 0xa3, 0xf3, 0xe6, 0x7d, 0x16, 0x5b, 0x7a, 0xee, 0x75, 0xfb, 0x81, 0x42, 0xad, 0x0c,
        0x68, 0x0d, 0x18, 0x1b, 0xcb, 0x0e, 0xe3, 0x43, 0x1a, 0x49, 0xf5, 0xfe, 0x53, 0x28, 0x0f,
        0x14, 0xa4,
    ]);
    both.extend([
        0x23, 0x70, 0x9f, 0x08, 0x7c, 0xe3, 0xe4, 0x5a, 0xe8, 0x3d, 0x9f, 0xa5, 0xcf, 0xb4, 0x08,
        0x7e, 0xb6, 0x3f, 0x39, 0x0d, 0xfb, 0x6a, 0xc8, 0xa4, 0xf5, 0xb7, 0x53, 0x64, 0xf2, 0x47,
        0x73, 0xcd,
    ]);

    let single = read_hall(&hall[..], Arc::clone(model.induction()), HALL, 0.0).unwrap();
    assert_eq!(single.step(), step);
    assert_eq!(single.time(), -0.5);
    assert_eq!(single.flux(), magnetic);
    assert_eq!(bytes(Frame::hall(&single)), hall);
    let pair = read_coupled(&both[..], model, BOTH, BOUNDS).unwrap();
    assert_eq!(pair.step(), step);
    assert_eq!(pair.time(), -0.5);
    assert_eq!(pair.velocity(), velocity);
    assert_eq!(pair.flux(), magnetic);
    assert_eq!(pair.pressure(), pressure);
    assert_eq!(bytes(Frame::coupled(&pair)), both);
}

#[test]
fn hall_restart_preserves_the_next_forced_step_but_cannot_certify_the_previous_one() {
    let model = hall();
    let mut state = HallCtState::new(Arc::clone(&model), flux(), -0.5, 0.0).unwrap();
    let mut ws = HallCtWorkspace::for_model(&model).unwrap();
    let mut budget = HallCtBudget::new(1_000_000);
    let limits = HallCtLimits {
        max_iterations: NonZeroU32::new(32).unwrap(),
        faraday_residual: 1e-13,
        divergence: 1e-13,
        energy_balance: 1e-12,
        relaxation: 1.0,
    };
    state
        .advance(DT, HallCtControl::default(), limits, &mut ws, &mut budget)
        .unwrap();
    let mut midpoint = [[0.0; 3]; 4];
    assert!(ws.write_midpoint_flux(&mut midpoint).unwrap());
    let saved = bytes(Frame::hall(&state));
    assert_eq!(saved.len() as u64, HALL.bytes);
    assert_eq!(&saved[12..16], &2u32.to_le_bytes());
    let mut resumed = read_hall(&saved[..], Arc::clone(&model), HALL, 1e-13).unwrap();
    assert_eq!(bytes(Frame::hall(&resumed)), saved);
    assert_eq!(resumed.divergence(), state.divergence());
    let config =
        BranchCertifyConfig::from_exact_f64(DT, NonZeroU32::new(4).unwrap(), limits).unwrap();
    let before = budget.remaining();
    assert!(matches!(
        certify_midpoint_branch(
            LiveBranchStep {
                live_state: &resumed,
                solved_midpoint: &midpoint
            },
            config,
            &mut ws,
            &mut budget
        ),
        Err(CertifyError::UncommittedStep)
    ));
    assert_eq!(budget.remaining(), before);
    let mut fresh = HallCtWorkspace::for_model(&model).unwrap();
    let mut forcing = [[0.0; 3]; 4];
    forcing[0][1] = 0.0625;
    for step in 2..=4 {
        let drive = HallCtControl {
            external_emf: (step == 3).then_some(&forcing),
        };
        let original = state
            .advance(DT, drive, limits, &mut ws, &mut budget)
            .unwrap();
        let replay = resumed
            .advance(DT, drive, limits, &mut fresh, &mut budget)
            .unwrap();
        assert_eq!(replay.step(), step);
        assert_eq!(replay, original);
        assert_eq!(bytes(Frame::hall(&resumed)), bytes(Frame::hall(&state)));
    }
}

#[test]
fn coupled_restart_retains_pressure_and_reproduces_the_dissipative_trajectory() {
    let model = coupled([1.0, 1.0, 0.0], 0.0625);
    let mut state = initial(Arc::clone(&model));
    let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
    let mut budget = HallCtBudget::new(10_000_000);
    let limits = CoupledHallLimits {
        max_iterations: NonZeroU32::new(32).unwrap(),
        velocity_residual: 1e-12,
        magnetic_residual: 1e-12,
        velocity_divergence: BOUNDS.velocity_divergence,
        magnetic_divergence: BOUNDS.magnetic_divergence,
        energy_balance: 1e-12,
        relaxation: 1.0,
    };
    let first = state.advance(DT, limits, &mut ws, &mut budget).unwrap();
    assert!(first.energy().viscous_dissipation() > 0.0);
    assert!(state.pressure().iter().any(|&p| p != 0.0));
    let saved = bytes(Frame::coupled(&state));
    assert_eq!(saved.len() as u64, BOTH.bytes);
    assert_eq!(&saved[12..16], &3u32.to_le_bytes());
    let mut resumed = read_coupled(&saved[..], Arc::clone(&model), BOTH, BOUNDS).unwrap();
    assert_eq!(bytes(Frame::coupled(&resumed)), saved);
    assert_eq!(resumed.velocity_divergence(), state.velocity_divergence());
    assert_eq!(resumed.magnetic_divergence(), state.magnetic_divergence());
    let mut fresh = CoupledHallWorkspace::for_model(&model).unwrap();
    for step in 2..=4 {
        let original = state.advance(DT, limits, &mut ws, &mut budget).unwrap();
        let replay = resumed
            .advance(DT, limits, &mut fresh, &mut budget)
            .unwrap();
        assert_eq!(replay.step(), step);
        assert_eq!(replay, original);
        assert_eq!(
            bytes(Frame::coupled(&resumed)),
            bytes(Frame::coupled(&state))
        );
    }
}

#[test]
fn solver_identity_model_and_both_divergences_are_checked_before_resume() {
    let model = coupled([1.0, 1.0, 0.0], 0.0);
    let saved = bytes(Frame::coupled(&initial(Arc::clone(&model))));
    assert!(matches!(
        read_hall(&saved[..], hall(), BOTH, 0.0),
        Err(LoadError::Solver(3))
    ));
    let other = coupled([1.0, 0.0, 0.0], 0.0);
    assert!(matches!(
        read_coupled(&saved[..], other, BOTH, BOUNDS),
        Err(LoadError::Model)
    ));
    let small = Limits {
        bytes: BOTH.bytes - 1,
        ..BOTH
    };
    assert!(matches!(
        read_coupled(&saved[..HEADER], Arc::clone(&model), small, BOUNDS),
        Err(LoadError::Capacity)
    ));
    for offset in [HEADER, HEADER + 4 * 24] {
        let mut bad = saved.clone();
        replace_word(&mut bad, offset, 0.25_f64.to_bits());
        assert!(matches!(
            read_coupled(&bad[..], Arc::clone(&model), BOTH, BOUNDS),
            Err(LoadError::Coupled(
                CoupledHallError::DivergenceExceeded { .. }
            ))
        ));
    }
    let mut bad = bytes(Frame::hall(
        &HallCtState::new(hall(), flux(), 0.0, 0.0).unwrap(),
    ));
    replace_word(&mut bad, HEADER, 0.25_f64.to_bits());
    assert!(matches!(
        read_hall(&bad[..], hall(), HALL, 0.0),
        Err(LoadError::Hall(HallCtError::DivergenceExceeded { .. }))
    ));
    assert!(matches!(
        read_hall(
            &bad[..],
            Arc::clone(coupled([1.0; 3], 1.0).induction()),
            HALL,
            1.0
        ),
        Err(LoadError::Model)
    ));
    for bounds in [
        CoupledBounds {
            mean_pressure: -f64::from_bits(1),
            ..BOUNDS
        },
        CoupledBounds {
            velocity_divergence: f64::NAN,
            ..BOUNDS
        },
        CoupledBounds {
            magnetic_divergence: f64::INFINITY,
            ..BOUNDS
        },
    ] {
        assert!(matches!(
            read_coupled(&[][..], Arc::clone(&model), BOTH, bounds),
            Err(LoadError::Limit)
        ));
    }
}

#[test]
fn coupled_bounds_recheck_edits_before_reading() {
    let mut bounds = CoupledBounds::new(-0.0, f64::from_bits(1), f64::MAX).unwrap();
    for invalid in [-f64::from_bits(1), f64::INFINITY, f64::NAN] {
        assert!(matches!(
            CoupledBounds::new(0.0, invalid, 0.0),
            Err(LoadError::Limit)
        ));
        bounds.magnetic_divergence = invalid;
        assert!(matches!(
            read_coupled(&[][..], coupled([0.0; 3], 0.0), BOTH, bounds),
            Err(LoadError::Limit)
        ));
    }
}

#[test]
fn rechecksummed_hall_corpus_preserves_every_admitted_word() {
    let model = coupled([1.0, 1.0, 0.0], 0.0);
    let magnetic = model.induction();
    let state = HallCtState::new(Arc::clone(magnetic), flux(), -0.5, 0.0).unwrap();
    let frames = [
        bytes(Frame::hall(&state)),
        bytes(Frame::coupled(&initial(Arc::clone(&model)))),
    ];
    for (index, saved) in frames.iter().enumerate() {
        for offset in (56..saved.len() - 32).step_by(8) {
            for word in [
                0,
                1,
                (-0.0_f64).to_bits(),
                f64::MAX.to_bits(),
                f64::INFINITY.to_bits(),
                u64::MAX,
            ] {
                let mut data = saved.clone();
                replace_word(&mut data, offset, word);
                let loaded = if index == 0 {
                    read_hall(&data[..], Arc::clone(magnetic), HALL, 0.0)
                        .map(|s| bytes(Frame::hall(&s)))
                } else {
                    read_coupled(&data[..], Arc::clone(&model), BOTH, BOUNDS)
                        .map(|s| bytes(Frame::coupled(&s)))
                };
                // Only the step counter accepts all bit patterns.
                if offset == 64 {
                    assert_eq!(loaded.unwrap(), data);
                } else if !f64::from_bits(word).is_finite() {
                    assert!(matches!(loaded, Err(LoadError::NonFinite(i)) if i == offset as u64));
                } else if let Ok(frame) = loaded {
                    assert_eq!(frame, data);
                }
            }
        }
    }
}

fn with_pressure(model: &Arc<CoupledHallModel>, pressure: [f64; 4]) -> Vec<u8> {
    let mut saved = bytes(Frame::coupled(&initial(Arc::clone(model))));
    for (i, p) in pressure.into_iter().enumerate() {
        replace_word(&mut saved, HEADER + 4 * 48 + 8 * i, p.to_bits());
    }
    saved
}

#[test]
fn exact_mean_detects_one_subnormal_despite_large_cancellation() {
    let model = coupled([1.0; 3], 0.0);
    let check = |frame: &[u8], mean_pressure| {
        read_coupled(
            frame,
            Arc::clone(&model),
            BOTH,
            CoupledBounds {
                mean_pressure,
                ..BOUNDS
            },
        )
    };
    let tiny = f64::from_bits(1);
    let frame = with_pressure(&model, [f64::MAX, -tiny, -f64::MAX, -0.0]);
    assert!(matches!(check(&frame, -0.0), Err(LoadError::MeanPressure)));
    let frame = with_pressure(&model, [f64::MAX, tiny * 4.0, -f64::MAX, -0.0]);
    assert_eq!(bytes(Frame::coupled(&check(&frame, tiny).unwrap())), frame);
    let frame = with_pressure(&model, [f64::MAX, f64::MAX, -f64::MAX, -f64::MAX]);
    assert_eq!(bytes(Frame::coupled(&check(&frame, 0.0).unwrap())), frame);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn mean_admission_matches_the_rational_word_oracle(raw in any::<[u64;4]>(), cap in 0..=f64::MAX.to_bits()) {
        use num_rational::BigRational as Q;

        let model = coupled([1.0; 3], 0.0);
        let p = raw.map(f64::from_bits);
        prop_assume!(p.iter().all(|x| x.is_finite()));
        let frame = with_pressure(&model, p);
        let mean_pressure = f64::from_bits(cap);
        let result = read_coupled(&frame[..], model, BOTH, CoupledBounds {mean_pressure, ..BOUNDS});
        let sum: Q = p.into_iter().map(|v| Q::from_float(v).unwrap()).sum();
        let limit = Q::from_float(mean_pressure).unwrap() * Q::from_integer(4.into());
        if sum <= limit && sum >= -limit {
            prop_assert_eq!(bytes(Frame::coupled(&result.unwrap())), frame);
        } else {
            prop_assert!(matches!(result, Err(LoadError::MeanPressure)));
        }
    }
}
