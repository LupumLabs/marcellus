use super::*;
use crate::{
    certs::hall::resistance::hat_moments,
    hall_ct::{CancelToken, HallCtGridLimits, HallCtSpec},
};
use proptest::prelude::*;
use std::num::NonZeroU32;

fn reference() -> WaveReference {
    WaveReference {
        guide: 1.0,
        resistance_unit: 1.0,
        coefficient_floor: 1.0,
        energy_norm: 3.0,
        graph: WaveGraph::Corrected,
    }
}

fn state(n: usize, copies: usize, flux: Vec<[f64; 3]>) -> HallCtState {
    let cap = HallCtGridLimits {
        max_sites: flux.len(),
    };
    let model = HallCtSpec::uniform([n, copies, 1], [1.0; 3], 1.0, 0.0, cap)
        .unwrap()
        .build(cap)
        .unwrap();
    HallCtState::new(model, flux, 0.0, 0.0).unwrap()
}

fn limits() -> HallCtLimits {
    HallCtLimits {
        max_iterations: NonZeroU32::new(64).unwrap(),
        faraday_residual: 1e-13,
        energy_balance: 1e-12,
        divergence: 1e-13,
        relaxation: 1.0,
    }
}

#[test]
fn variable_whistler_keeps_the_actual_endpoint_and_charges_each_defect() {
    let values = [1.0, 0.0, -1.0, 0.0];
    let hats = [hat_moments(1, 1).unwrap(); 4];
    let samples = values.map(|y| [y, 0.0]);
    let mut state = state(4, 2, values.map(|y| [1.0, y, 0.0]).repeat(2));
    let mut workspace = HallCtWorkspace::for_model(state.model()).unwrap();
    let mut budget = HallCtBudget::new(1_000_000);
    let mut run = WaveRun::new(&mut state, reference(), &hats, &samples, &mut budget).unwrap();
    assert_eq!(budget.spent(), 3 * 4 + 8);
    let (mut y, mut z, mut time) = (1.0, 0.0, 0.0);
    for h in [0.03125, 0.015625, 0.0625, 0.0078125] {
        let before = run.certificate();
        let receipt = run
            .advance(h, limits(), f64::MAX, &mut workspace, &mut budget)
            .unwrap();
        let cert = run.certificate();
        time += h;
        assert_eq!(cert.guide_time, time);
        assert_eq!(cert.step, receipt.step());
        assert_eq!(cert.step, run.state().step());
        assert_eq!(cert.initial, 0.0);
        assert_eq!(cert.observation, 0.0);
        assert!(cert.accumulated_defect >= before.accumulated_defect);
        assert!(cert.accumulated_defect < 1e-11);
        assert!(cert.spatial > before.spatial);
        let t = h / 2.0;
        let c = (1.0 - t * t) / (1.0 + t * t);
        let s = h / (1.0 + t * t);
        (y, z) = (c * y - s * z, s * y + c * z);
        let actual = run.state().flux()[0];
        let error = 2.0_f64.sqrt() * (actual[1] - y).hypot(actual[2] - z);
        assert!(error <= cert.accumulated_defect + 2e-15);
    }
    assert!(run.certificate().accumulated_defect > 0.0);
}

#[test]
fn refusal_after_prepare_keeps_both_prefixes_and_bills_the_attempt() {
    let mut state = state(4, 1, vec![[1.0, 1.0, 0.0]; 4]);
    let mut workspace = HallCtWorkspace::for_model(state.model()).unwrap();
    let mut budget = HallCtBudget::new(100_000);
    let mut run = WaveRun::new(
        &mut state,
        WaveReference {
            energy_norm: 0.0,
            ..reference()
        },
        &[hat_moments(1, 1).unwrap(); 4],
        &[[0.0, 0.0]; 4],
        &mut budget,
    )
    .unwrap();
    let original = run.certificate();
    assert_eq!(original.field_error, 2.0);
    let start = budget.spent();
    let attempt = run.advance(
        0.125,
        limits(),
        2.0_f64.next_down(),
        &mut workspace,
        &mut budget,
    );
    assert!(matches!(attempt, Err(WaveError::Limit { bound: 2.0, .. })));
    let cost = budget.spent() - start;
    assert!(cost > 8);
    let mut short = HallCtBudget::new(cost - 1);
    assert!(matches!(
        run.advance(0.125, limits(), 2.0, &mut workspace, &mut short),
        Err(WaveError::Solver(HallCtError::BudgetExhausted { .. }))
    ));
    assert_eq!(short.spent(), cost - 4);
    let token = CancelToken::new();
    token.cancel();
    let mut cancelled = HallCtBudget::with_cancellation(cost, token);
    assert!(matches!(
        run.advance(0.125, limits(), 2.0, &mut workspace, &mut cancelled),
        Err(WaveError::Solver(HallCtError::Cancelled))
    ));
    assert_eq!(cancelled.spent(), 0);
    assert_eq!(run.state().step(), 0);
    assert_eq!(run.certificate(), original);
    run.advance(0.25, limits(), 2.0, &mut workspace, &mut budget)
        .unwrap();
    assert_eq!(run.certificate().guide_time, 0.25);
    assert_eq!(run.certificate().field_error, 2.0);
}

#[test]
fn two_individually_affordable_rotations_can_exceed_the_prefix_limit() {
    // The zero reference is stationary. Each native whistler rotation
    // therefore costs its entire endpoint change in addition to the initial gap.
    let flux = [1.0, 0.0, -1.0, 0.0].map(|y| [1.0, y, 0.0]);
    let mut state = state(4, 1, flux.to_vec());
    let mut workspace = HallCtWorkspace::for_model(state.model()).unwrap();
    let mut budget = HallCtBudget::new(100_000);
    let mut run = WaveRun::new(
        &mut state,
        WaveReference {
            guide: 0.0,
            energy_norm: 0.0,
            ..reference()
        },
        &[hat_moments(1, 1).unwrap(); 4],
        &[[0.0; 2]; 4],
        &mut budget,
    )
    .unwrap();
    let h = 0.03125;
    let limit = 1.48;
    run.advance(h, limits(), limit, &mut workspace, &mut budget)
        .unwrap();
    let first = run.certificate();
    let installed = run.state().flux().to_vec();
    assert!((0.044..0.045).contains(&first.accumulated_defect));
    assert!((1.458..1.460).contains(&first.field_error));
    let attempt = run.advance(h, limits(), limit, &mut workspace, &mut budget);
    assert!(
        matches!(attempt, Err(WaveError::Limit { bound, .. }) if (1.502..1.504).contains(&bound))
    );
    assert_eq!(run.state().flux(), installed);
    assert_eq!(run.certificate(), first);
    run.advance(h / 4.0, limits(), limit, &mut workspace, &mut budget)
        .unwrap();
    assert_eq!(run.state().step(), 2);
    assert!((0.055..0.056).contains(&run.certificate().accumulated_defect));
}

#[test]
fn last_copy_can_hide_all_the_error_on_an_odd_cover() {
    let mut flux = vec![[1.0, 0.0, 0.0]; 15];
    flux[14][2] = 7.0;
    let mut state = state(5, 3, flux);
    let run = WaveRun::new(
        &mut state,
        WaveReference {
            energy_norm: 0.0,
            ..reference()
        },
        &[hat_moments(1, 1).unwrap(); 5],
        &[[0.0; 2]; 5],
        &mut HallCtBudget::new(30),
    )
    .unwrap();
    let cert = run.certificate();
    assert_eq!(cert.observation, 7.0);
    assert_eq!(cert.field_error, 7.0);
}

#[test]
fn opposite_parity_drifts_cancel_in_the_mean_but_survive_in_mass() {
    let line = Line::new(
        [0.25, 2.0, 0.5],
        vec![
            Link {
                discrete: 2,
                reference: 2
            };
            4
        ],
        reference(),
    );
    let mut budget = HallCtBudget::new(4);
    let old = [[0.0; 3]; 4];
    let new = [1.0, -1.0, 1.0, -1.0].map(|y| [0.0, y * 0.125, 0.0]);
    let defect = line.defect(&old, &new, f64::MAX, &mut budget).unwrap();
    assert_eq!(scaled_to_f64_up(defect).unwrap(), 1.0);
}

#[test]
fn corrected_and_raw_columns_must_use_different_residuals() {
    // All raw resistances are four. Neighboring hats produce resistances
    // two and six on the even circuit. Only the raw Cayley rotation is exact.
    let hats = [2, 3, 2, 1].map(|l| hat_moments(l, 4 - l).unwrap());
    let mut links = [Link {
        discrete: 0,
        reference: 0,
    }; 4];
    corrected_links(&hats, &mut links).unwrap();
    let chains = compare(&links).unwrap();
    let old = [1.0, 0.0, -1.0, 0.0].map(|y| [1.0, y, 0.0]);
    let new = [1.0, 0.0, -1.0, 0.0].map(|y| [1.0, 0.0, y]);
    for graph in [WaveGraph::Raw, WaveGraph::Corrected] {
        let config = WaveReference {
            graph,
            coefficient_floor: 0.125,
            ..reference()
        };
        let line = Line::new([1.0; 3], links.to_vec(), config);
        let bound = line
            .defect(&old, &new, 4.0, &mut HallCtBudget::new(4))
            .unwrap();
        let eta = inverse_budget(line.width(), 4, chains, config);
        let defect = scaled_to_f64_up(bound).unwrap();
        if graph == WaveGraph::Raw {
            assert_eq!(defect, 0.0);
            assert_eq!(scaled_to_f64_up(eta).unwrap(), 24.0);
        } else {
            assert!((2.0 / 3.0..0.667).contains(&defect));
            assert_eq!(scaled_to_f64_up(eta).unwrap(), 8.0);
        }
    }
}

#[test]
fn tiny_nonzero_initial_error_survives_readout_and_overflow_refuses() {
    let mut state = state(4, 1, vec![[0.0; 3]; 4]);
    let hats = [hat_moments(1, 1).unwrap(); 4];
    let mut budget = HallCtBudget::new(200);
    let mut config = WaveReference {
        energy_norm: 0.0,
        ..reference()
    };
    let tiny = f64::from_bits(1);
    let run = WaveRun::new(&mut state, config, &hats, &[[tiny, 0.0]; 4], &mut budget).unwrap();
    assert_eq!(run.certificate().field_error, 2.0 * tiny);
    assert!(matches!(
        WaveRun::new(
            &mut state,
            config,
            &hats,
            &[[f64::NAN, 0.0]; 4],
            &mut budget
        ),
        Err(WaveError::Sample(0))
    ));
    config.energy_norm = f64::MAX;
    assert!(matches!(
        WaveRun::new(&mut state, config, &hats, &[[0.0; 2]; 4], &mut budget),
        Err(WaveError::Check(CertifyError::QuantizationOverflow))
    ));
}

proptest! {
    #[test]
    fn local_stencil_encloses_direct_dyadic_replay(
        rows in prop::collection::vec((0u32..5, -32i16..32, -32i16..32, -32i16..32, -32i16..32),3..20),
        guide in -8i16..9,
    ) {
        let n = rows.len();
        let links = rows.iter().map(|row| Link {discrete:1 << row.0,reference:1}).collect();
        let line = Line::new([0.5,0.25,4.0],links,WaveReference {guide:guide.into(), ..reference()});
        let old: Vec<_> = rows.iter().map(|&(_,y,z,_,_)| [0.0,2.0*f64::from(y),f64::from(z)/8.0]).collect();
        let new: Vec<_> = rows.iter().map(|&(_,_,_,y,z)| [0.0,2.0*f64::from(y),f64::from(z)/8.0]).collect();
        // Accumulate signed increments edge by edge instead of gathering a stencil.
        let mut residual: Vec<_> = rows.iter().map(|&(_,y,z,a,b)| [f64::from(a-y),f64::from(b-z)]).collect();
        for (i, &(power, ..)) in rows.iter().enumerate() {
            let a = (i+n-1)%n;
            let b = (i+1)%n;
            let jump = |j:usize| [rows[j].1+rows[j].3,rows[j].2+rows[j].4];
            let scale = f64::from(guide)/f64::from(4u32 << power);
            let dy = scale*f64::from(jump(a)[1]-jump(b)[1]);
            let dz = scale*f64::from(jump(b)[0]-jump(a)[0]);
            residual[a][0] += dy;
            residual[b][0] -= dy;
            residual[a][1] += dz;
            residual[b][1] -= dz;
        }
        let sq = 0.5*residual.iter().map(|[y,z]| y*y+z*z).sum::<f64>();
        let measured = line.defect(&old,&new,0.5,&mut HallCtBudget::new(n as u64)).unwrap();
        let upper = scaled_to_f64_up(measured).unwrap();
        prop_assert!(upper.mul_add(upper,-sq) >= 0.0);
        prop_assert!(upper <= sq.sqrt().next_up());
    }
}
