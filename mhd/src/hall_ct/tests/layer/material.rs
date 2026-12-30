use super::*;
use crate::{
    certs::hall::primitive::{Band, Drift, ReciprocalProfile},
    hall_ct::certify::{MaterialChains, MaterialError},
};

fn exact(x: u64) -> Band {
    Band { lower: x, upper: x }
}

fn stationary(line: &[f64]) -> HallCtState {
    let spec = HallCtSpec {
        extents: [line.len(), 2, 1],
        spacing: [0.25, 0.5, 1.0],
        hall_coefficient: line.repeat(2),
        resistivity: 0.0,
    };
    state0(
        &spec.build(LIMITS).unwrap(),
        vec![[0.5, 0.0, 0.0]; line.len() * 2],
    )
}

#[test]
fn locking_fails_the_spatial_gate_even_with_exact_energy_and_mean() {
    let p = ReciprocalProfile::new(8, &[exact(8), exact(2)]).unwrap();
    let sampling = p.on_grid(4, 2, 0).unwrap();
    let mut s = stationary(&[1.0, 4.0, 1.0, 4.0]);
    let mut w = ws_for(s.model());
    let before = s.flux().to_vec();
    let mut budget = HallCtBudget::new(16);
    let step = prepare(&mut s, &mut w);
    assert_eq!(step.receipt().energy_defect(), 0.0);
    assert!(matches!(
        step.certify_material(sampling, 5, &mut budget),
        Err(MaterialError::Prefix {
            start: 0,
            peak: 6,
            limit: 5
        })
    ));
    assert_eq!(s.flux(), before);
    assert_eq!((s.step(), s.time()), (0, 0.0));
    let (step, cert) = prepare(&mut s, &mut w)
        .certify_material(sampling, 6, &mut budget)
        .unwrap();
    assert_eq!(
        cert.chains,
        MaterialChains::Even {
            even: Drift {
                lower: -6,
                upper: -6,
                peak: 6
            },
            odd: Drift {
                lower: 6,
                upper: 6,
                peak: 6
            },
        }
    );
    assert_eq!((cert.dx, cert.scale), (0.25, 8));
    assert_eq!(budget.spent(), 16);
    step.cancel();
}

#[test]
fn rounded_harmonic_material_does_not_earn_an_exact_certificate() {
    // 1.6 is stored above 8/5. Hardware division alone returns exactly 5.
    let p = ReciprocalProfile::new(8, &[exact(8), exact(2)]).unwrap();
    let sampling = p.on_grid(4, 2, 1).unwrap();
    let mut s = stationary(&[1.6; 4]);
    assert_eq!(8.0 / s.model().hall_coefficient()[0], 5.0);
    let mut w = ws_for(s.model());
    let mut budget = HallCtBudget::new(16);
    assert!(matches!(
        prepare(&mut s, &mut w).certify_material(sampling, 0, &mut budget),
        Err(MaterialError::Prefix { peak: 1, .. })
    ));
    let (step, cert) = prepare(&mut s, &mut w)
        .certify_material(sampling, 1, &mut budget)
        .unwrap();
    let one = Drift {
        lower: -1,
        upper: 0,
        peak: 1,
    };
    assert_eq!(
        cert.chains,
        MaterialChains::Even {
            even: one,
            odd: one
        }
    );
    step.commit();
    assert_eq!(s.step(), 1);
}

#[test]
fn odd_cover_retains_the_full_uncertainty_and_the_interior_peak() {
    let mut s = stationary(&[1.0, 0.5, 2.0, 0.5, 2.0]);
    let mut w = ws_for(s.model());
    // In center order 1,3,0,2,4 the live reciprocals are 4,4,2,1,1.
    let p = ReciprocalProfile::new(2, &[Band { lower: 2, upper: 3 }]).unwrap();
    let sampling = p.on_grid(5, u32::MAX, 4).unwrap();
    let mut budget = HallCtBudget::new(20);
    assert!(matches!(
        prepare(&mut s, &mut w).certify_material(sampling, 3, &mut budget),
        Err(MaterialError::Prefix { peak: 4, .. })
    ));
    let (step, cert) = prepare(&mut s, &mut w)
        .certify_material(sampling, 4, &mut budget)
        .unwrap();
    assert_eq!(
        cert.chains,
        MaterialChains::Odd(Drift {
            lower: -3,
            upper: 2,
            peak: 4
        })
    );
    step.cancel();
}

#[test]
fn same_rounded_band_cannot_hide_a_tangential_change() {
    let mut spec = inputs().0;
    spec.hall_coefficient.fill(3.0);
    spec.hall_coefficient[SITES - 1] = 3.0_f64.next_up();
    let mut s = state0(&spec.build(LIMITS).unwrap(), vec![[0.0; 3]; SITES]);
    let mut w = ws_for(s.model());
    let p = ReciprocalProfile::new(1, &[exact(1)]).unwrap();
    let mut b = HallCtBudget::new(SITES as u64);
    assert!(matches!(
        prepare(&mut s, &mut w).certify_material(p.on_grid(4, 1, 0).unwrap(), u128::MAX, &mut b),
        Err(MaterialError::Tangential { site: 23 })
    ));
    assert_eq!(b.remaining(), 0);
    assert_eq!(s.step(), 0);
}

#[test]
fn second_chain_nonpositive_and_out_of_range_coefficients_fail_closed() {
    let p = ReciprocalProfile::new(1, &[exact(1)]).unwrap();
    for k in [0.0, -1.0, f64::from_bits(1)] {
        let mut s = stationary(&[k, 1.0, 1.0, 1.0]);
        let mut w = ws_for(s.model());
        assert!(matches!(
            prepare(&mut s, &mut w).certify_material(
                p.on_grid(4, 1, 0).unwrap(),
                u128::MAX,
                &mut HallCtBudget::new(8)
            ),
            Err(MaterialError::Reciprocal { site: 0 })
        ));
        assert_eq!((s.step(), s.time()), (0, 0.0));
    }
}

#[test]
fn rejected_registration_cancellation_and_exhaustion_roll_back() {
    let mut s = stationary(&[1.0; 4]);
    let mut w = ws_for(s.model());
    let p = ReciprocalProfile::new(1, &[exact(1)]).unwrap();
    let mut b = HallCtBudget::new(7);
    assert!(matches!(
        prepare(&mut s, &mut w).certify_material(p.on_grid(5, 1, 0).unwrap(), 0, &mut b),
        Err(MaterialError::Extent {
            expected: 4,
            actual: 5
        })
    ));
    let plan = p.on_grid(4, 1, 0).unwrap();
    assert!(matches!(
        prepare(&mut s, &mut w).certify_material(plan, 0, &mut b),
        Err(MaterialError::Solver(HallCtError::BudgetExhausted { .. }))
    ));
    assert_eq!(b.spent(), 0);
    let token = CancelToken::new();
    let mut b = HallCtBudget::with_cancellation(8, token.clone());
    token.cancel();
    assert!(matches!(
        prepare(&mut s, &mut w).certify_material(plan, 0, &mut b),
        Err(MaterialError::Solver(HallCtError::Cancelled))
    ));
    assert_eq!(b.spent(), 0);
    assert_eq!((s.step(), s.time()), (0, 0.0));
}

#[test]
fn one_tick_of_detuning_phase_changes_the_seam_but_preserves_the_total() {
    // 2M−n=1. At phase zero the five two-cell means in site order
    // are 18,19,17,19,17. A one-tick shift swaps sites zero and four.
    let p = ReciprocalProfile::new(18 * 19 * 17, &[exact(24), exact(12)]).unwrap();
    let mut s = stationary(&[323.0, 306.0, 342.0, 306.0, 342.0]);
    let mut w = ws_for(s.model());
    let mut b = HallCtBudget::new(30);
    let (step, first) = prepare(&mut s, &mut w)
        .certify_material(p.on_grid(5, 3, 0).unwrap(), 0, &mut b)
        .unwrap();
    assert_eq!(first.chains, MaterialChains::Odd(Drift::default()));
    let shifted = p.on_grid(5, 3, 1).unwrap();
    assert!(matches!(
        step.certify_material(shifted, 0, &mut b),
        Err(MaterialError::Prefix { peak: 1, .. })
    ));
    assert_eq!(s.step(), 0);
    let (step, report) = prepare(&mut s, &mut w)
        .certify_material(shifted, 1, &mut b)
        .unwrap();
    assert_eq!(
        report.chains,
        MaterialChains::Odd(Drift {
            lower: 0,
            upper: 0,
            peak: 1
        })
    );
    step.cancel();
}

#[test]
fn incompatible_physics_are_rejected_before_charging() {
    let p = ReciprocalProfile::new(1, &[exact(1)]).unwrap();
    let plan = p.on_grid(4, 1, 0).unwrap();
    let mut b = HallCtBudget::new(100);
    let mut s = stationary(&[1.0; 4]);
    let mut w = ws_for(s.model());
    let step = s
        .prepare(
            DT,
            HallCtControl {
                external_emf: Some(&[[0.0, 1.0, 0.0]; 8]),
            },
            default_limits(),
            &mut w,
            &mut HallCtBudget::new(100_000),
        )
        .unwrap();
    assert!(matches!(
        step.certify_material(plan, 0, &mut b),
        Err(MaterialError::Check(CertifyError::NonzeroExternalEmf))
    ));
    let model = HallCtSpec::uniform([4, 2, 1], [1.0; 3], 1.0, 0.25, LIMITS)
        .unwrap()
        .build(LIMITS)
        .unwrap();
    let mut s = state0(&model, vec![[0.0; 3]; 8]);
    let mut w = ws_for(&model);
    assert!(matches!(
        prepare(&mut s, &mut w).certify_material(plan, 0, &mut b),
        Err(MaterialError::Check(CertifyError::NonzeroResistivity))
    ));
    assert_eq!(b.spent(), 0);
}

#[test]
fn first_chain_limit_precedes_an_invalid_second_chain() {
    let mut s = stationary(&[0.0, 0.5, 1.0, 0.5]);
    let mut w = ws_for(s.model());
    let p = ReciprocalProfile::new(1, &[exact(1)]).unwrap();
    let sampling = p.on_grid(4, 1, 0).unwrap();
    let mut b = HallCtBudget::new(16);
    assert!(matches!(
        prepare(&mut s, &mut w).certify_material(sampling, 1, &mut b),
        Err(MaterialError::Prefix {
            start: 0,
            peak: 2,
            limit: 1
        })
    ));
    assert!(matches!(
        prepare(&mut s, &mut w).certify_material(sampling, 2, &mut b),
        Err(MaterialError::Reciprocal { site: 0 })
    ));
    assert_eq!(b.remaining(), 0);
    assert_eq!(s.step(), 0);
}

#[test]
fn first_copy_mismatch_precedes_chain_errors_even_at_the_last_plane() {
    for site in PERIOD..SITES {
        let mut spec = inputs().0;
        spec.hall_coefficient.fill(1.0);
        for j in (0..SITES).step_by(PERIOD) {
            spec.hall_coefficient[j] = 0.0;
        }
        spec.hall_coefficient[site] = 2.0;
        spec.hall_coefficient[SITES - 1] = 3.0;
        let mut s = state0(&spec.build(LIMITS).unwrap(), vec![[0.0; 3]; SITES]);
        let mut w = ws_for(s.model());
        let p = ReciprocalProfile::new(1, &[exact(1)]).unwrap();
        let mut b = HallCtBudget::new(SITES as u64);
        assert!(matches!(
            prepare(&mut s, &mut w).certify_material(p.on_grid(PERIOD, 1, 0).unwrap(), 0, &mut b),
            Err(MaterialError::Tangential { site: actual }) if actual == site
        ));
        assert_eq!(b.remaining(), 0);
        assert_eq!(s.step(), 0);
    }
}

#[test]
fn matching_half_units_cancel_on_both_parities_and_the_odd_double_cover() {
    // Each link spans two full periods. Independently rounding both averages
    // to [1, 2] would charge one unit per link, despite exact agreement.
    let p = ReciprocalProfile::new(3, &[exact(1), exact(2)]).unwrap();
    for n in [4096, 4097] {
        let model = HallCtSpec::uniform(
            [n, 1, 1],
            [0.5; 3],
            2.0,
            0.0,
            HallCtGridLimits { max_sites: n },
        )
        .unwrap()
        .build(HallCtGridLimits { max_sites: n })
        .unwrap();
        let mut s = state0(&model, vec![[0.0; 3]; n]);
        let mut w = ws_for(&model);
        let sampling = p.on_grid(n, n as u32, (2 * n - 1) as u64).unwrap();
        assert_eq!(sampling.link(0), Ok(Band { lower: 1, upper: 2 }));
        let mut b = HallCtBudget::new(n as u64);
        let (step, report) = prepare(&mut s, &mut w)
            .certify_material(sampling, 0, &mut b)
            .unwrap();
        let zero = Drift::default();
        assert_eq!(
            report.chains,
            if n == 4096 {
                MaterialChains::Even {
                    even: zero,
                    odd: zero,
                }
            } else {
                MaterialChains::Odd(zero)
            }
        );
        step.cancel();
        assert_eq!(b.remaining(), 0);
    }
}

#[test]
fn fractional_prefixes_cancel_at_the_seam_without_erasing_the_peak() {
    // Each parity samples 1/2, 3/2, 1/2, 3/2 against the constant 1.
    let mut s = stationary(&[6.0, 6.0, 2.0, 2.0, 6.0, 6.0, 2.0, 2.0]);
    let mut w = ws_for(s.model());
    let p = ReciprocalProfile::new(3, &[exact(1)]).unwrap();
    let sampling = p.on_grid(8, 1, 0).unwrap();
    let mut b = HallCtBudget::new(32);
    assert!(matches!(
        prepare(&mut s, &mut w).certify_material(sampling, 0, &mut b),
        Err(MaterialError::Prefix { peak: 1, .. })
    ));
    let (step, report) = prepare(&mut s, &mut w)
        .certify_material(sampling, 1, &mut b)
        .unwrap();
    let drift = Drift {
        lower: 0,
        upper: 0,
        peak: 1,
    };
    assert_eq!(
        report.chains,
        MaterialChains::Even {
            even: drift,
            odd: drift
        }
    );
    step.cancel();
}
