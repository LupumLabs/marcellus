//! The witness must describe the installed problem and cover the prepared endpoint.

use super::{default_limits, state0, ws_for};
use crate::{
    certs::hall::layer::{Layer, Parameters, Rejection},
    hall_ct::{
        CancelToken, HallCtBudget, HallCtControl, HallCtError, HallCtGridLimits, HallCtSpec,
        HallCtState, HallCtWorkspace, PreparedHallStep,
        certify::{CertifyError, LayerError, LayerWitness, check_layered},
    },
};

const PERIOD: usize = 4;
const SITES: usize = PERIOD * 2 * 3;
const DT: f64 = 1.0 / 64.0;
const LIMITS: HallCtGridLimits = HallCtGridLimits { max_sites: SITES };

fn checkerboard() -> [Layer; PERIOD] {
    [(1, 2), (-2, -2), (0, 2), (-1, -2)].map(|(material, y)| Layer {
        material,
        initial_y: y,
        initial_z: -1,
        trial_y: y,
        trial_z: -1,
    })
}

fn witness(line: &[Layer]) -> LayerWitness<'_> {
    LayerWitness {
        line,
        parameters: Parameters {
            numerator: 1,
            denominator: 2048,
            guide: 4,
            aspect: 2,
        },
        density_exponent: -3,
        material_exponent: -1,
        allowance: 0,
    }
}

fn inputs() -> (HallCtSpec, Vec<[f64; 3]>) {
    let spec = HallCtSpec {
        extents: [PERIOD, 2, 3],
        spacing: [0.5, 0.25, 2.0],
        hall_coefficient: [0.5, -1.0, 0.0, -0.5].repeat(6),
        resistivity: 0.0,
    };
    let flux = [[0.25, 0.25, -0.015625], [0.25, -0.25, -0.015625]].repeat(12);
    (spec, flux)
}

fn setup() -> HallCtState {
    let (spec, flux) = inputs();
    state0(&spec.build(LIMITS).unwrap(), flux)
}

fn prepare<'s, 'w>(s: &'s mut HallCtState, w: &'w mut HallCtWorkspace) -> PreparedHallStep<'s, 'w> {
    s.prepare(
        DT,
        HallCtControl::default(),
        default_limits(),
        w,
        &mut HallCtBudget::new(100_000),
    )
    .unwrap()
}

#[test]
fn signed_layers_bind_anisotropic_face_fluxes_and_preserve_commit_control() {
    let mut s = setup();
    let mut w = ws_for(s.model());
    let mut budget = HallCtBudget::new(28);
    let (step, cert) = prepare(&mut s, &mut w)
        .certify_layered(witness(&checkerboard()), &mut budget)
        .unwrap();
    assert_eq!(budget.spent(), 28);
    assert_eq!(cert.line.radius, 0);
    assert_eq!(cert.endpoint_l2_error_tesla, 0.0);
    step.cancel();
    assert_eq!((s.step(), s.time()), (0, 0.0));
    let (step, _) = prepare(&mut s, &mut w)
        .certify_layered(witness(&checkerboard()), &mut HallCtBudget::new(28))
        .unwrap();
    step.commit();
    assert_eq!((s.step(), s.time()), (1, DT));
}

#[test]
fn resolved_whistler_pays_for_both_line_correction_and_endpoint_rounding() {
    use crate::certs::hall::primitive::{Band, Drift, ReciprocalProfile};
    use crate::hall_ct::certify::MaterialChains;

    // A k = π/2 transverse mode sees the centered second derivative -1.
    let line = [1, 0, -1, 0].map(|y| Layer {
        material: 1,
        initial_y: 4096 * y,
        initial_z: 0,
        trial_y: 4096 * y,
        trial_z: 32 * y,
    });
    let mut witness = LayerWitness {
        line: &line,
        parameters: Parameters {
            numerator: 1,
            denominator: 1 << 21,
            guide: 4096,
            aspect: 1,
        },
        density_exponent: -12,
        material_exponent: 0,
        allowance: 0,
    };
    let model = HallCtSpec::uniform([4, 2, 3], [1.0; 3], 1.0, 0.0, LIMITS)
        .unwrap()
        .build(LIMITS)
        .unwrap();
    let flux = [1.0, 0.0, -1.0, 0.0].map(|y| [1.0, y, 0.0]).repeat(6);
    let mut s = state0(&model, flux.clone());
    let mut w = ws_for(&model);
    let mut budget = HallCtBudget::new(56);
    assert!(matches!(
        prepare(&mut s, &mut w).certify_layered(witness, &mut budget),
        Err(LayerError::Flux { .. })
    ));
    assert_eq!(s.flux(), flux);
    witness.allowance = 1;
    let (step, cert) = prepare(&mut s, &mut w)
        .certify_layered(witness, &mut budget)
        .unwrap();
    let profile = ReciprocalProfile::new(
        4,
        &[Band { lower: 2, upper: 2 }, Band { lower: 6, upper: 6 }],
    )
    .unwrap();
    let (step, spatial) = step
        .certify_material(
            profile.on_grid(4, 2, 1).unwrap(),
            0,
            &mut HallCtBudget::new(24),
        )
        .unwrap();
    assert_eq!(
        spatial.chains,
        MaterialChains::Even {
            even: Drift::default(),
            odd: Drift::default()
        }
    );
    assert!(cert.line.radius > 0);
    let t = DT / 2.0;
    let exact_y = (1.0 - t * t) / (1.0 + t * t);
    let exact_z = 2.0 * t / (1.0 + t * t);
    let error = step
        .candidate_flux()
        .iter()
        .zip(&flux)
        .map(|(b, a)| {
            (b[0] - 1.0).powi(2) + (b[1] - exact_y * a[1]).powi(2) + (b[2] - exact_z * a[1]).powi(2)
        })
        .sum::<f64>()
        .sqrt();
    let required =
        (2.0 * 6_f64.sqrt() * cert.line.radius as f64 / (1 << 21) as f64 + 72_f64.sqrt()) / 4096.0;
    assert!(error < 1e-11, "analytic endpoint error {error}");
    assert!(cert.endpoint_l2_error_tesla >= required);
    assert!(cert.endpoint_l2_error_tesla < required * 1.000001);
    step.commit();
    assert_ne!(s.flux(), flux);
}

#[test]
fn last_site_is_checked_even_for_a_stationary_line() {
    let line = checkerboard();
    let mut witness = witness(&line);
    witness.allowance = 1;
    let mut budget = HallCtBudget::new(1000);
    let (mut spec, input) = inputs();
    spec.hall_coefficient[23] = -0.5_f64.next_up();
    let s = state0(&spec.build(LIMITS).unwrap(), input.clone());
    assert!(matches!(
        check_layered(&s, &input, DT, true, witness, &mut budget),
        Err(LayerError::Material { site: 23 })
    ));

    for axis in 0..3 {
        let model = setup();
        let mut altered = input.clone();
        altered[23][axis] = altered[23][axis].next_up();
        let s = HallCtState::new(model.model().clone(), altered, 0.0, 1.0).unwrap();
        assert!(
            matches!(check_layered(&s, &input, DT, true, witness, &mut budget),
            Err(LayerError::Flux { site: 23, axis: a }) if a == axis)
        );
        let mut endpoint = input.clone();
        endpoint[23][axis] += [0.0625, 0.125, 0.015625][axis];
        let cert = check_layered(&model, &endpoint, DT, true, witness, &mut budget).unwrap();
        assert!(cert.endpoint_l2_error_tesla >= 72_f64.sqrt() / 8.0);
        endpoint[23][axis] = endpoint[23][axis].next_up();
        assert!(
            matches!(check_layered(&model, &endpoint, DT, true, witness, &mut budget),
            Err(LayerError::Flux { site: 23, axis: a }) if a == axis)
        );
    }
}

#[test]
fn wrong_guide_aspect_duration_units_and_length_fail_closed() {
    let line = checkerboard();
    let s = setup();
    let mut budget = HallCtBudget::new(1024);
    let mut run = |w, h| check_layered(&s, s.flux(), h, true, w, &mut budget);
    let mut input = witness(&line);
    assert!(matches!(
        run(input, DT.next_up()),
        Err(LayerError::Geometry)
    ));
    input.parameters.aspect = 1;
    assert!(matches!(run(input, DT), Err(LayerError::Geometry)));
    input.parameters.aspect = 2;
    input.density_exponent += 1;
    input.material_exponent -= 1;
    assert!(matches!(run(input, DT), Err(LayerError::Material { .. })));
    input = witness(&line);
    input.parameters.guide = 0;
    assert!(matches!(
        run(input, DT),
        Err(LayerError::Flux { site: 0, axis: 0 })
    ));
    input.line = &line[..3];
    assert!(matches!(run(input, DT), Err(LayerError::Length { .. })));
}

#[test]
fn unforced_provenance_and_zero_resistivity_are_required() {
    let mut budget = HallCtBudget::new(100_000);
    let mut s = setup();
    let mut w = ws_for(s.model());
    for emf in [0.0, 1.0] {
        let field = [[emf, 0.0, 0.0]; SITES];
        let step = s
            .prepare(
                DT,
                HallCtControl {
                    external_emf: Some(&field),
                },
                default_limits(),
                &mut w,
                &mut budget,
            )
            .unwrap();
        let result = step.certify_layered(witness(&checkerboard()), &mut budget);
        if emf == 0.0 {
            result.unwrap().0.cancel();
        } else {
            assert!(matches!(
                result,
                Err(LayerError::Check(CertifyError::NonzeroExternalEmf))
            ));
        }
    }
    let (mut spec, flux) = inputs();
    spec.resistivity = 0.125;
    let mut s = state0(&spec.build(LIMITS).unwrap(), flux);
    assert!(matches!(
        prepare(&mut s, &mut w).certify_layered(witness(&checkerboard()), &mut budget),
        Err(LayerError::Check(CertifyError::NonzeroResistivity))
    ));
    assert_eq!(s.step(), 0);
}

#[test]
fn cancellation_budget_and_margin_refusals_leave_the_state_installed() {
    let mut s = setup();
    let mut w = ws_for(s.model());
    let token = CancelToken::new();
    let mut b = HallCtBudget::with_cancellation(28, token.clone());
    token.cancel();
    assert!(matches!(
        prepare(&mut s, &mut w).certify_layered(witness(&checkerboard()), &mut b),
        Err(LayerError::Solver(HallCtError::Cancelled))
    ));
    assert_eq!(b.spent(), 0);
    let mut b = HallCtBudget::new(27);
    assert!(matches!(
        prepare(&mut s, &mut w).certify_layered(witness(&checkerboard()), &mut b),
        Err(LayerError::Solver(HallCtError::BudgetExhausted { .. }))
    ));
    assert_eq!(b.spent(), 4);
    let mut line = checkerboard();
    line[3].trial_z = 10000;
    assert!(matches!(
        prepare(&mut s, &mut w).certify_layered(witness(&line), &mut b),
        Err(LayerError::Correction(Rejection::Margin))
    ));
    assert_eq!(b.spent(), 8);
    assert_eq!((s.step(), s.time()), (0, 0.0));
    assert_eq!(s.flux(), inputs().1);
}

mod material;
