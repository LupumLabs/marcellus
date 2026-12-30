use super::*;
use max::{Axis, Limits, Node::Cell, PotentialInputs, SolveOptions};
use proptest::prelude::*;

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn network(cells: usize, links: &[(usize, usize, f64)]) -> Circuit {
    let faces = links
        .iter()
        .map(|&(tail, head, conductivity)| max::Face {
            tail: Cell(tail),
            head: Cell(head),
            axis: Axis::X,
            distance: 1.0,
            area: 1.0,
            conductivity,
        })
        .collect();
    Circuit::new(
        vec![1.0; cells],
        0,
        faces,
        Limits {
            cells,
            electrodes: 0,
            faces: links.len(),
        },
    )
    .unwrap()
}

fn two() -> Circuit {
    network(2, &[(0, 1, 2.0), (1, 0, 1.0)])
}

fn supply(source: f64) -> Drive {
    Drive {
        source,
        motion: 0.0,
    }
}

#[test]
fn reversed_chord_restores_signed_current_and_induction_on_a_three_cell_cycle() {
    let circuit = network(3, &[(0, 1, 1.0), (2, 1, 1.0), (2, 0, 1.0)]);
    let model = EddyModel::new(&circuit, &[&[1, -1, 1]], &[&[1.0]]).unwrap();
    let mut state = model.state(&[0.0]).unwrap();
    let out = state
        .advance(1.0, &[supply(0.0), supply(-5.0), supply(0.0)])
        .unwrap();
    assert_eq!(out.currents, [q(2, 1)]);
    assert_eq!(out.potential, [q(0, 1), q(-1, 1), q(1, 1)]);
    assert_eq!(out.links.len(), 3);
    for (link, (current, induced)) in out.links.iter().zip([(1, 0), (-1, 2), (1, 0)]) {
        assert_eq!(link.current, q(current, 1));
        assert_eq!(link.induced, q(induced, 1));
    }
    assert_eq!(out.flux_change, [q(2, 1)]);
    assert_eq!(out.cell_heat, [q(1, 1), q(1, 1), q(1, 1)]);
    assert_eq!(out.source_work, q(5, 1));
    assert_eq!(out.joule_heat, q(3, 1));
    assert_eq!(out.magnetic, [q(0, 1), q(2, 1)]);
}

#[test]
fn signed_midpoint_matches_max_with_the_physical_bias_restored() {
    let c = two();
    let model = EddyModel::new(&c, &[&[1, 1]], &[&[0.25]]).unwrap();
    for sign in [1, -1] {
        let s = sign as f64;
        let mut state = model.state(&[1.5 * s]).unwrap();
        let out = state
            .advance(
                0.25,
                &[
                    supply(5.0 * s),
                    Drive {
                        source: 0.0,
                        motion: -s,
                    },
                ],
            )
            .unwrap();
        assert!(state.currents().eq([Exact(&q(5 * sign, 2))]));
        assert_eq!(state.time().ratio(), &q(1, 4));
        assert!(out.flux_change().eq([Exact(&q(sign, 4))]));
        assert!(
            out.potential()
                .eq([Exact(&q(0, 1)), Exact(&q(3 * sign, 1))])
        );
        assert_eq!(out.links()[0].induced(), Exact(&q(-sign, 1)));
        assert_eq!(out.links()[1].induced(), Exact(&q(0, 1)));
        assert_eq!(out.links()[0].heat(), Exact(&q(1, 2)));
        assert_eq!(out.links()[1].heat(), Exact(&q(1, 1)));
        assert!(out.cell_heat().eq([Exact(&q(3, 4)); 2]));
        assert_eq!(out.joule_heat(), Exact(&q(3, 2)));
        assert_eq!(out.source_work(), Exact(&q(5, 2)));
        assert_eq!(out.mechanical_work(), Exact(&q(1, 2)));
        assert_eq!(out.magnetic_before(), Exact(&q(9, 32)));
        assert_eq!(out.magnetic_after(), Exact(&q(25, 32)));

        // Max's equivalent ports recover only the potential. Their work is internal.
        let bias = 8.0 * s;
        let sol = c
            .solve_potential(
                PotentialInputs {
                    electrode_potential: &[],
                    velocity: &[[0.0; 3], [0.0, -s, 0.0]],
                    magnetic_induction: &[[0.0, 0.0, 1.0]; 2],
                    boundary_inflow: &[-bias, bias],
                },
                SolveOptions {
                    tolerance_amperes: 0.0,
                    max_iterations: 1,
                },
            )
            .unwrap();
        assert_eq!(sol.continuity_residual(), &[0.0; 2]);
        assert_eq!(sol.cell_potential().len(), out.potential().len());
        for (&actual, expected) in sol.cell_potential().iter().zip(out.potential()) {
            assert_eq!(Exact(&Q::from_float(actual).unwrap()), expected);
        }
        assert_eq!(out.links().len(), 2);
        assert_eq!(sol.currents().faces().len(), out.links().len());
        for (i, face) in sol.currents().faces().iter().enumerate() {
            let current = face.current() + if i == 0 { bias } else { 0.0 };
            let expected = out.links()[i].current();
            assert_eq!(expected, Exact(&q(2 * sign, 1)));
            assert_eq!(Exact(&Q::from_float(current).unwrap()), expected);
        }
    }
}

#[test]
fn each_winding_must_close_even_at_rest_or_with_opposing_columns() {
    let c = two();
    let m = EddyModel::new(&c, &[&[1, 1]], &[&[0.25]]).unwrap();
    let idle = m
        .state(&[0.0])
        .unwrap()
        .advance(0.25, &[Drive::default(); 2])
        .unwrap();
    assert_eq!(idle.joule_heat, q(0, 1));
    assert_eq!(idle.links[0].current, q(0, 1));
    assert_eq!(
        EddyModel::new(&c, &[&[1, 0]], &[&[0.25]]).unwrap_err(),
        EddyError::OpenWinding {
            winding: 0,
            cell: 0
        }
    );
    assert!(matches!(
        EddyModel::new(&c, &[&[1, 1], &[1, 0], &[-1, 0]], &[&[0.0; 3][..]; 3]),
        Err(EddyError::OpenWinding { winding: 1, .. })
    ));
    let open = network(2, &[(0, 1, 2.0)]);
    assert!(matches!(
        EddyModel::new(&open, &[&[1]], &[&[0.25]]),
        Err(EddyError::OpenWinding { .. })
    ));
}

#[test]
fn mutual_inductance_drives_the_other_component_without_ports() {
    let c = network(5, &[(0, 1, 1.0), (1, 0, 1.0), (2, 3, 1.0), (3, 2, 1.0)]);
    let model = EddyModel::new(
        &c,
        &[&[1, 1, 0, 0], &[0, 0, 1, 1]],
        &[&[1.0, 0.5], &[0.5, 1.0]],
    )
    .unwrap();
    let mut state = model.state(&[0.0, 0.0]).unwrap();
    let mut d = [Drive::default(); 4];
    d[0] = supply(15.0);
    let r = state.advance(1.0, &d).unwrap();
    assert_eq!(r.currents, [q(8, 1), q(-2, 1)]);
    assert_eq!(r.flux_change, [q(7, 1), q(2, 1)]);
    assert_eq!(r.potential, [q(0, 1), q(4, 1), q(0, 1), q(-1, 1), q(0, 1)]);
    assert_eq!(r.cell_heat, [q(16, 1), q(16, 1), q(1, 1), q(1, 1), q(0, 1)]);
    assert_eq!(r.joule_heat, q(34, 1));
    assert_eq!(r.magnetic, [q(0, 1), q(26, 1)]);
    assert_eq!(r.source_work, q(60, 1));
}

#[test]
fn shared_face_heat_uses_the_sum_of_the_signed_loop_currents() {
    let c = network(2, &[(0, 1, 1.0), (1, 0, 1.0), (0, 1, 1.0)]);
    let model =
        EddyModel::new(&c, &[&[1, 1, 0], &[1, 0, -1]], &[&[0.0, 0.0], &[0.0, 0.0]]).unwrap();
    let out = model
        .state(&[0.0; 2])
        .unwrap()
        .advance(1.0, &[supply(3.0), supply(0.0), supply(0.0)])
        .unwrap();
    assert_eq!(out.links[0].current, q(2, 1));
    assert_eq!(out.links[2].current, q(-1, 1));
    assert_eq!(out.links[0].heat, q(4, 1));
    assert_eq!(out.cell_heat, [q(3, 1), q(3, 1)]);
    assert_eq!(out.source_work, q(6, 1));
}

#[test]
fn singular_reciprocal_passive_forms_allow_redundant_windings() {
    let c = two();
    let model = EddyModel::new(&c, &[&[1, 1], &[1, 1]], &[&[0.25, 0.25], &[0.25, 0.25]]).unwrap();
    let r = model
        .state(&[0.5, 1.0])
        .unwrap()
        .advance(0.25, &[supply(4.0), supply(0.0)])
        .unwrap();
    assert_eq!(r.currents, [q(3, 2), q(1, 1)]);
    assert_eq!(r.links[1].current, q(2, 1));
    assert_eq!(r.joule_heat, q(3, 2));
    assert_eq!(r.flux_change, [q(1, 4), q(1, 4)]);
}

#[test]
fn reject_asymmetric_and_indefinite_inductance_even_on_a_null_mode() {
    for l in [
        [[1.0, 1.0], [0.0, 1.0]],
        [[1.0, 2.0], [2.0, 1.0]],
        [[0.0, 1.0], [1.0, 1.0]],
        [[1.0, 0.0], [0.0, -f64::from_bits(1)]],
    ] {
        assert_eq!(
            EddyModel::new(&two(), &[&[1, 1], &[0, 0]], &[&l[0], &l[1]]).unwrap_err(),
            EddyError::Inductance
        );
    }
}

#[test]
fn refuse_malformed_models_and_intervals_without_mutation() {
    let c = two();
    assert!(matches!(
        EddyModel::new(&c, &[], &[]),
        Err(EddyError::Capacity)
    ));
    assert!(matches!(
        EddyModel::new(&c, &[&[1]], &[&[0.25]]),
        Err(EddyError::Shape { .. })
    ));
    assert!(matches!(
        EddyModel::new(&c, &[&[1, 1]], &[&[f64::NAN]]),
        Err(EddyError::NonFinite { .. })
    ));
    let m = EddyModel::new(&c, &[&[1, 1]], &[&[0.25]]).unwrap();
    assert!(m.state(&[]).is_err());
    assert!(m.state(&[f64::INFINITY]).is_err());
    let mut state = m.state(&[1.5]).unwrap();
    let d = [Drive::default(); 2];
    for dt in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        assert_eq!(state.advance(dt, &d), Err(EddyError::Duration));
    }
    assert!(matches!(
        state.advance(1.0, &d[..1]),
        Err(EddyError::Shape { .. })
    ));
    assert!(matches!(
        state.advance(1.0, &[d[0], supply(f64::NAN)]),
        Err(EddyError::NonFinite { index: 1, .. })
    ));
    assert_eq!(state.time().ratio(), &q(0, 1));
    assert!(state.currents().eq([Exact(&q(3, 2))]));
    state.advance(0.25, &d).unwrap();
}

#[test]
fn late_precision_refusal_keeps_the_last_exact_endpoint() {
    let c = network(2, &[(0, 1, 1.0), (1, 0, 1.0)]);
    let m = EddyModel::new(&c, &[&[1, 1]], &[&[1.0]]).unwrap();
    let mut state = m.state(&[1.0]).unwrap();
    let dt = f64::from_bits(1);
    let drive = [Drive::default(); 2];
    // The nth energy has denominator (2^1074 + 1)^(2n), times two.
    for _ in 0..3 {
        state.advance(dt, &drive).unwrap();
    }
    let before: Vec<_> = state.currents().map(|v| v.ratio().clone()).collect();
    let time = state.time().ratio().clone();
    assert_eq!(state.advance(dt, &drive), Err(EddyError::Precision));
    assert!(state.currents().eq(before.iter().map(Exact)));
    assert_eq!(state.time().ratio(), &time);
}

#[test]
fn reject_electrodes_and_excessive_physical_or_reduced_dimensions() {
    let port = Circuit::new(
        vec![1.0],
        1,
        vec![],
        Limits {
            cells: 1,
            electrodes: 1,
            faces: 0,
        },
    )
    .unwrap();
    assert_eq!(
        EddyModel::new(&port, &[], &[]).unwrap_err(),
        EddyError::Electrode
    );
    let oversized = network(MAX_LINKS + 1, &[(0, 1, 1.0), (1, 0, 1.0)]);
    assert_eq!(
        EddyModel::new(&oversized, &[&[1, 1]], &[&[1.0]]).unwrap_err(),
        EddyError::Capacity
    );
    let oversized = network(2, &[(0, 1, 1.0); MAX_LINKS + 1]);
    assert_eq!(
        EddyModel::new(&oversized, &[&[]], &[&[1.0]]).unwrap_err(),
        EddyError::Capacity
    );
    let windings: &[&[i16]] = &[&[1, 1][..]; MAX_LOOPS + 1];
    assert_eq!(
        EddyModel::new(&two(), windings, &[]).unwrap_err(),
        EddyError::Capacity
    );
}

#[test]
fn strong_opposing_voltages_leave_the_exact_residual_drive() {
    let c = two();
    let model = EddyModel::new(&c, &[&[1, 1]], &[&[0.25]]).unwrap();
    let drive = [
        Drive {
            source: f64::MAX,
            motion: 1.0,
        },
        supply(-f64::MAX),
    ];
    let out = model.state(&[0.0]).unwrap().advance(1.0, &drive).unwrap();
    assert_eq!(out.currents, [q(1, 1)]);
    assert_eq!(out.source_work, q(0, 1));
    assert_eq!(out.mechanical_work, q(-1, 2));
    assert_eq!(out.joule_heat, q(3, 8));
}

proptest! {
    #[test]
    fn scalar_loop_matches_the_closed_form_over_successive_intervals(
        a in 1..20_i64, b in 1..20_i64, turns in -4..5_i16, initial in -10..10_i64,
        steps in prop::collection::vec((1..9_i64, -10..10_i64, -10..10_i64), 1..6)
    ) {
        let c = network(2, &[(0, 1, a as f64), (1, 0, b as f64)]);
        let model = EddyModel::new(&c, &[&[turns, turns]], &[&[0.25]]).unwrap();
        let mut state = model.state(&[initial as f64]).unwrap();
        let mut x = q(initial, 1);
        let n = q(i64::from(turns), 1);
        let r = (&n * &n) * (q(1, a) + q(1, b));
        for (ticks, src, mot) in steps {
            let dt = q(ticks, 8);
            let e = q(src + mot, 1) * &n;
            let y = ((q(1, 2) - &dt * &r) * &x + q(2, 1) * &dt * e) / (q(1, 2) + &dt * &r);
            let i = (&x + &y) * &n * q(1, 2);
            let d = [supply(src as f64), Drive { source: 0.0, motion: mot as f64 }];
            let out = state.advance(ticks as f64 / 8.0, &d).unwrap();
            prop_assert_eq!(&out.currents[0], &y);
            prop_assert_eq!(&out.links[1].current, &i);
            prop_assert_eq!(&out.links[0].heat, &(&dt * &i * &i * q(1, a)));
            prop_assert_eq!(&out.mechanical_work, &(-&dt * &i * q(mot, 1)));
            prop_assert_eq!(&out.cell_heat[0] + &out.cell_heat[1], out.joule_heat.clone());
            let delta = (&y * &y - &x * &x) * q(1, 8);
            prop_assert_eq!(out.source_work, out.mechanical_work + out.joule_heat + delta);
            x = y;
        }
    }
}

#[test]
fn resistance_observes_signed_mutual_terms_and_winding_order() {
    let circuit = network(2, &[(0, 1, 2.0), (1, 0, 4.0)]);
    let model =
        EddyModel::new(&circuit, &[&[1, 1], &[-2, -2]], &[&[1.0, 0.0], &[0.0, 2.0]]).unwrap();
    assert_eq!(model.resistance(0, 0), Some(Exact(&q(3, 4))));
    assert_eq!(model.resistance(0, 1), Some(Exact(&q(-3, 2))));
    assert_eq!(model.resistance(1, 0), Some(Exact(&q(-3, 2))));
    assert_eq!(model.resistance(1, 1), Some(Exact(&q(3, 1))));
    assert_eq!(model.resistance(0, 2), None);
    assert_eq!(model.resistance(usize::MAX, 0), None);
}

#[test]
fn sample_rounds_once_even_when_neither_integer_fits_binary64() {
    use num_bigint::BigInt;
    let scale = BigInt::from(1) << 2048_usize;
    let tiny = Q::new(1.into(), scale.clone());
    let halfway = Q::from_float(1.0).unwrap() + Q::from_float(2.0_f64.powi(-53)).unwrap();
    assert_eq!(readout(&halfway), Ok(1.0));
    assert_eq!(readout(&(halfway + &tiny)), Ok(1.0_f64.next_up()));
    assert_eq!(readout(&(-tiny)).unwrap().to_bits(), (-0.0_f64).to_bits());
    assert_eq!(
        readout(&Q::from_integer(scale)),
        Err(ReadoutError::Overflow)
    );
    for d in [0, -1] {
        assert_eq!(
            readout(&Q::new_raw(1.into(), d.into())),
            Err(ReadoutError::Denominator)
        );
    }
    let huge = BigInt::from(1) << MAX_BITS;
    assert_eq!(
        readout(&Q::new_raw(huge.clone(), huge)),
        Err(ReadoutError::Precision)
    );
}

proptest! {
    #[test]
    fn finite_nonzero_samples_round_trip(x in any::<f64>().prop_filter("finite nonzero", |v| v.is_finite() && *v != 0.0)) {
        prop_assert_eq!(readout(&Q::from_float(x).unwrap()).unwrap().to_bits(),x.to_bits());
    }
}

#[test]
fn exact_observations_distinguish_equal_binary64_readouts() {
    let a = q(1, 1);
    let b = &a + Q::new(1.into(), num_bigint::BigInt::from(1) << 54);
    assert_eq!(Exact(&a).to_f64(), Exact(&b).to_f64());
    assert!(Exact(&a) < Exact(&b));
    assert_ne!(
        Exact(&a).to_signed_bytes_le(),
        Exact(&b).to_signed_bytes_le()
    );
    assert_eq!(
        Exact(&q(-129, 128)).to_signed_bytes_le(),
        (vec![127, 255], vec![128, 0])
    );
}

proptest! {
    #[test]
    fn observation_parts_preserve_sign_and_exact_value(n in any::<i128>(), d in 1..=u128::MAX) {
        use num_bigint::BigInt;
        let original = Q::new(n.into(), d.into());
        let (num,den) = Exact(&original).to_signed_bytes_le();
        let numerator = BigInt::from_signed_bytes_le(&num);
        let denominator = BigInt::from_signed_bytes_le(&den);
        prop_assert_eq!(&numerator, original.numer());
        prop_assert_eq!(&denominator, original.denom());
        prop_assert_eq!(Q::new(numerator, denominator), original);
    }
}
