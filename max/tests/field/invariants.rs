use std::array::from_fn;

use max::Axis;
use max::field::{Domain, Ends, Initial, Maxwell, Medium, Setup, StepError, TimeStep};

use crate::{driven, fields, indices, medium, noise, setup, uniform};

const MIXED: [Ends; 3] = [Ends::Periodic, Ends::Conducting, Ends::Periodic];

/// Steps from noise in every edge, the hardest field for both invariants.
fn conserve<const D: usize>(mut solver: Maxwell<D>, steps: usize) {
    let start = solver.energy();
    assert!(start > 0.0);
    let mut largest = 0.0_f64;
    for step in 1..=steps {
        let before = solver.energy();
        let report = solver.step().unwrap();
        assert_eq!(report.step(), step as u64);
        assert_eq!(report.time(), step as f64 * solver.dt());
        assert_eq!(report.energy().before(), before);
        assert_eq!(report.energy().after(), solver.energy());
        largest = largest.max(report.energy().residual().abs());
        if step % 64 == 0 {
            assert_eq!(solver.max_net_flux(), 0.0);
        }
    }
    assert_eq!(solver.max_net_flux(), 0.0);
    assert!(largest < 1e-13 * start, "one step: {:e}", largest / start);
    let drift = solver.energy() / start - 1.0;
    assert!(drift.abs() < 2e-12, "{steps} steps: {drift:e}");
    let magnetic = Axis::ALL
        .into_iter()
        .any(|axis| solver.induction(axis, [1; D]) != Some(0.0));
    assert!(magnetic, "there has to be flux to conserve");
}

#[test]
fn noise_in_a_box_keeps_net_flux_at_zero_and_energy_constant() {
    let lengths = [1.0, 0.7, 2.3];
    let ends = [[Ends::Periodic; 3], [Ends::Conducting; 3], MIXED];
    for ends in ends {
        let (mut e, mut a) = (noise(1.0), noise(0.1));
        let initial = Initial {
            electric: |_, _: [f64; 3]| e(),
            potential: |_, _: [f64; 3]| a(),
        };
        let setup = setup(Domain::new(lengths, ends), [7, 10, 9]);
        conserve(Maxwell::new(&setup, uniform, initial).unwrap(), 2000);
    }
}

#[test]
fn noise_in_a_plane_keeps_net_flux_at_zero_and_energy_constant() {
    for ends in [
        [Ends::Periodic; 2],
        [Ends::Conducting; 2],
        [Ends::Conducting, Ends::Periodic],
    ] {
        let setup = setup(Domain::new([1.0, 2.3], ends), [16, 23]);
        let (mut e, mut a) = (noise(1.0), noise(0.1));
        let mut initial = Initial {
            electric: |_, _: [f64; 2]| e(),
            potential: |_, _: [f64; 2]| a(),
        };
        conserve(
            Maxwell::tm(
                &setup,
                uniform,
                Initial {
                    electric: &mut initial.electric,
                    potential: &mut initial.potential,
                },
            )
            .unwrap(),
            2000,
        );
        conserve(Maxwell::te(&setup, uniform, initial).unwrap(), 2000);
    }
}

/// Spacings and time step of a box, and `size` times the most from which a step may
/// start along each axis, in V/m.
fn limits(setup: &Setup<3>, size: f64) -> (f64, [f64; 3]) {
    let dt = Maxwell::new(setup, uniform, driven(|_, _| 0.0))
        .unwrap()
        .dt();
    let h: [f64; 3] = from_fn(|b| setup.domain().lengths[b] / setup.cells()[b] as f64);
    let area = (h[0] * h[1]).max(h[1] * h[2]).max(h[2] * h[0]);
    (
        dt,
        h.map(|h| size * setup.max_induction() * area / (h * dt)),
    )
}

#[test]
fn a_step_from_the_largest_admitted_fields_is_exact() {
    // Every edge at its limit with a random sign, as close to the stability limit as a
    // step gets. A quarter of `dt E` as the potential leaves all fluxes within the
    // bound, both now and half a step later.
    let setup = setup(Domain::periodic([1.8, 1.5, 2.1]), [6, 5, 7])
        .with_step(TimeStep::Cfl(1.0_f64.next_down()));
    let (dt, limit) = limits(&setup, 0.999);
    let mut sign = noise(1.0);
    for _ in 0..20 {
        let signs: Vec<f64> = (0..3 * 6 * 5 * 7).map(|_| sign().signum()).collect();
        let mut edges = signs.iter().zip(0_usize..);
        let mut again = edges.clone();
        let initial = Initial {
            electric: |axis: Axis, _: [f64; 3]| limit[axis.index()] * edges.next().unwrap().0,
            potential: |axis: Axis, _: [f64; 3]| {
                0.25 * dt * limit[axis.index()] * again.next().unwrap().0
            },
        };
        let mut solver = Maxwell::new(&setup, uniform, initial).unwrap();
        assert_eq!(solver.max_net_flux(), 0.0);
        solver.step().unwrap();
        assert_eq!(solver.max_net_flux(), 0.0);
        // The step has gone past the limits, and the next is refused.
        let after = fields(&solver);
        assert!(solver.step().is_err());
        assert_eq!(fields(&solver), after);
        assert_eq!((solver.steps(), solver.max_net_flux()), (1, 0.0));
    }
}

#[test]
fn fluxes_past_the_bound_after_the_first_half_step_are_refused_and_exact() {
    // Without a potential, on a grid with unequal spacings.
    let setup = setup(Domain::periodic([1.0, 2.0, 8.0]), [6, 5, 7])
        .with_step(TimeStep::Cfl(1.0_f64.next_down()));
    let (_, limit) = limits(&setup, 0.999);
    let mut sign = noise(1.0);
    let initial = driven(|axis, _| limit[axis.index()].copysign(sign()));
    let mut solver = Maxwell::new(&setup, uniform, initial).unwrap();
    let before = fields(&solver);
    let refused = solver.step();
    assert!(
        matches!(refused, Err(StepError::Induction { .. })),
        "{refused:?}"
    );
    assert_eq!(fields(&solver), before);
    assert_eq!((solver.steps(), solver.max_net_flux()), (0, 0.0));
}

#[test]
fn the_bound_applies_half_a_step_ahead_of_what_is_shown() {
    let setup = setup(Domain::periodic([2.0, 1.0]), [2, 1])
        .with_step(TimeStep::Fixed(0.5))
        .with_max_induction(1.0)
        .unwrap();
    let medium = Medium::new(1.0, 1.0).unwrap();
    let initial = Initial {
        electric: |_, [x, _]: [f64; 2]| if x > 0.0 { 1.5 } else { -1.5 },
        potential: |_, [x, _]: [f64; 2]| if x > 0.0 { -0.5 } else { 0.5 },
    };
    let mut solver = Maxwell::tm(&setup, |_| medium, initial).unwrap();
    assert_eq!(solver.induction(Axis::Y, [0, 0]).map(f64::abs), Some(1.0));
    assert_eq!(solver.induction(Axis::Y, [1, 0]).map(f64::abs), Some(1.0));
    let (axis, largest) = (Axis::Y, 1.75);
    let refused = Err(StepError::Induction { axis, largest });
    assert_eq!(solver.step(), refused);
}

#[test]
fn energy_is_in_joules_whatever_the_volume_of_a_cell() {
    // Uniform fields, so `ε E² / 2` times a volume of four, and the same with a
    // magnetic field that alternates between the cells.
    let setup = setup(Domain::periodic([2.0, 2.0]), [1, 1]);
    let medium = Medium::new(1.0, 1.0).unwrap();
    let solver = Maxwell::tm(&setup, |_| medium, driven(|_, _| 1.0)).unwrap();
    assert_eq!(solver.energy(), 2.0);

    // Two cells of 1 m by 3 m by 4 m, with an induction along z of plus and minus 4 T.
    let setup = self::setup(Domain::periodic([2.0, 3.0, 4.0]), [2, 1, 1]);
    let medium = Medium::new(1.0, 0.5).unwrap();
    let initial = Initial {
        electric: |_, _: [f64; 3]| 0.0,
        potential: |axis, [x, ..]: [f64; 3]| match axis {
            Axis::Y if x > 0.0 => 2.0,
            Axis::Y => -2.0,
            _ => 0.0,
        },
    };
    let solver = Maxwell::new(&setup, |_| medium, initial).unwrap();
    assert_eq!(solver.induction(Axis::Z, [0; 3]), Some(4.0));
    assert_eq!(solver.induction(Axis::Z, [1, 0, 0]), Some(-4.0));
    assert_eq!(solver.energy(), 2.0 * 12.0 * 4.0 * 4.0 / (2.0 * 0.5));
}

#[test]
fn an_impulse_that_leaves_no_flux_shows_no_induction() {
    // Of the two spacings one is so small that every impulse rounds to zero, though
    // over the small faces it would come to 2 T.
    let setup = setup(Domain::periodic([2.0_f64.powi(-59), 2.0]), [2, 2])
        .with_step(TimeStep::Fixed(2.0_f64.powi(-61)))
        .with_max_induction(1.0)
        .unwrap();
    let medium = Medium::new(1.0, 1.0).unwrap();
    let half = driven(|_, [x, _]: [f64; 2]| if x > 0.0 { 8.0 } else { 0.0 });
    let mut solver = Maxwell::tm(&setup, |_| medium, half).unwrap();
    for _ in 0..3 {
        for cell in indices([2, 2]) {
            assert_eq!(solver.induction(Axis::Y, cell), Some(0.0));
        }
        solver.step().unwrap();
    }
}

#[test]
fn a_small_field_has_its_energy_where_its_square_would_be_zero() {
    let setup = setup(Domain::periodic([1.0; 2]), [1; 2])
        .with_step(TimeStep::Fixed(0.5))
        .with_max_induction(1.0)
        .unwrap();
    let medium = Medium::new(2.0_f64.powi(1000), 2.0_f64.powi(-1000)).unwrap();
    let small = driven(|_, _| 2.0_f64.powi(-538));
    let mut solver = Maxwell::tm(&setup, |_| medium, small).unwrap();
    let energy = 2.0_f64.powi(-77);
    assert_eq!(solver.energy(), energy);
    assert_eq!(solver.step().unwrap().energy().after(), energy);
}

#[test]
fn alternating_fields_attain_the_courant_bound_at_openings_and_seams() {
    for mask in 0..8 {
        let ends = from_fn(|a| {
            if mask & (1 << a) == 0 {
                Ends::Open
            } else {
                Ends::Periodic
            }
        });
        let cells = ends.map(|end| if end == Ends::Open { 1 } else { 2 });
        let lengths = from_fn(|a| cells[a] as f64 * [1.0, 0.5, 0.5][a]);
        let setup = setup(Domain::new(lengths, ends), cells).with_step(TimeStep::Fixed(0.25));
        let volume: f64 = lengths.iter().product();
        let medium = |_: [f64; 3]| Medium::new(1.0, 1.0).unwrap();

        // The inverse spacings are (1, 2, 2). A transverse mode loses
        // dt² * 9 of its electric energy to the staggered correction.
        // A parallel mode has no correction. The centered induction is zero.
        for (amplitude, density) in [
            ([2.0, -1.0, 0.0], 0.5 * 5.0 * (1.0 - 9.0 / 16.0)),
            ([1.0, 2.0, 2.0], 0.5 * 9.0),
        ] {
            let initial = driven(|a, x: [f64; 3]| {
                // Alternate along the edge too, so all three components
                // reverse together in the next cell.
                let odd = (x[0] >= 1.0) ^ (x[1] >= 0.5) ^ (x[2] >= 0.5);
                if odd {
                    -amplitude[a.index()]
                } else {
                    amplitude[a.index()]
                }
            });
            let solver = Maxwell::new(&setup, medium, initial).unwrap();
            assert_eq!(solver.energy(), density * volume, "{ends:?} {amplitude:?}");
        }
    }
}

#[test]
fn energies_that_almost_cancel_are_right_to_the_rounding_of_their_parts() {
    // The electric field alternates from cell to cell, and the time step is so close to
    // the stability limit that the magnetic part takes away all but `margin` of its
    // energy. What is left is less than the rounding of the flux.
    let setup = setup(Domain::periodic([2.0, 2.0]), [2, 2]);
    let limit = 0.5_f64.sqrt();
    let dt = limit * (1.0 - 1e-11);
    let setup = setup
        .with_step(TimeStep::Fixed(dt))
        .with_max_induction(1.0)
        .unwrap();
    let medium = |_: [f64; 2]| Medium::new(1.0, 1.0).unwrap();
    let alternating = driven(|_, [x, y]: [f64; 2]| if x == y { 1e-5 } else { -1e-5 });
    let mut solver = Maxwell::tm(&setup, medium, alternating).unwrap();
    // Of four cells of one cubic metre.
    let electric = 0.5 * 1e-10 * 4.0;
    let margin = 1.0 - (dt / limit).powi(2);
    assert!(margin > 0.0 && margin < 3e-11);
    let right = |energy: f64| (energy - margin * electric).abs() < 2e-9 * electric;
    assert!(right(solver.energy()), "{:e}", solver.energy());
    for _ in 0..1000 {
        let energy = solver.step().unwrap().energy();
        assert!(right(energy.after()), "{energy:?}");
    }
    assert_eq!(solver.max_net_flux(), 0.0);
}

#[test]
fn equal_solvers_step_to_equal_bits() {
    let metal = |[x, ..]: [f64; 3]| medium().with_conductivity(x).unwrap();
    for media in [uniform, metal as fn([f64; 3]) -> Medium] {
        let start = || {
            let mut e = noise(1.0);
            let setup = setup(Domain::cavity([1.0, 1.0, 1.0]), [6, 6, 6]);
            Maxwell::new(&setup, media, driven(move |_, _| e())).unwrap()
        };
        let (mut one, mut two) = (start(), start());
        for _ in 0..50 {
            assert_eq!(one.step(), two.step());
        }
        let mut copy = one.try_clone().unwrap();
        for _ in 0..50 {
            assert_eq!(one.step(), copy.step());
            two.step().unwrap();
        }
        assert_eq!(crate::bits(&fields(&one)), crate::bits(&fields(&two)));
        assert_eq!(crate::bits(&fields(&one)), crate::bits(&fields(&copy)));
    }
}
