//! Currents that a caller drives, against exact waves and the work that they do.
use std::f64::consts::PI;

use max::Axis;
use max::field::{Domain, Ends, FieldError, Initial, Maxwell, Medium, Setup, StepError, TimeStep};

use crate::{
    bits, driven, fields, medium, noise, physics::assert_second_order, setup, still, uniform,
};

/// A strip along x that is open at both ends, with `n` cells to a metre.
fn strip(length: f64, n: usize) -> Setup<2> {
    let cells = (length * n as f64).round() as usize;
    let strip = Domain::new([length, 1.0], [Ends::Open, Ends::Periodic]);
    // The speed of light is one half.
    setup(strip, [cells, 1]).with_step(TimeStep::Fixed(1.0 / n as f64))
}

/// A current of one ampere per metre of its width, in the edges at `x`.
fn sheet(x: f64, n: usize) -> impl Fn(Axis, [f64; 2]) -> f64 {
    move |_, position| {
        let n = n as f64;
        if (position[0] - x).abs() < 0.25 / n {
            n
        } else {
            0.0
        }
    }
}

#[test]
fn a_sheet_of_current_sends_half_of_its_field_each_way() {
    let pulse = |t: f64| (-(t - 2.0).powi(2) * 8.0).exp();
    let errors = [16, 32, 64].map(|n| {
        let setup = strip(3.0, n);
        let mut solver = Maxwell::tm(&setup, uniform, still()).unwrap();
        let antenna = solver.antenna(sheet(1.0, n)).unwrap();
        let mut worst = 0.0_f64;
        while solver.time() < 5.0 {
            let middle = solver.time() + 0.5 * solver.dt();
            solver.drive(&antenna, pulse(middle)).unwrap();
            for i in 0..=3 * n {
                let distance = (i as f64 / n as f64 - 1.0).abs();
                // An impedance of 2.5 ohms, and half of the current for each side.
                let exact = -0.5 * 2.5 * pulse(solver.time() - distance / 0.5);
                let found = solver.electric(Axis::Z, [i, 0]).unwrap();
                worst = worst.max((found - exact).abs());
            }
        }
        worst
    });
    assert_second_order(errors, 2e-2);
}

#[test]
fn a_driven_field_enters_a_conductor_to_its_skin_depth() {
    // In the steady state `exp(-kappa x)` with `kappa² = -omega² ε μ + i omega μ σ`.
    let (omega, sigma) = (2.0 * PI, 40.0);
    let (epsilon, mu) = (medium().permittivity(), medium().permeability());
    let square = [-omega * omega * epsilon * mu, omega * mu * sigma];
    let magnitude = square[0].hypot(square[1]);
    let decay = (0.5 * (magnitude + square[0])).sqrt();
    let turn = (0.5 * (magnitude - square[0])).sqrt();
    assert!((decay / (omega * mu * sigma / 2.0).sqrt() - 1.0).abs() < 0.1);

    let errors = [80, 160, 320].map(|n| {
        let setup = strip(1.0, n);
        // A whole number of steps to a period of one second.
        let setup = setup.with_step(TimeStep::Fixed(0.8 / n as f64));
        let media = |[x, _]: [f64; 2]| {
            let sigma = if x > 0.5 { sigma } else { 0.0 };
            medium().with_conductivity(sigma).unwrap()
        };
        let mut solver = Maxwell::tm(&setup, media, still()).unwrap();
        let antenna = solver.antenna(sheet(0.25, n)).unwrap();
        let period = n * 5 / 4;
        // The first harmonic at two depths, over the last period of ten. The current
        // comes up slowly over five, as what a jump leaves behind takes long to leave.
        let depths = [0.525, 0.625].map(|x| (x * n as f64).round() as usize);
        let mut harmonics = [[0.0; 2]; 2];
        for step in 0..10 * period {
            let phase = 2.0 * PI * (step as f64 + 0.5) / period as f64;
            let rise = (0.05 * phase).min(0.5 * PI).sin().powi(2);
            solver.drive(&antenna, rise * phase.sin()).unwrap();
            if step >= 9 * period {
                let (sine, cosine) = (omega * solver.time()).sin_cos();
                for (harmonic, i) in harmonics.iter_mut().zip(depths) {
                    let field = solver.electric(Axis::Z, [i, 0]).unwrap();
                    harmonic[0] += field * cosine;
                    harmonic[1] += field * sine;
                }
            }
        }
        let [near, far] = harmonics.map(|[c, s]| (c.hypot(s), s.atan2(c)));
        let distance = (depths[1] - depths[0]) as f64 / n as f64;
        let found = [
            (near.0 / far.0).ln() / distance,
            (far.1 - near.1).rem_euclid(2.0 * PI) / distance,
        ];
        ((found[0] - decay).hypot(found[1] - turn)) / decay
    });
    assert_second_order(errors, 1e-2);
}

#[test]
fn work_accounts_for_the_energy_of_every_kind_of_box() {
    let (mut j, mut m, mut amplitude) = (noise(1.0), noise(1.0), noise(3.0));
    for ends in [Ends::Periodic, Ends::Conducting, Ends::Open] {
        for varied in [false, true] {
            let setup = setup(Domain::new([1.0, 1.1, 0.9], [ends; 3]), [5, 4, 6]);
            let media = |_| {
                if varied {
                    let medium = Medium::new(1.5 + m(), 1.5 + m()).unwrap();
                    medium.with_conductivity(0.1 * (1.0 + m())).unwrap()
                } else {
                    medium()
                }
            };
            let mut solver = Maxwell::new(&setup, media, still()).unwrap();
            // Some rows without a current.
            let antenna = solver
                .antenna(|_, [x, _, _]| if x < 0.5 { j() } else { 0.0 })
                .unwrap();
            let (mut gains, mut most) = (0.0, 0.0_f64);
            for _ in 0..500 {
                let energy = solver.drive(&antenna, amplitude()).unwrap().energy();
                most = most.max(energy.after());
                assert!(energy.residual().abs() < 1e-11 * most, "{energy:?}");
                gains += energy.work() - energy.heat() - energy.outflow();
            }
            assert!(most > 1e-3);
            assert!((solver.energy() - gains).abs() < 1e-10 * most);
            assert_eq!(solver.max_net_flux(), 0.0);
        }
    }
}

#[test]
fn a_steady_current_counts_by_the_volume_that_is_in_the_box() {
    // The field ends up uniform, as nothing induces another, and the openings take up
    // all of the current: its density times the area is the field over the impedance
    // times the perimeter. Edges in openings count for half and in corners for a
    // quarter, on any grid.
    let (width, height) = (1.0, 0.6);
    let setup = setup(Domain::open([width, height]), [5, 4]);
    let mut solver = Maxwell::tm(&setup, uniform, still()).unwrap();
    let density = 3.0;
    let antenna = solver.antenna(|_, _| density).unwrap();
    for _ in 0..2000 {
        solver.drive(&antenna, 1.0).unwrap();
    }
    let field = -2.5 * density * width * height / (2.0 * (width + height));
    for cell in crate::indices([5, 4]) {
        let found = solver.electric(Axis::Z, cell).unwrap();
        assert!((found / field - 1.0).abs() < 1e-11, "{found} {field}");
    }
    let energy = solver.drive(&antenna, 1.0).unwrap().energy();
    let work = -field * density * width * height * solver.dt();
    assert!((energy.work() / work - 1.0).abs() < 1e-11, "{energy:?}");
    assert!((energy.outflow() / work - 1.0).abs() < 1e-11, "{energy:?}");
}

#[test]
fn an_antenna_at_rest_is_a_plain_step() {
    let mut e = noise(1.0);
    let setup = setup(Domain::open([1.0; 3]), [4; 3]);
    let mut one = Maxwell::new(&setup, uniform, driven(|_, _| e())).unwrap();
    let mut other = one.try_clone().unwrap();
    let antenna = one.antenna(|_, _| 1.0).unwrap();
    let none = one.antenna(|_, _| 0.0).unwrap();
    for _ in 0..50 {
        let rest = one.step().unwrap();
        assert_eq!(rest.energy().work(), 0.0);
        other.drive(&antenna, 0.0).unwrap();
        assert_eq!(bits(&fields(&one)), bits(&fields(&other)));
        one.step().unwrap();
        other.drive(&none, 1e300).unwrap();
        assert_eq!(bits(&fields(&one)), bits(&fields(&other)));
    }
}

#[test]
fn a_current_that_a_step_could_not_take_changes_nothing() {
    let setup = setup(Domain::cavity([1.0; 2]), [6; 2]);
    let mut solver = Maxwell::te(&setup, uniform, driven(|_, _| 1.0)).unwrap();
    let antenna = solver.antenna(|axis, _| if axis == Axis::Y { -2.0 } else { 0.0 });
    let antenna = antenna.unwrap();
    let before = bits(&fields(&solver));
    let refused = solver.drive(&antenna, 1e9).unwrap_err();
    let StepError::Current {
        axis: Axis::Y,
        largest: 2e9,
        limit,
    } = refused
    else {
        panic!("{refused:?}");
    };
    let above = (0.5 * limit).next_up();
    for (amplitude, largest) in [(-above, 2.0 * above), (f64::MAX, f64::INFINITY)] {
        let refused = solver.drive(&antenna, amplitude).unwrap_err();
        let expected = StepError::Current {
            axis: Axis::Y,
            largest,
            limit,
        };
        assert_eq!(refused, expected);
    }
    for amplitude in [f64::INFINITY, f64::NAN] {
        let refused = solver.drive(&antenna, amplitude).unwrap_err();
        assert_eq!(refused, StepError::Amplitude);
    }
    assert_eq!(bits(&fields(&solver)), before);
    assert_eq!(solver.steps(), 0);
    // The largest that it takes keeps the net flux at zero, as does what follows.
    solver.drive(&antenna, 0.5 * limit).unwrap();
    assert_eq!(solver.max_net_flux(), 0.0);
}

#[test]
fn a_driven_corner_counts_the_conductor_both_sheets_and_signed_work_once() {
    let setup = setup(Domain::open([1.0; 2]), [1; 2]).with_step(TimeStep::Fixed(0.5));
    let medium = Medium::new(1.0, 1.0)
        .unwrap()
        .with_conductivity(8.0)
        .unwrap();
    // Each of the four corners has a quarter of the volume, 2 S/m of bulk
    // conductivity and two sheets of 0.5 S/m. The initial field is 1 V/m.
    for (amplitude, field, heat, outflow, work) in [
        (2.0, -0.75, 0.0625, 0.03125, -0.125),
        (-2.0, -0.25, 0.5625, 0.28125, 0.375),
    ] {
        let mut solver = Maxwell::tm(&setup, |_| medium, driven(|_, _| 1.0)).unwrap();
        let antenna = solver.antenna(|_, _| 1.0).unwrap();
        let energy = solver.drive(&antenna, amplitude).unwrap().energy();
        for corner in crate::indices([2; 2]) {
            assert_eq!(solver.electric(Axis::Z, corner), Some(field));
        }
        assert_eq!(energy.before(), 0.5);
        assert_eq!(energy.after(), 0.5 * field * field);
        assert_eq!(energy.heat(), heat);
        assert_eq!(energy.outflow(), outflow);
        assert_eq!(energy.work(), work);
        assert_eq!(energy.residual(), 0.0);
    }
}

#[test]
fn work_in_an_extreme_conductor_accounts_for_the_heat() {
    // The current changes the field by far more than there is of it, but for the
    // conductor, in which the old and the new field nearly cancel.
    let setup = setup(Domain::periodic([1.0; 2]), [1; 2])
        .with_step(TimeStep::Fixed(0.5))
        .with_max_induction(1.0)
        .unwrap();
    let field = 2.0_f64.powi(-30);
    for conductivity in [1.0, 1e5, 1e10, 1e20, 1e40] {
        let medium = Medium::new(1.0, 1.0).unwrap();
        let medium = |_| medium.with_conductivity(conductivity).unwrap();
        let mut solver = Maxwell::tm(&setup, medium, driven(|_, _| field)).unwrap();
        let antenna = solver.antenna(|_, _| 1.0).unwrap();
        let energy = solver.drive(&antenna, -1.0).unwrap().energy();
        // `(4 + σ) (E' + E) / 2 = 4 E - J`, with `J` of -1 A/m² and 2 ε / dt of 4 S/m.
        let twice = 2.0 * (4.0 * field + 1.0) / (4.0 + conductivity);
        assert!(
            (energy.work() / (0.25 * twice) - 1.0).abs() < 1e-14,
            "{energy:?}"
        );
        let largest = energy.before().max(energy.after()).max(energy.work());
        assert!(
            energy.residual().abs() < 1e-14 * largest,
            "{conductivity} {energy:?}"
        );
    }
}

#[test]
fn a_limit_too_small_for_f64_admits_no_current() {
    // The limit is `1.5 * 2^-1074` A/m², which would round up to twice the least number.
    let two = |power| 2.0_f64.powi(power);
    let setup = setup(Domain::periodic([two(63); 3]), [2; 3])
        .with_step(TimeStep::Fixed(two(21)))
        .with_max_induction(1.5 * two(-93))
        .unwrap();
    let medium = Medium::new(two(-1000), two(920)).unwrap();
    let mut solver = Maxwell::new(&setup, |_| medium, still()).unwrap();
    let antenna = solver.antenna(|_, _| 1.0).unwrap();
    for bits in [1, 2, 3] {
        let refused = solver.drive(&antenna, f64::from_bits(bits));
        assert!(
            matches!(refused, Err(StepError::Current { limit: 0.0, .. })),
            "{refused:?}"
        );
    }
    assert_eq!(solver.drive(&antenna, 0.0).unwrap().energy().after(), 0.0);
}

#[test]
fn a_current_that_rounds_to_zero_does_not_pass_a_limit_of_zero() {
    // Its impulse would be `2^47` Wb, where the fluxes are exact up to `2^44`.
    let two = |power| 2.0_f64.powi(power);
    let setup = setup(Domain::periodic([two(81); 3]), [2; 3])
        .with_step(TimeStep::Fixed(two(21)))
        .with_max_induction(two(-120))
        .unwrap();
    let medium = Medium::new(two(-1000), two(920)).unwrap();
    let first = |along: Axis| {
        move |axis: Axis, x: [f64; 3]| {
            axis == along
                && x[(axis.index() + 1) % 3] == 0.0
                && x[(axis.index() + 2) % 3] == 0.0
                && x[axis.index()] < two(80)
        }
    };
    let initial = Initial {
        electric: |_, _| 0.0,
        potential: |axis, x| {
            if first(Axis::Y)(axis, x) {
                two(-88)
            } else {
                0.0
            }
        },
    };
    let mut solver = Maxwell::new(&setup, |_| medium, initial).unwrap();
    let weak = |axis, x| {
        if first(Axis::X)(axis, x) {
            two(-1000)
        } else {
            0.0
        }
    };
    let antenna = solver.antenna(weak).unwrap();
    let before = bits(&fields(&solver));
    for amplitude in [two(-75), -two(-75), two(-74), two(-900), 1.0] {
        let refused = solver.drive(&antenna, amplitude);
        assert!(
            matches!(
                refused,
                Err(StepError::Current {
                    axis: Axis::X,
                    limit: 0.0,
                    ..
                })
            ),
            "{amplitude:e}: {refused:?}"
        );
    }
    assert_eq!(before, bits(&fields(&solver)));
    // No current is within every limit.
    let nothing = solver.antenna(|_, _| 0.0).unwrap();
    solver.drive(&nothing, 1.0).unwrap();
    solver.drive(&antenna, 0.0).unwrap();
    assert_eq!(solver.max_net_flux(), 0.0);
}

#[test]
fn the_least_density_drives_edges_in_openings_too() {
    // One cell has only edges where two openings meet, and four have every kind.
    for cells in [1, 2] {
        let setup = setup(Domain::open([1.0; 2]), [cells; 2]);
        let run = |density: f64, amplitude: f64| {
            let mut solver = Maxwell::tm(&setup, uniform, still()).unwrap();
            let antenna = solver.antenna(|_, _| density).unwrap();
            let energy = solver.drive(&antenna, amplitude).unwrap().energy();
            let mut seen = fields(&solver);
            seen.extend([energy.after(), energy.outflow(), energy.work()]);
            seen
        };
        let large = 2.0_f64.powi(1000);
        let least = run(1e-307, large);
        assert!(least.iter().all(|value| value.is_finite()));
        assert!(least.last() > Some(&0.0));
        assert_eq!(bits(&least), bits(&run(1e-307 * large, 1.0)));
        // One below that counts as zero wherever it is.
        let none = run(1e-307_f64.next_down(), large);
        assert!(none.iter().all(|&value| value == 0.0));
    }
}

#[test]
fn work_is_finite_for_every_pair_of_a_density_and_an_amplitude() {
    // Half a step times the volume is `2^1023`, and the current `2^-51` A/m².
    let two = |power| 2.0_f64.powi(power);
    let setup = setup(Domain::periodic([two(250); 3]), [1; 3])
        .with_step(TimeStep::Fixed(two(274)))
        .with_max_induction(two(-3))
        .unwrap();
    let medium = Medium::new(two(265), two(-180)).unwrap();
    let run = |density: f64, amplitude: f64| {
        let mut solver = Maxwell::new(&setup, |_| medium, still()).unwrap();
        let along_x = |axis, _: [f64; 3]| if axis == Axis::X { density } else { 0.0 };
        let antenna = solver.antenna(along_x).unwrap();
        solver.drive(&antenna, amplitude).unwrap().energy()
    };
    let plain = run(1.0, two(-51));
    assert!(plain.after() > two(900));
    assert_eq!(plain.work(), plain.after());
    assert_eq!(plain, run(two(-1000), two(949)));
    assert_eq!(plain, run(two(900), two(-951)));
    // A density as small as this counts as zero.
    let none = run(f64::from_bits(1), two(1023));
    assert_eq!([none.after(), none.work()], [0.0; 2]);
}

#[test]
fn a_weak_current_is_not_lost_beside_a_strong_one() {
    let two = |power| 2.0_f64.powi(power);
    let setup = setup(Domain::periodic([1.0; 3]), [1; 3])
        .with_step(TimeStep::Fixed(two(-200)))
        .with_max_induction(1.0)
        .unwrap();
    let medium = Medium::new(1.0, 1.0).unwrap();
    let mut solver = Maxwell::new(&setup, |_| medium, still()).unwrap();
    let densities = [two(398), two(-700), 0.0];
    let antenna = solver.antenna(|axis, _| densities[axis.index()]).unwrap();
    solver.drive(&antenna, 1.0).unwrap();
    for (axis, field) in Axis::ALL.into_iter().zip([-two(198), -two(-900), 0.0]) {
        assert_eq!(solver.electric(axis, [0; 3]), Some(field));
    }
}

#[test]
fn an_antenna_works_only_where_its_edges_are() {
    let flat = setup(Domain::cavity([1.0; 2]), [6; 2]);
    let mut solver = Maxwell::tm(&flat, uniform, still()).unwrap();
    let mut others = vec![Maxwell::te(&flat, uniform, still()).unwrap()];
    for setup in [
        setup(flat.domain(), [6, 5]),
        setup(Domain::cavity([1.5, 1.0]), flat.cells()),
        // With the same spacing, which is rounded.
        setup(Domain::cavity([1.0_f64.next_down(), 1.0]), flat.cells()),
        setup(
            Domain::new([1.0; 2], [Ends::Open, Ends::Conducting]),
            flat.cells(),
        ),
    ] {
        others.push(Maxwell::tm(&setup, uniform, still()).unwrap());
    }
    for other in others {
        let foreign = other.antenna(|_, _| 1.0).unwrap();
        let refused = solver.drive(&foreign, 1e-3).unwrap_err();
        assert_eq!(refused, StepError::Antenna);
    }
    // Between walls one cell apart there are no edges, which is no mismatch.
    let thin = setup(flat.domain(), [1, 6]);
    let mut thin = Maxwell::tm(&thin, uniform, still()).unwrap();
    let antenna = thin.antenna(|_, _| 1.0).unwrap();
    assert_eq!(thin.drive(&antenna, 1.0).unwrap().energy().work(), 0.0);
    // The time step and the media may differ.
    let slower = flat.with_step(TimeStep::Fixed(1e-3));
    let other = Maxwell::tm(&slower, |_| Medium::new(3.0, 2.0).unwrap(), still()).unwrap();
    solver
        .drive(&other.antenna(|_, _| 1.0).unwrap(), 1e-3)
        .unwrap();
    for density in [f64::NAN, f64::INFINITY] {
        let refused = solver.antenna(|_, _| density).err();
        assert_eq!(refused, Some(FieldError::Current { axis: Axis::Z }));
    }
}

#[test]
fn a_current_may_be_an_extreme_density_times_an_extreme_amplitude() {
    let setup = setup(Domain::cavity([8.0, 8.0]), [4, 4]);
    let metal = |[x, _]: [f64; 2]| {
        let conductivity = if x < 4.0 { 0.0 } else { 0.5 };
        medium().with_conductivity(conductivity).unwrap()
    };
    let run = |shift: i32| {
        let two = |exponent: i32| 2_f64.powi(exponent / 2) * 2_f64.powi(exponent / 2);
        let mut seen = Vec::new();
        for mut solver in [
            Maxwell::tm(&setup, uniform, still()).unwrap(),
            Maxwell::tm(&setup, metal, still()).unwrap(),
        ] {
            // Whole multiples of a power of two, none of which loses a digit.
            let density = |_, [x, y]: [f64; 2]| (x - y) * two(-shift - 10);
            let antenna = solver.antenna(density).unwrap();
            for _ in 0..4 {
                let energy = solver.drive(&antenna, 1.5 * two(shift)).unwrap().energy();
                seen.extend([energy.after(), energy.heat(), energy.work()]);
            }
            seen.extend(fields(&solver));
        }
        bits(&seen)
    };
    let plain = run(0);
    assert_eq!(plain, run(1000));
    assert_eq!(plain, run(-1030));
}
