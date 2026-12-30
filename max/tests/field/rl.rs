//! The lumped inductor stores energy independently of the field grid.
use max::Axis;
use max::field::{Domain, Ends, FieldError, Maxwell, Medium, RlPort, StepError, TimeStep};

use crate::{bits, driven, fields, setup, still};

fn unit<const D: usize>(_: [f64; D]) -> Medium {
    Medium::new(1.0, 1.0).unwrap()
}

fn cell(e: f64) -> Maxwell<2> {
    let grid = setup(Domain::periodic([1.0; 2]), [1; 2]).with_step(TimeStep::Fixed(0.125));
    Maxwell::tm(&grid, unit, driven(|_, _| e)).unwrap()
}

fn readings<const D: usize>(port: &RlPort<D>) -> [u64; 4] {
    [port.current(), port.midpoint(), port.energy(), port.heat()].map(f64::to_bits)
}

fn close(actual: f64, expected: f64) {
    assert!(
        (actual - expected).abs() <= 1e-12 * expected.abs().max(1.0),
        "{actual} != {expected}"
    );
}

#[test]
fn disconnected_coils_discharge_even_when_the_current_changes_sign() {
    // R dt = 2 L brings the current to zero in one step. A larger
    // resistance reverses its sign while still dissipating energy.
    for resistance in [1.0, 8.0, 32.0] {
        let mut field = cell(0.25);
        let raw = bits(&fields(&field));
        let mut port = field.rl_port(resistance, 0.5, -2.0, |_, _| 0).unwrap();
        assert_eq!(readings(&port), [-2.0_f64, 0.0, 1.0, 0.0].map(f64::to_bits));
        let damping = resistance * field.dt();
        let ratio = (1.0 - damping) / (1.0 + damping);
        let mut current = -2.0;
        for _ in 0..12 {
            let before = field.energy() + port.energy();
            let after = current * ratio;
            let mid = 0.5 * (current + after);
            let ledger = port.step(&mut field).unwrap().energy();
            close(port.current(), after);
            close(port.midpoint(), mid);
            close(port.energy(), 0.25 * after * after);
            close(port.heat(), damping * mid * mid);
            assert_eq!(bits(&fields(&field)), raw);
            assert_eq!(ledger.before(), before);
            assert_eq!(ledger.after(), field.energy() + port.energy());
            assert_eq!(ledger.heat(), port.heat());
            assert_eq!((ledger.work(), ledger.outflow()), (0.0, 0.0));
            close(ledger.residual(), 0.0);
            current = after;
        }
    }
}

#[test]
fn a_zero_midpoint_can_reverse_a_stored_current_without_heat() {
    let mut field = cell(-8.0);
    let mut port = field.rl_port(1.0, 0.5, 1.0, |_, _| 1).unwrap();
    let ledger = port.step(&mut field).unwrap().energy();
    assert_eq!((port.current(), port.midpoint()), (-1.0, 0.0));
    assert_eq!((port.heat(), ledger.heat()), (0.0, 0.0));
    assert_eq!(ledger.after(), ledger.before());
    assert_eq!(field.electric(Axis::Z, [0; 2]), Some(-8.0));
}

#[test]
fn rounding_in_a_conducting_cell_cannot_cancel_a_live_current() {
    // The voltage law holds exactly at the rounded endpoints. Before
    // division by the edge load, the midpoint or final current survives.
    for (e, i, r, l, n) in [
        (0.07568359375, -0.03125, 128.0, 1.6145833333333333, 3),
        (-29.551272922092014, -2.6875, 19.5859375, 0.015625, 1),
    ] {
        let grid = setup(Domain::periodic([2.0, 3.0]), [1; 2]).with_step(TimeStep::Fixed(0.5));
        let conductor = |_| {
            Medium::new(1.5, 2.0)
                .unwrap()
                .with_conductivity(0.75)
                .unwrap()
        };
        let mut field = Maxwell::tm(&grid, conductor, driven(|_, _| e)).unwrap();
        let mut port = field.rl_port(r, l, i, |_, _| n).unwrap();
        let before = readings(&port);
        assert_eq!(port.step(&mut field), Err(StepError::PortRange));
        assert_eq!(readings(&port), before);
        assert_eq!(field.electric(Axis::Z, [0; 2]), Some(e));
        assert_eq!(field.steps(), 0);
    }
}

#[test]
fn a_rounded_endpoint_mean_cannot_reverse_the_injected_work() {
    // Using the endpoint mean for the drops gives zero residual but
    // returns 8 J instead of withdrawing nearly 4.7 J from the field.
    let grid = setup(Domain::periodic([1.0; 2]), [1; 2])
        .with_step(TimeStep::Fixed(0.5))
        .with_max_induction(2.0_f64.powi(33))
        .unwrap();
    let wave = driven(|axis, _| match axis {
        Axis::X => 536870912.0000001,
        Axis::Y => 134217728.0,
        Axis::Z => 0.0,
    });
    let mut field = Maxwell::te(&grid, unit, wave).unwrap();
    let mut port = field
        .rl_port(
            0.38281249999999994,
            0.013671875,
            2.0_f64.powi(32),
            |axis, _| {
                if axis == Axis::X { 4 } else { 1 }
            },
        )
        .unwrap();
    let before = readings(&port);
    let original = bits(&fields(&field));
    assert_eq!(port.step(&mut field), Err(StepError::PortRange));
    assert_eq!(readings(&port), before);
    assert_eq!(bits(&fields(&field)), original);
    assert_eq!(field.steps(), 0);
}

#[test]
fn equal_conductor_loads_preserve_a_silent_winding() {
    // The errors in the two fields at ±4/3 cancel before division
    // by the common load.
    silent_winding(&[2.0]);
    // Equal divisors can be separated by other loads in sweep order.
    silent_winding(&[2.0, 6.0, 10.0]);
}

fn silent_winding(losses: &[f64]) {
    let n = losses.len();
    let grid =
        setup(Domain::periodic([(2 * n) as f64, 1.0]), [2 * n, 1]).with_step(TimeStep::Fixed(0.5));
    let medium = |p: [f64; 2]| {
        unit(p)
            .with_conductivity(losses[p[0] as usize % n])
            .unwrap()
    };
    let wave = driven(|axis, [x, _]: [f64; 2]| match axis {
        Axis::X if x < n as f64 => 1.0,
        Axis::X => -1.0,
        _ => 0.0,
    });
    let bare = Maxwell::te(&grid, medium, wave).unwrap();
    check_silence(bare, |axis, _| i16::from(axis == Axis::X), 4);
}

fn discharging_pair(permittivity: f64) -> (Maxwell<2>, RlPort<2>) {
    let grid = setup(Domain::periodic([2.0, 1.0]), [2, 1]).with_step(TimeStep::Fixed(0.5));
    let medium = |[x, _]: [f64; 2]| {
        let (eps, loss) = if x < 1.0 {
            (1.0, 2.0)
        } else {
            (permittivity, 4.0)
        };
        Medium::new(eps, 1.0)
            .unwrap()
            .with_conductivity(loss)
            .unwrap()
    };
    let wave = driven(|axis, [x, _]: [f64; 2]| match axis {
        Axis::X if x < 1.0 => 4.0,
        Axis::X => -4.0,
        _ => 0.0,
    });
    let field = Maxwell::te(&grid, medium, wave).unwrap();
    let port = field
        .rl_port(1.75, 0.5, 2.0, |a, _| i16::from(a == Axis::X))
        .unwrap();
    (field, port)
}

#[test]
fn a_connected_coil_can_discharge_across_unequal_loads() {
    // At 1 A the two edge defects divided by their loads are
    // -2^-52 and +2^-52. The endpoint has no relative tolerance.
    let (mut field, mut port) = discharging_pair(2.0);
    let mut control = field.try_clone().unwrap();
    let antenna = control.antenna(|a, _| f64::from(a == Axis::X)).unwrap();
    let report = port.step(&mut field).unwrap().energy();
    let bare = control.drive(&antenna, 1.0).unwrap().energy();
    assert_eq!(
        readings(&port),
        [0.0_f64, 1.0, 0.0, 0.875].map(f64::to_bits)
    );
    assert_eq!(bits(&fields(&field)), bits(&fields(&control)));
    assert_eq!(report.before(), bare.before() + 1.0);
    assert_eq!(report.after(), bare.after());
    assert_eq!(report.heat(), bare.heat() + port.heat());
    assert_eq!(report.work(), 0.0);
    close(bare.work(), 0.125);
    close(report.residual(), 0.0);
}

#[test]
fn a_rounded_decay_ratio_cannot_fake_a_complete_discharge() {
    // The second load still rounds to 6 and its decay to 4/3, but
    // the stored coefficient is smaller. The exact endpoint is live.
    let (mut field, mut port) = discharging_pair(2.0_f64.next_down());
    let before = readings(&port);
    let original = bits(&fields(&field));
    assert_eq!(port.step(&mut field), Err(StepError::PortRange));
    assert_eq!(readings(&port), before);
    assert_eq!(bits(&fields(&field)), original);
    assert_eq!(field.steps(), 0);
}

#[test]
fn proportional_conductors_preserve_a_silent_winding() {
    // The exact decay ratios 4/3, 8/6 and 12/9 coincide.
    let grid = setup(Domain::periodic([2.0, 1.0]), [2, 1]).with_step(TimeStep::Fixed(0.5));
    for factor in [2.0, 3.0, 5.25] {
        let medium = |[x, _]: [f64; 2]| {
            let scale = if x < 1.0 { 1.0 } else { factor };
            Medium::new(scale, 1.0)
                .unwrap()
                .with_conductivity(2.0 * scale)
                .unwrap()
        };
        let wave = driven(|axis, [x, _]: [f64; 2]| match axis {
            Axis::X if x < 1.0 => 1.0,
            Axis::X => -1.0,
            _ => 0.0,
        });
        let bare = Maxwell::te(&grid, medium, wave).unwrap();
        check_silence(bare, |axis, _| i16::from(axis == Axis::X), 4);
    }
}

#[test]
fn unlike_decay_rates_can_cancel_for_one_step() {
    // 6 * 4/3 and -7 * 4/3.5 cancel. The represented endpoints
    // give opposite, nonzero errors in the two edge equations.
    let grid = setup(Domain::periodic([2.0, 1.0]), [2, 1]).with_step(TimeStep::Fixed(0.5));
    let medium = |p: [f64; 2]| {
        unit(p)
            .with_conductivity(if p[0] < 1.0 { 2.0 } else { 3.0 })
            .unwrap()
    };
    let wave = driven(|axis, [x, _]: [f64; 2]| match axis {
        Axis::X if x < 1.0 => 6.0,
        Axis::X => -7.0,
        _ => 0.0,
    });
    let bare = Maxwell::te(&grid, medium, wave).unwrap();
    check_silence(bare, |axis, _| i16::from(axis == Axis::X), 1);
}

#[test]
fn a_silent_winding_can_cancel_across_different_edge_areas() {
    let grid = setup(Domain::periodic([1.0, 2.0]), [1; 2]).with_step(TimeStep::Fixed(0.5));
    let medium = |p| unit(p).with_conductivity(2.0).unwrap();
    let wave = driven(|axis, _| if axis == Axis::X { 2.0 } else { -1.0 });
    check_silence(Maxwell::te(&grid, medium, wave).unwrap(), |_, _| 1, 4);
}

fn check_silence(mut bare: Maxwell<2>, winding: fn(Axis, [usize; 2]) -> i16, steps: usize) {
    let mut left = bare.try_clone().unwrap();
    let mut right = bare.try_clone().unwrap();
    let mut coil = bare.rl_port(1.0, 1.0, 0.0, winding).unwrap();
    let mut resistor = bare.resistive_port(1.0, winding).unwrap();
    for _ in 0..steps {
        let expected = bare.step().unwrap();
        assert_eq!(
            (resistor.step(&mut left), coil.step(&mut right)),
            (Ok(expected), Ok(expected))
        );
        assert_eq!((resistor.current(), resistor.heat()), (0.0, 0.0));
        assert_eq!(readings(&coil), [0; 4]);
        assert_eq!(bits(&fields(&left)), bits(&fields(&bare)));
        assert_eq!(bits(&fields(&right)), bits(&fields(&bare)));
    }
}

#[test]
fn distinct_conductor_loads_cannot_erase_induction_from_rest() {
    // The two values of store / load round to the same word, though the
    // integrated pickup is about 1/18 V s before division rounds.
    let a = 2.0_f64.powi(50);
    let grid = setup(Domain::periodic([2.0, 1.0]), [2, 1])
        .with_step(TimeStep::Fixed(0.5))
        .with_max_induction(2.0 * a)
        .unwrap();
    let medium = |[x, _]: [f64; 2]| {
        let loss = if x < 1.0 {
            2.000000000000001
        } else {
            2.0000000000000018
        };
        Medium::new(1.0, 1.0)
            .unwrap()
            .with_conductivity(loss)
            .unwrap()
    };
    let wave = driven(|axis, [x, _]: [f64; 2]| match axis {
        Axis::X if x < 1.0 => a,
        Axis::X => -a,
        _ => 0.0,
    });
    let mut field = Maxwell::te(&grid, medium, wave).unwrap();
    let winding = |axis, _| i16::from(axis == Axis::X);
    let mut coil = field.rl_port(1.0, 1.0, 0.0, winding).unwrap();
    let mut resistor = field.resistive_port(1.0, winding).unwrap();
    let original = bits(&fields(&field));
    let before = readings(&coil);
    assert_eq!(coil.step(&mut field), Err(StepError::PortRange));
    assert_eq!(readings(&coil), before);
    assert_eq!(resistor.step(&mut field), Err(StepError::PortRange));
    assert_eq!((resistor.current(), resistor.heat()), (0.0, 0.0));
    assert_eq!(bits(&fields(&field)), original);
    assert_eq!(field.steps(), 0);
}

#[test]
fn field_and_coil_exchange_energy_in_both_directions() {
    let mut field = cell(0.0);
    let mut reversed = field.try_clone().unwrap();
    let (r, l, n) = (0.75, 0.375, 2.0);
    let mut port = field.rl_port(r, l, 1.0, |_, _| 2).unwrap();
    let mut back = field.rl_port(r, l, -1.0, |_, _| -2).unwrap();
    let (mut e, mut i) = (0.0, 1.0);
    let dt = field.dt();
    let (mut sent, mut received) = (false, false);
    for _ in 0..48 {
        // Unit cell. Solve for the endpoint by bracketing the series
        // voltage law with Ampere's update, independently of the port.
        let electric = |j| e - n * dt * (i + j) * 0.5;
        let residual = |j| l * (j - i) / dt + r * (i + j) * 0.5 - n * (e + electric(j)) * 0.5;
        let (mut lo, mut hi) = (-2.0, 2.0);
        assert!(residual(lo) < 0.0 && residual(hi) > 0.0);
        for _ in 0..64 {
            let j = (lo + hi) * 0.5;
            if residual(j) < 0.0 {
                lo = j;
            } else {
                hi = j;
            }
        }
        let mid = 0.5 * (i + hi);
        let old = field.energy();
        let before = old + port.energy();
        let report = port.step(&mut field).unwrap();
        assert_eq!(back.step(&mut reversed), Ok(report));
        assert_eq!(back.current(), -port.current());
        assert_eq!(back.midpoint(), -port.midpoint());
        assert_eq!(back.heat(), port.heat());
        assert_eq!(bits(&fields(&reversed)), bits(&fields(&field)));
        sent |= field.energy() > old;
        received |= field.energy() < old;
        let ledger = report.energy();
        assert_eq!(ledger.before(), before);
        assert_eq!(ledger.after(), field.energy() + port.energy());
        assert_eq!(ledger.work(), 0.0);
        close(ledger.heat(), r * dt * mid * mid);
        close(ledger.residual(), 0.0);
        e = electric(hi);
        i = hi;
        close(field.electric(Axis::Z, [0; 2]).unwrap(), e);
        close(port.current(), i);
        close(port.midpoint(), mid);
        close(port.energy(), 0.5 * l * i * i);
    }
    assert!(sent && received);
}

#[test]
fn a_loaded_corner_separates_coil_conductor_and_sheet_energy() {
    let grid = setup(
        Domain::new([4.0, 2.0, 1.0], [Ends::Periodic, Ends::Open, Ends::Open]),
        [4, 2, 1],
    )
    .with_step(TimeStep::Fixed(0.125));
    let mut field = Maxwell::new(
        &grid,
        |[x, y, _]| {
            Medium::new(1.0 + x, 2.0)
                .unwrap()
                .with_conductivity(0.25 + y)
                .unwrap()
        },
        driven(|a, [x, _, _]| if a == Axis::X { x } else { 0.0 }),
    )
    .unwrap();
    let (r, l) = (3.0, 1.5);
    let turns = |a, [_, y, z]: [usize; 3]| {
        if a == Axis::X && y == 2 && z == 0 {
            -5
        } else {
            0
        }
    };
    let mut port = field.rl_port(r, l, 0.125, turns).unwrap();
    let antenna = field
        .antenna(|a, p| f64::from(turns(a, p.map(|x| x as usize))))
        .unwrap();
    for _ in 0..12 {
        let mut control = field.try_clone().unwrap();
        let old = port.current();
        let stored = port.energy();
        let total = port.step(&mut field).unwrap().energy();
        let mid = port.midpoint();
        let bare = control.drive(&antenna, mid).unwrap().energy();
        assert_eq!(bits(&fields(&field)), bits(&fields(&control)));
        assert!(bare.outflow() > 0.0 && bare.heat() > 0.0);
        close(mid, 0.5 * (old + port.current()));
        close(port.heat(), r * field.dt() * mid.powi(2));
        close(-bare.work(), port.heat() + (port.energy() - stored));
        assert_eq!(total.before(), bare.before() + stored);
        assert_eq!(total.after(), bare.after() + port.energy());
        assert_eq!(total.heat(), bare.heat() + port.heat());
        assert_eq!(total.outflow(), bare.outflow());
        assert_eq!(total.work(), 0.0);
        close(total.residual() / total.before(), 0.0);
    }
}

#[test]
fn invalid_initial_state_never_samples_a_turn() {
    let field = cell(0.0);
    let bad = |r, l, i| field.rl_port(r, l, i, |_, _| unreachable!()).unwrap_err();
    for v in [0.0, -1.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        assert_eq!(bad(v, 1.0, 0.0), FieldError::Resistance);
        assert_eq!(bad(1.0, v, 0.0), FieldError::Inductance);
        if !v.is_finite() {
            assert_eq!(bad(1.0, 1.0, v), FieldError::InitialCurrent);
        }
    }
    for i in [f64::MAX, 1e150, f64::MIN_POSITIVE] {
        assert_eq!(bad(1.0, 1.0, i), FieldError::Range);
    }
    for l in [f64::MIN_POSITIVE, f64::MAX] {
        assert_eq!(bad(1.0, l, 0.0), FieldError::Range);
    }
}

#[test]
fn unresolved_heat_or_midpoint_never_advances_the_clock() {
    let mut field = cell(1.0);
    let original = bits(&fields(&field));
    // The smaller R cannot change the energy word. The larger one
    // cannot leave a resolvable mean of opposite endpoint currents.
    for r in [1e-30, 1e30] {
        let mut port = field.rl_port(r, 1.0, 1.0, |_, _| 0).unwrap();
        let before = readings(&port);
        for _ in 0..2 {
            assert_eq!(port.step(&mut field), Err(StepError::PortRange));
            assert_eq!(readings(&port), before);
            assert_eq!(bits(&fields(&field)), original);
            assert_eq!(field.steps(), 0);
        }
    }
}

#[test]
fn a_refusal_after_an_accepted_step_preserves_every_reading() {
    let mut field = cell(0.0);
    let mut port = field.rl_port(1.0, 0.5, 0.25, |_, _| 1).unwrap();
    port.step(&mut field).unwrap();
    let before = readings(&port);
    let other = setup(Domain::periodic([1.0; 2]), [1; 2]);
    let mut wrong = Maxwell::te(&other, unit, still()).unwrap();
    assert_eq!(port.step(&mut wrong), Err(StepError::Antenna));
    assert_eq!(readings(&port), before);
    assert_eq!(wrong.steps(), 0);
    let tiny = other.with_step(TimeStep::Fixed(1e-20));
    let mut unresolved = Maxwell::tm(&tiny, unit, driven(|_, _| 1.0)).unwrap();
    let original = bits(&fields(&unresolved));
    assert_eq!(port.step(&mut unresolved), Err(StepError::PortRange));
    assert_eq!(readings(&port), before);
    assert_eq!(bits(&fields(&unresolved)), original);
    assert_eq!(unresolved.steps(), 0);
    assert_eq!(port.step(&mut field).unwrap().step(), 2);
}

#[cfg(feature = "field-io")]
#[test]
fn reconnecting_with_only_the_endpoint_current_replays_the_coupled_step() {
    use crate::{Directory, Limits};
    use std::fs;

    let dir = Directory::new("series-winding");
    let path = dir.0.join("field");
    let grid = setup(Domain::periodic([3.0, 2.0]), [3, 2]).with_step(TimeStep::Fixed(0.25));
    let mut field = Maxwell::te(
        &grid,
        |[x, _]| Medium::new(1.0 + x, 2.0).unwrap(),
        driven(|a, [x, y]| if a == Axis::X { x - y } else { x + y }),
    )
    .unwrap();
    let connect = |f: &Maxwell<2>, i| {
        f.rl_port(1.5, 0.625, i, |a, p| {
            if a == Axis::X && p[1] == 1 { -2 } else { 0 }
        })
        .unwrap()
    };
    let mut port = connect(&field, -0.25);
    for _ in 0..24 {
        field.save(&path).unwrap();
        let mut copy = Maxwell::<2>::load(&path, Limits::new(6)).unwrap();
        let mut restored = connect(&copy, port.current());
        assert_eq!(restored.energy().to_bits(), port.energy().to_bits());
        assert_eq!((restored.midpoint(), restored.heat()), (0.0, 0.0));
        let step = port.step(&mut field).unwrap();
        assert_eq!(restored.step(&mut copy).unwrap(), step);
        assert_eq!(readings(&restored), readings(&port));
        field.save(&path).unwrap();
        let expected = fs::read(&path).unwrap();
        copy.save(&path).unwrap();
        assert_eq!(fs::read(&path).unwrap(), expected);
    }
}

// Values found by checking the voltage and energy equations with rational arithmetic.
fn unresolved(e: f64, i: f64, r: f64, l: f64, dt: f64, turns: i16) {
    let grid = setup(Domain::periodic([1.0; 2]), [1; 2]).with_step(TimeStep::Fixed(dt));
    let mut field = Maxwell::tm(&grid, unit, driven(|_, _| e)).unwrap();
    let mut port = field.rl_port(r, l, i, |_, _| turns).unwrap();
    let before = readings(&port);
    let raw = bits(&fields(&field));
    assert_eq!(port.step(&mut field), Err(StepError::PortRange));
    assert_eq!(readings(&port), before);
    assert_eq!(bits(&fields(&field)), raw);
    assert_eq!(field.steps(), 0);
}

#[test]
fn an_opposed_flux_cannot_round_a_nonzero_midpoint_to_zero() {
    unresolved(
        -7.809313725490196,
        -5.5625,
        1.140625,
        2.796875,
        0.234375,
        -17,
    );
}

#[test]
fn a_nearly_discharged_inductor_cannot_restart_with_the_wrong_sign() {
    unresolved(
        12.90761252360502,
        6.5625,
        2.0989583333333335,
        0.7395833333333334,
        0.421875,
        19,
    );
}

#[test]
fn cancellation_in_the_voltage_law_cannot_reverse_the_transfer() {
    unresolved(
        -0.571842910049941,
        -0.75,
        2.6354166666666665,
        15.7265625,
        0.171875,
        9,
    );
}

#[test]
fn subtracting_storage_cannot_hide_a_smaller_heat_error() {
    unresolved(6.53125, -0.5625, 2.0_f64.powi(-25), 1.53125, 0.28125, 9);
    unresolved(6.578125, -4.78125, 2.0_f64.powi(-27), 0.5, 0.234375, -17);
}

#[test]
fn the_swept_work_must_also_cover_the_inductor_and_the_resistor() {
    unresolved(
        -6.09375,
        -4.34375,
        2.0_f64.powi(-21),
        9.3984375,
        0.15625,
        71,
    );
    unresolved(-7.90625, 6.6875, 2.0_f64.powi(-30), 0.015625, 0.265625, 1);
}
