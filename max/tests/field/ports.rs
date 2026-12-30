//! A closed winding against independent field and terminal equations.
use max::Axis;
use max::field::{Domain, Ends, FieldError, Maxwell, Medium, StepError, TimeStep};

use crate::{bits, driven, fields, setup, still, uniform};

fn close(found: f64, expected: f64) {
    let error = (found - expected).abs();
    assert!(
        error <= 2e-13 * expected.abs().max(1.0),
        "{found} != {expected}"
    );
}

fn unit<const D: usize>(_: [f64; D]) -> Medium {
    Medium::new(1.0, 1.0).unwrap()
}

#[test]
fn periodic_and_collapsed_loops_follow_the_same_midpoint_decay() {
    // Two turns per square metre in either representation. The electric
    // field remains uniform, so dE/dt = -2 I and R I = 2 E_mid.
    let domain = Domain::periodic([1.0; 2]);
    let te = setup(domain, [3, 2]).with_step(TimeStep::Fixed(0.125));
    let tm = setup(domain, [1, 1]).with_step(te.step());
    let x = driven(|axis, _| if axis == Axis::X { 1.0 } else { 0.0 });
    let flat = Maxwell::te(&te, unit, x).unwrap();
    let deep = Maxwell::tm(&tm, unit, driven(|_, _| 1.0)).unwrap();
    for (mut field, along, turns) in [(flat, Axis::X, 1), (deep, Axis::Z, 2)] {
        let mut port = field
            .resistive_port(0.75, |a, _| if a == along { turns } else { 0 })
            .unwrap();
        let mut old = 1.0;
        for _ in 0..16 {
            let current = 2.0 * old / (0.75 + 2.0 * field.dt());
            let new = old - 2.0 * field.dt() * current;
            let ledger = port.step(&mut field).unwrap().energy();
            close(port.current(), current);
            close(port.heat(), 0.5 * (old * old - new * new));
            close(field.electric(along, [0; 2]).unwrap(), new);
            assert_eq!(ledger.heat(), port.heat());
            assert_eq!(ledger.work(), 0.0);
            close(ledger.residual(), 0.0);
            old = new;
        }
    }
}

#[test]
fn a_corner_winding_separates_sheet_conductor_and_terminal_losses() {
    let domain = Domain::new([6.0, 2.0, 0.5], [Ends::Periodic, Ends::Open, Ends::Open]);
    let setup = setup(domain, [3, 1, 1]).with_step(TimeStep::Fixed(0.25));
    let material = |[x, _, _]: [f64; 3]| {
        Medium::new(1.0 + x, 1.0 + x)
            .unwrap()
            .with_conductivity(x / 2.0)
            .unwrap()
    };
    let wave = driven(|axis, [x, _, _]| if axis == Axis::X { 1.0 + x } else { 0.0 });
    let mut field = Maxwell::new(&setup, material, wave).unwrap();
    let mut reverse = field.try_clone().unwrap();
    let mut separate = field.try_clone().unwrap();
    let turns = |axis, [_, y, z]: [usize; 3]| -> i16 {
        if axis == Axis::X && y == 0 && z == 0 {
            3
        } else {
            0
        }
    };
    let r = 2.5;
    let mut port = field.resistive_port(r, turns).unwrap();
    let mut back = field.resistive_port(r, |a, i| -turns(a, i)).unwrap();
    let antenna = field
        .antenna(|a, [_, y, z]| {
            if a == Axis::X && y == 0.0 && z == 0.0 {
                3.0
            } else {
                0.0
            }
        })
        .unwrap();

    // Initially curl E = B = 0. Each x edge sees a quarter cell and
    // two half sheets of unit admittance. Solve the field balance at a
    // trial current and bisect V(I) = R I around the periodic seam.
    let dt = field.dt();
    let centres = [1.0, 3.0, 5.0];
    let sheet = 0.5 / 2.0 + 0.5 / 0.5;
    let mid = |x: f64, i: f64| {
        let storage = (1.0 + x) * 0.25 / dt;
        (storage * (1.0 + x) - 0.5 * 0.75 * i) / (storage + 0.5 * (x / 8.0 + sheet))
    };
    let volts = |i| centres.iter().map(|&x| 2.0 * 0.75 * mid(x, i)).sum::<f64>();
    let (mut low, mut high) = (0.0, volts(0.0) / r);
    for _ in 0..64 {
        let i = 0.5 * (low + high);
        if volts(i) > r * i {
            low = i;
        } else {
            high = i;
        }
    }
    for step in 1..=12 {
        let report = port.step(&mut field).unwrap();
        let ledger = report.energy();
        assert_eq!(back.step(&mut reverse), Ok(report));
        assert_eq!(back.current(), -port.current());
        assert_eq!(back.heat(), port.heat());
        assert_eq!(bits(&fields(&field)), bits(&fields(&reverse)));
        let driven = separate.drive(&antenna, port.current()).unwrap().energy();
        assert_eq!(bits(&fields(&field)), bits(&fields(&separate)));
        assert_eq!(driven.work(), -port.heat());
        assert_eq!(ledger.work(), 0.0);
        assert_eq!(ledger.heat(), driven.heat() + port.heat());
        assert_eq!(ledger.outflow(), driven.outflow());
        assert_eq!(field.max_net_flux(), 0.0);
        close(port.heat(), dt * r * port.current().powi(2));
        close(ledger.residual() / ledger.before(), 0.0);
        if step == 1 {
            close(port.current(), low);
            let (mut heat, mut radiated) = (dt * r * low * low, 0.0);
            for (cell, x) in centres.into_iter().enumerate() {
                close(
                    field.electric(Axis::X, [cell, 0, 0]).unwrap(),
                    2.0 * mid(x, low) - (1.0 + x),
                );
                let integral = dt * 2.0 * (mid(x, low).powi(2) + 3.0 * mid(x, 0.0).powi(2));
                heat += integral * x / 8.0;
                radiated += integral * sheet;
            }
            close(ledger.heat(), heat);
            close(ledger.outflow(), radiated);
        }
    }
}

fn unresolved<const N: usize>(voltages: [f64; N], dt: f64, r: f64) {
    let grid = setup(Domain::periodic([N as f64, 1.0]), [N, 1])
        .with_step(TimeStep::Fixed(dt))
        .with_max_induction(2.0_f64.powi(52))
        .unwrap();
    let wave = |values: [f64; N]| {
        let pulse = driven(|a, [x, _]: [f64; 2]| {
            if a == Axis::X {
                values[x as usize]
            } else {
                0.0
            }
        });
        Maxwell::te(&grid, unit, pulse).unwrap()
    };
    let mut field = wave(voltages);
    let mut port = field
        .resistive_port(r, |a, _| i16::from(a == Axis::X))
        .unwrap();
    port.step(&mut wave([1.0; N])).unwrap();
    let last = (port.current(), port.heat());
    let before = bits(&fields(&field));
    assert_eq!(port.step(&mut field), Err(StepError::PortRange));
    assert_eq!((port.current(), port.heat()), last);
    assert_eq!(bits(&fields(&field)), before);
    assert_eq!(field.steps(), 0);
}

#[test]
fn opposed_pickups_cannot_hide_an_unresolved_transfer() {
    // An ordinary left sum would return zero pickup and zero work.
    unresolved([1.0, 1e-20, -1.0], 0.25, 1.0);
}

#[test]
fn rounded_sweep_cannot_turn_net_injection_into_resistor_heat() {
    // At 3.75 A the rounded edge works sum to +0.2646484375 J.
    // Their left sum is -0.2197265625 J, exactly the nominal withdrawal.
    let a = 2.0_f64.powi(52);
    unresolved([a, 2.8125, -a, 1.0546875], 0.5, 1.0 / 32.0);
}

#[test]
fn voltage_is_checked_before_time_scaling_can_reverse_its_sign() {
    // At 1 A the midpoint gives -1/64 V, but scaling the individual
    // terms by dt first yields +1/512 J, equal to the requested heat.
    let a = 2.0_f64.powi(48);
    unresolved([a, -a - 3.0 / 16.0, 47.0 / 64.0], 0.375, 1.0 / 192.0);
}

#[test]
fn unequal_rounding_of_the_field_changes_cannot_feed_the_grid() {
    // The two large opposing fields round their increments differently.
    // Energy would increase by about 1.886 J despite 0.114 J of heat.
    let a = 2.0_f64.powi(27);
    unresolved([-a + 0.34375, -6.28125, a], 1.0 / 64.0, 4.78125);
}

#[test]
fn a_nondyadic_turn_density_cannot_reverse_the_geometric_voltage() {
    let a = 2.0_f64.powi(52);
    let grid = setup(Domain::periodic([1.0, 3.0, 1.0]), [1; 3])
        .with_step(TimeStep::Fixed(0.75))
        .with_max_induction(a)
        .unwrap();
    let wave = |values: [f64; 3]| {
        let pulse = driven(|axis, _| values[axis.index()]);
        Maxwell::new(&grid, |_| Medium::new(0.0625, 32.0).unwrap(), pulse).unwrap()
    };
    let mut field = wave([-a, a / 3.0, 22.125]);
    let mut port = field.resistive_port(0.125, |_, _| 1).unwrap();
    port.step(&mut wave([1.0; 3])).unwrap();
    let last = (port.current(), port.heat());
    let before = bits(&fields(&field));
    // At 1 A the endpoints give -0.125 V for a 1, 3, 1 m path.
    // Rounding the two densities of 1/3 first gives +0.125 V.
    assert_eq!(port.step(&mut field), Err(StepError::PortRange));
    assert_eq!((port.current(), port.heat()), last);
    assert_eq!(bits(&fields(&field)), before);
    assert_eq!(field.steps(), 0);
}

#[test]
fn a_disconnected_resistor_leaves_the_ordinary_step_unchanged() {
    let grid = setup(Domain::open([1.0; 3]), [2, 3, 4]);
    let wave = driven(|_, [x, y, z]| x + 2.0 * y - z);
    let mut field = Maxwell::new(&grid, uniform, wave).unwrap();
    let mut control = field.try_clone().unwrap();
    let mut port = field.resistive_port(0.25, |_, _| 0).unwrap();
    for _ in 0..5 {
        assert_eq!(port.step(&mut field).unwrap(), control.step().unwrap());
        assert_eq!((port.current(), port.heat()), (0.0, 0.0));
        assert_eq!(bits(&fields(&field)), bits(&fields(&control)));
    }
}

#[test]
fn closure_accounts_for_openings_and_every_endpoint() {
    let grid = setup(Domain::open([1.0; 2]), [2, 2]);
    let field = Maxwell::te(&grid, unit, still()).unwrap();
    // Counterclockwise round cell (0,0). The two outer edges carry
    // only half a turn for each full turn on an interior edge.
    let square = |outer: i16| {
        move |axis, index: [usize; 2]| match (axis, index) {
            (Axis::X, [0, 0]) => outer,
            (Axis::Y, [1, 0]) => 1,
            (Axis::X, [0, 1]) => -1,
            (Axis::Y, [0, 0]) => -outer,
            _ => 0,
        }
    };
    field.resistive_port(1.0, square(2)).unwrap();
    assert!(matches!(
        field.resistive_port(1.0, square(1)),
        Err(FieldError::OpenWinding { .. })
    ));
    for domain in [Domain::cavity([1.0; 2]), Domain::periodic([1.0; 2])] {
        let field = Maxwell::te(&setup(domain, [2, 2]), unit, still()).unwrap();
        for n in [i16::MIN, i16::MAX] {
            let edge = |axis, i| if axis == Axis::X && i == [1, 1] { n } else { 0 };
            let error = field.resistive_port(1.0, edge).unwrap_err();
            assert!(
                matches!(error, FieldError::OpenWinding { quarters, .. } if quarters.abs() == 4 * i32::from(n).abs())
            );
        }
    }
    for r in [0.0, -1.0, f64::INFINITY, f64::NAN] {
        assert!(matches!(
            field.resistive_port(r, |_, _| unreachable!()),
            Err(FieldError::Resistance)
        ));
    }
}

#[test]
fn refusals_preserve_the_fields_clock_and_last_successful_meter_readings() {
    let grid = setup(Domain::periodic([1.0; 2]), [1, 1])
        .with_step(TimeStep::Fixed(0.5))
        .with_max_induction(1.0)
        .unwrap();
    let wave = |e| {
        Maxwell::te(
            &grid,
            unit,
            driven(|a, _| if a == Axis::X { e } else { 0.0 }),
        )
        .unwrap()
    };
    let mut small = wave(0.5);
    let mut port = small
        .resistive_port(0.125, |a, _| i16::from(a == Axis::X))
        .unwrap();
    port.step(&mut small).unwrap();
    let last = (port.current(), port.heat());
    assert!(last.0 > 0.0 && last.1 > 0.0);
    let mut refuse = |mut field: Maxwell<2>| {
        let before = field.try_clone().unwrap();
        let error = port.step(&mut field).unwrap_err();
        assert_eq!(port.step(&mut field), Err(error));
        assert_eq!((port.current(), port.heat()), last);
        assert_eq!(bits(&fields(&field)), bits(&fields(&before)));
        assert_eq!(
            (field.energy(), field.steps()),
            (before.energy(), before.steps())
        );
        error
    };
    assert!(matches!(refuse(wave(1.0)), StepError::Current { .. }));
    assert_eq!(refuse(wave(1e-200)), StepError::PortRange);
    let other = Maxwell::tm(&grid, unit, still()).unwrap();
    assert_eq!(refuse(other), StepError::Antenna);
    // Nearly perfect feedback rounds the measured midpoint to zero.
    let mut short = small
        .resistive_port(1e-22, |a, _| i16::from(a == Axis::X))
        .unwrap();
    assert_eq!(short.step(&mut wave(0.25)), Err(StepError::PortRange));
    assert_eq!(port.step(&mut small).unwrap().step(), 2);
}

#[cfg(feature = "field-io")]
#[test]
fn reconnecting_replays_each_step_through_a_refusal_bit_for_bit() {
    use std::f64::consts::TAU;
    use std::fs;

    use crate::{Directory, Limits};

    let dir = Directory::new("winding");
    let path = dir.0.join("field");
    let grid = setup(Domain::periodic([1.0; 2]), [8; 2])
        .with_max_induction(1.0)
        .unwrap();
    // The standing wave exceeds the induction limit after several steps.
    let wave = driven(|_, [x, _]: [f64; 2]| 0.6 * (TAU * x).sin());
    let mut field = Maxwell::tm(&grid, uniform, wave).unwrap();
    let connect = |f: &Maxwell<2>| {
        f.resistive_port(1000.0, |_, i| i16::from(i == [1, 0]))
            .unwrap()
    };
    let mut port = connect(&field);
    let reading = |p: &max::field::ResistivePort<2>| [p.current().to_bits(), p.heat().to_bits()];
    for _ in 0..32 {
        field.save(&path).unwrap();
        let saved = fs::read(&path).unwrap();
        let last = reading(&port);
        let mut loaded = Maxwell::<2>::load(&path, Limits::new(64)).unwrap();
        let mut fresh = connect(&loaded);
        let result = port.step(&mut field);
        assert_eq!(fresh.step(&mut loaded), result);
        field.save(&path).unwrap();
        let advanced = fs::read(&path).unwrap();
        loaded.save(&path).unwrap();
        assert_eq!(fs::read(&path).unwrap(), advanced);
        if let Err(error) = result {
            assert!(matches!(error, StepError::Induction { .. }));
            assert_eq!(advanced, saved);
            assert_eq!(port.step(&mut field), Err(error));
            assert!(port.heat() > 0.0);
            assert_eq!(reading(&port), last);
            assert_eq!(reading(&fresh), [0, 0]);
            return;
        }
        assert_eq!(reading(&port), reading(&fresh));
    }
    panic!("induction stayed within the bound");
}

#[test]
fn sparse_signed_winding_keeps_the_turns_of_each_edge_across_the_seam() {
    let domain = Domain::new([4.0, 3.0, 2.0], [Ends::Periodic, Ends::Open, Ends::Open]);
    let grid = setup(domain, [4, 3, 2]);
    let wave = driven(|a, [x, y, z]| if a == Axis::X { y * y + z } else { x });
    let mut field = Maxwell::new(&grid, uniform, wave).unwrap();
    let mut driven = field.try_clone().unwrap();
    // Two cycles in series, at z = 0 and z = 1. Each edge is one metre.
    // Full turns on the dual face, then the turns inside the domain.
    let edges = [
        (Axis::X, [3, 0, 0], 8, 2.0),
        (Axis::Y, [0, 0, 0], 4, 2.0),
        (Axis::X, [3, 1, 0], -4, -2.0),
        (Axis::Y, [3, 0, 0], -4, -2.0),
        (Axis::X, [3, 1, 1], -3, -3.0),
        (Axis::Y, [0, 1, 1], -3, -3.0),
        (Axis::X, [3, 2, 1], 3, 3.0),
        (Axis::Y, [3, 1, 1], 3, 3.0),
    ];
    let turns = |a, i| {
        edges
            .iter()
            .find(|&&(axis, at, _, _)| (axis, at) == (a, i))
            .map_or(0, |e| e.2)
    };
    let mut port = field.resistive_port(4.0, turns).unwrap();
    let antenna = driven
        .antenna(|a, p| f64::from(turns(a, p.map(|v| v as usize))))
        .unwrap();
    for _ in 0..8 {
        let ledger = port.step(&mut field).unwrap().energy();
        let mut volts = 0.0;
        for (a, i, _, count) in edges {
            let old = driven.electric(a, i).unwrap();
            let new = field.electric(a, i).unwrap();
            volts += count * 0.5 * (old + new);
        }
        close(4.0 * port.current(), volts);
        let supplied = driven.drive(&antenna, port.current()).unwrap().energy();
        assert_eq!(bits(&fields(&field)), bits(&fields(&driven)));
        assert_eq!(supplied.work(), -port.heat());
        assert_eq!(ledger.heat(), port.heat());
    }
}

#[test]
fn six_extreme_counts_meet_at_the_periodic_origin() {
    let grid = setup(Domain::periodic([2.0; 3]), [2; 3]);
    let field = Maxwell::new(&grid, unit, still()).unwrap();
    for (out, incoming) in [(i16::MAX, i16::MIN), (i16::MIN, i16::MAX)] {
        let error = field
            .resistive_port(1.0, |a, i| if i[a.index()] == 0 { out } else { incoming })
            .unwrap_err();
        let expected = 3 * 4 * (i32::from(out) - i32::from(incoming));
        assert!(matches!(
            error,
            FieldError::OpenWinding { vertex: [0, 0, 0], quarters } if quarters == expected
        ));
    }
}

#[test]
fn a_gradient_cannot_drive_a_closed_winding_across_two_seams() {
    let grid = setup(Domain::periodic([2.0, 2.0, 1.0]), [2, 2, 1]).with_step(TimeStep::Fixed(0.25));
    // A square across both seams plus a self-loop at its upper corner.
    let turns = |a, [x, y, _]: [usize; 3]| match (a, x, y) {
        (Axis::X, 1, 1) | (Axis::Y, 0, 1) => 7,
        (Axis::X, 1, 0) | (Axis::Y, 1, 1) => -7,
        (Axis::Z, 0, 0) => i16::MIN,
        _ => 0,
    };
    for vertex in [[0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 0]] {
        let gradient = driven(|a, p: [f64; 3]| {
            let low = p.map(|x| x as usize);
            let mut high = low;
            high[a.index()] = (low[a.index()] + 1) % [2, 2, 1][a.index()];
            f64::from(i16::from(high == vertex) - i16::from(low == vertex))
        });
        let mut field = Maxwell::new(&grid, unit, gradient).unwrap();
        let mut free = field.try_clone().unwrap();
        let mut port = field.resistive_port(3.0, turns).unwrap();
        assert_eq!(port.step(&mut field).unwrap(), free.step().unwrap());
        assert_eq!((port.current(), port.heat()), (0.0, 0.0));
        assert_eq!(bits(&fields(&field)), bits(&fields(&free)));
    }
}
