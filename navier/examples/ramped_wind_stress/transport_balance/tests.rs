use super::*;
use crate::cell_stretching::CellStretchingRow;
use crate::test_trials::two_cell_refinement;
use crate::{DURATION, HELP, Options, Vertical, WORK, decimal, parse, run, traction_at};
use navier::free_surface::{
    phase::TurnCoordinate,
    response::{
        Budget, CellLocalTime, HorizontalObservationMask, Limits, MAX_VERTICAL, Method,
        ModeCoefficients, Operator, Parameters, Receipt, Traction, VORTICITY_WORK_BOUND,
        VorticityDepth, poloidal_coefficient,
    },
};
use std::{f64::consts::SQRT_2, ffi::OsString};

const VISCOSITY: f64 = 0.125;

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn operator(h: f64, k0: f64, order: VerticalOrder) -> Operator {
    let parameters = Parameters::new([h, 1.0, VISCOSITY, 1.0, 0.125, k0]).unwrap();
    Operator::new(parameters, order).unwrap()
}

fn observe<'r, 'o>(receipt: &'r Receipt<'o>, r: f64, theta: f64) -> Vorticity<'r, 'o> {
    receipt
        .vorticity(
            VorticityDepth::new(r).unwrap(),
            CellLocalTime::new(theta).unwrap(),
            &mut Budget::new(VORTICITY_WORK_BOUND),
        )
        .unwrap()
}

#[test]
fn leading_poloidal_word_gives_the_top_velocity_and_bed_is_clamped() {
    for index in 0..MAX_VERTICAL {
        let coefficient = |power| {
            let c = poloidal_coefficient(index, power).unwrap();
            q(c.numerator, c.denominator.into())
        };
        assert_eq!(coefficient(0), Q::ZERO);
        assert_eq!(coefficient(1), Q::ZERO);
        assert_eq!(
            (0..=MAX_VERTICAL + 1).map(coefficient).sum::<Q>(),
            q(i64::from(index == 0), 1)
        );
    }
}

#[test]
fn equal_stretch_or_equal_flux_can_hide_opposite_tendencies() {
    let operator = operator(1.0, 1.0, VerticalOrder::STARTING);
    let zero_load = [Traction::ZERO; MODES];
    let load = operator
        .traction_cell(0.0, DURATION, zero_load, zero_load)
        .unwrap();
    // W = a r² + b(r³ - r²), with B_a = B_b = r. The area stretch coefficient is
    // (8/5)(rW'' - W') - (24rW + 8r²W'), and the top flux coefficient is -4W(1).
    for (a, b, stretch, flux, tendency) in [
        (1, 0, -10, -4, -6),
        (5, 20, -10, -20, 10),
        (1, 4, -2, -4, 2),
    ] {
        let mut source = [ModeCoefficients::ZERO; MODES];
        source[0].transverse[0][0] = 1.0;
        source[1].transverse[0][0] = 1.0;
        source[2].poloidal[0][0] = f64::from(a);
        source[2].poloidal[1][0] = f64::from(b);
        let mut state = operator.state(source, 0.0).unwrap();
        let receipt = state
            .prepare(
                &load,
                Method::BackwardEuler,
                Limits::default(),
                &mut Budget::new(WORK),
            )
            .unwrap()
            .commit();
        let top = observe(&receipt, TOP_DEPTH, 0.0);
        let column = column_at_vertex(&top.words().rows, 0);
        let vertical = [
            [Q::ZERO, Q::ZERO],
            [Q::ZERO, Q::ZERO],
            [q(a.into(), 1), Q::ZERO],
        ];
        let outward_flux = flux_coefficient(&vertical, &curl_coefficients(&top));
        assert_eq!(
            EndpointBalance::new(column, outward_flux, &Q::ONE),
            EndpointBalance {
                stretch: q(stretch, 1),
                outward_flux: q(flux, 1),
                flux_per_depth: q(flux, 1),
                tendency: q(tendency, 1),
            }
        );
    }
}

fn readout_flux(receipt: &Receipt<'_>, depth: f64, k0: f64) -> f64 {
    let readout = |point| {
        receipt
            .operator()
            .readout(receipt.endpoint(), point, depth)
            .unwrap()
    };
    let mut sum = 0.0;
    // The cubic products have at most three x and six y cycles per turn.
    for x in 0..4 {
        for y in 0..8 {
            let point = [x << 62, y << 61].map(TurnCoordinate::from_word);
            let read = readout(point);
            // Each axis has one nonzero frequency, so quarter-wave shifts
            // recover its derivative. Vertical shear follows from the stress.
            let [dx, dy] = [0, 1].map(|axis| {
                let quarter = 1_u64 << (62 - axis);
                let mut before = point;
                let mut after = point;
                before[axis] = TurnCoordinate::from_word(point[axis].word().wrapping_sub(quarter));
                after[axis] = TurnCoordinate::from_word(point[axis].word().wrapping_add(quarter));
                let before = readout(before).velocity;
                let after = readout(after).velocity;
                from_fn::<_, 3, _>(|i| (after[i] - before[i]) * k0 * (axis + 1) as f64 / 2.0)
            });
            let shear = read
                .tangential_viscous_stress
                .map(|stress| stress / VISCOSITY);
            let omega = [
                2.0 * dy[2] - shear[1],
                shear[0] - 2.0 * dx[2],
                dx[1] - dy[0],
            ];
            sum += read.velocity[2] * omega.iter().map(|v| v * v).sum::<f64>() / 2.0;
        }
    }
    sum / 32.0
}

#[test]
fn matched_successor_top_flux_agrees_with_physical_readout_and_divides_by_h() {
    let h = 1.75;
    let k0 = 0.75;
    let coarse = operator(h, k0, VerticalOrder::STARTING);
    let fine = operator(h, k0, VerticalOrder::new(4, 3).unwrap());
    let receipts = two_cell_refinement(
        &coarse,
        &fine,
        [0, 1, 2].map(traction_at),
        [&mut Budget::new(WORK), &mut Budget::new(WORK)],
    );
    let top = receipts
        .each_ref()
        .map(|receipt| observe(receipt, TOP_DEPTH, 1.0));
    let actual = TransportBalanceRow::compare(1, top.each_ref(), None);
    let middle = receipts
        .each_ref()
        .map(|receipt| observe(receipt, 0.5, 1.0));
    let whole_cell = CellStretchingRow::compare(1, middle.each_ref());
    assert_eq!(
        TransportBalanceRow::compare(1, top.each_ref(), Some(whole_cell.end_column())),
        actual
    );
    assert_ne!(actual.trials[0], actual.trials[1]);
    for (balance, receipt) in actual.trials.iter().zip(&receipts) {
        let bed = readout_flux(receipt, 0.0, k0);
        assert_eq!(bed, 0.0);
        let independent = readout_flux(receipt, TOP_DEPTH, k0) - bed;
        assert!(independent.abs() > 1.0e-10);
        let exact = decimal(&balance.outward_flux, false)
            .parse::<f64>()
            .unwrap()
            / SQRT_2;
        assert!((exact - independent).abs() <= 2.0e-15);
        assert_eq!(balance.flux_per_depth, &balance.outward_flux / q(7, 4));
        assert_ne!(balance.flux_per_depth, balance.outward_flux);
        assert_eq!(balance.tendency, &balance.stretch - &balance.flux_per_depth);
    }
}

#[test]
fn transport_cli_reports_both_trials_and_is_independent_of_masks() {
    assert!(HELP.contains("--transport-balance"));
    let mut base = Vec::new();
    let default = Options {
        vertical: Vertical::Coarsen,
        ..Options::default()
    };
    let plain = run(default).unwrap();
    assert!(plain.transport_balance.is_none());
    plain.write(&mut base).unwrap();

    let options = parse(["--vertical", "coarsen", "--transport-balance"].map(OsString::from))
        .unwrap()
        .unwrap();
    assert!(options.transport_balance);
    let report = run(options).unwrap();
    assert!(report.handoff_scan.is_none());
    assert!(report.cell_curl.is_none());
    assert!(report.volume_curl.is_none());
    assert!(report.stretching.is_none());
    assert!(report.cell_stretching.is_none());
    let mut written = Vec::new();
    report.write(&mut written).unwrap();
    assert!(written.starts_with(&base));
    let text = std::str::from_utf8(&written[base.len()..]).unwrap();
    assert!(text.contains("theta=1"));
    assert!(text.contains("linear wind-driven evolution"));
    assert!(text.contains("outward_flux_exact_coefficient_m_s-3"));
    assert!(text.contains("tendency_exact_coefficient_s-3,tendency_sign"));
    let rows = &report.transport_balance.unwrap().rows;
    let printed = text
        .lines()
        .filter(|line| line.starts_with(|c: char| c.is_ascii_digit()))
        .collect::<Vec<_>>();
    assert_eq!(rows.len(), CELLS - 1);
    assert_eq!(printed.len(), 2 * rows.len());
    for (boundary, [candidate, control]) in (1..CELLS).zip(printed.as_chunks::<2>().0) {
        let start = boundary_time(boundary);
        let end = boundary_time(boundary + 1);
        assert!(candidate.starts_with(&format!("{boundary},{start},{end},candidate,")));
        assert!(control.starts_with(&format!("{boundary},{start},{end},control,")));
        assert_ne!(rows[boundary - 1].trials[0], rows[boundary - 1].trials[1]);
    }

    let changed = run(Options {
        before_mask: HorizontalObservationMask::new([false; MODES]),
        after_mask: HorizontalObservationMask::new([true; MODES]),
        cell_stretching: true,
        ..options
    })
    .unwrap();
    assert_eq!(rows, &changed.transport_balance.unwrap().rows);

    let hold = run(Options {
        vertical: Vertical::Hold,
        ..options
    })
    .unwrap();
    for row in hold.transport_balance.unwrap().rows {
        assert_eq!(row.trials[0], row.trials[1]);
        assert_ne!(row.trials[0].outward_flux, Q::ZERO);
    }
}
