use super::*;
use crate::{DURATION, parse, run};
use navier::free_surface::response::{Coefficients, MODES, ModeCoefficients};

const REST: Coefficients = [ModeCoefficients::ZERO; MODES];
pub(crate) const DEFAULT: [f64; 6] = [1.0, 1.0, 0.125, 1.0, 0.125, 1.0];
pub(crate) const SCALED: [f64; 6] = [2.0, 3.0, 0.5, 1.25, 0.25, 1.5];

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn fixture(parameters: [f64; 6], values: &Coefficients, rates: &Coefficients) -> KineticSnapshot {
    let [h, rho, mu, _, _, k0] = parameters.map(|x| word_ratio(x.to_bits()));
    let order = VerticalOrder::STARTING;
    let w = stored_poloidal(values, order);
    let wt = stored_poloidal(rates, order);
    KineticSnapshot {
        velocity: CartesianProfiles::new(values, order, &w, &h, &k0),
        velocity_rate: CartesianProfiles::new(rates, order, &wt, &h, &k0),
        pressure: pressure_profile(&w, &wt, &h, &rho, &mu, &k0),
        height: height_phases(values),
        height_rate: height_phases(rates),
        h,
        rho,
        mu,
        k0,
    }
}

pub(crate) fn measure_fixture(
    parameters: [f64; 6],
    values: &Coefficients,
    rates: &Coefficients,
) -> KineticMeasurement {
    fixture(parameters, values, rates).measure().unwrap()
}

#[test]
fn flat_steady_transverse_shear_has_viscous_work_and_a_linear_bulk_defect() {
    let mut values = REST;
    values[0].transverse[0][0] = 0.5;
    let terms = measure_fixture(SCALED, &values, &REST).balance;
    // u_y=(3/4) r sqrt(2) cos(3x/2). Shear does work at the top,
    // while -mu Delta u contributes a positive bulk term.
    let expected = [
        q(9, 16),
        Q::ZERO,
        q(9, 16),
        Q::ZERO,
        q(9, 64),
        q(27, 64),
        Q::ZERO,
        Q::ZERO,
    ];
    for (actual, expected) in terms.fields().into_iter().zip(expected) {
        assert_eq!(actual.parts(), &[expected, Q::ZERO]);
    }
}

#[test]
fn moving_column_integrates_full_depth_and_uses_stored_height_rate() {
    let mut values = REST;
    values[0].transverse[0][0] = 0.5;
    let mut rates = REST;
    rates[0].height[0] = 0.0625;
    let flat = measure_fixture(SCALED, &values, &rates).balance;
    values[0].height[0] = 0.25;
    let moving = measure_fixture(SCALED, &values, &rates).balance;
    // eta/h=phi/8, and <phi^4>=3/2. The upper-limit terms integrate
    // phi^2 (1+phi/8)^3 for energy and phi^3 (1+phi/8)^2 for storage.
    assert_eq!(flat.kinetic_energy.parts(), &[q(9, 16), Q::ZERO]);
    assert_eq!(
        moving.kinetic_energy.parts(),
        &[q(9, 16) * (Q::ONE + q(9, 128)), Q::ZERO]
    );
    assert_eq!(flat.rate.parts(), &[Q::ZERO, Q::ZERO]);
    assert_eq!(moving.rate.parts(), &[q(81, 4096), Q::ZERO]);
    assert_eq!(moving.surface_slip, moving.rate);
    assert_eq!(moving.advective_bulk_work.parts(), &[Q::ZERO, Q::ZERO]);
}

#[test]
fn flat_retained_triad_distinguishes_advection_from_nonmaterial_storage() {
    let mut values = REST;
    values[0].transverse[0][0] = 1.0;
    values[2].transverse[0][0] = 1.0;
    let mut rates = REST;
    rates[1].height[0] = 0.25;
    let stored_motion = measure_fixture(DEFAULT, &values, &rates).balance;
    // The transverse waves have no normal flow. Their kinetic-energy
    // cross term has cosine (0,2), in phase with the stored height rate.
    let triad = [Q::ZERO, q(1, 8)];
    assert_eq!(stored_motion.rate.parts(), &triad);
    assert_eq!(stored_motion.surface_slip, stored_motion.rate);
    assert_eq!(
        stored_motion.advective_bulk_work.parts(),
        &[Q::ZERO, Q::ZERO]
    );

    values[1].poloidal[0][0] = 0.25;
    let material = measure_fixture(DEFAULT, &values, &rates).balance;
    assert_eq!(material.advective_bulk_work.parts(), &triad);
    assert_eq!(material.rate, stored_motion.rate);
    assert_eq!(material.surface_slip.parts(), &[Q::ZERO, Q::ZERO]);

    let fixed = measure_fixture(DEFAULT, &values, &REST).balance;
    assert_eq!(fixed.rate.parts(), &[Q::ZERO, Q::ZERO]);
    assert_eq!(fixed.advective_bulk_work.parts(), &triad);
    assert_eq!(fixed.surface_slip.parts(), &[Q::ZERO, q(-1, 8)]);
    assert_ne!(fixed.linear_bulk_work, fixed.advective_bulk_work);
}

#[test]
fn pressure_work_is_signed_against_the_outward_flux() {
    let mut values = REST;
    let mut rates = REST;
    values[0].poloidal[0][0] = 0.25;
    rates[0].poloidal[0][0] = -0.75;
    let terms = measure_fixture(SCALED, &values, &rates).balance;
    // For w=(1/4) r^2 phi, the viscous and time parts give p=(7/8) r phi.
    assert_eq!(terms.pressure_work.parts(), &[q(-7, 32), Q::ZERO]);
    assert!(terms.pressure_work.outward_words()[1] < BigInt::ZERO);
}

#[test]
fn a_constant_pressure_gauge_and_horizontal_translation_preserve_all_means() {
    let mut values = REST;
    values[0].height = [0.125, -0.0625];
    values[1].height = [0.0625, 0.125];
    values[0].poloidal[1] = [0.25, 0.0625];
    values[0].transverse[0] = [-0.25, 0.5];
    values[1].poloidal[0] = [0.125, 0.25];
    values[2].transverse[0] = [0.5, 0.25];
    let mut rates = REST;
    rates[0].height = [0.125, 0.25];
    rates[0].poloidal[1] = [0.5, -0.0625];
    rates[2].transverse[0] = [-0.125, 0.25];
    let mut snapshot = fixture(SCALED, &values, &rates);
    let terms = snapshot.measure().unwrap().balance;
    assert_ne!(terms.pressure_work.parts(), &[Q::ZERO, Q::ZERO]);
    snapshot.pressure[0].add(Spectrum::one().scaled(&q(19, 7)));
    assert_eq!(snapshot.measure().unwrap().balance, terms);

    // Translate by 1/4 of the base x period and 1/8 of the base y period.
    let translate = |mut values: Coefficients| {
        for (mode, quarter_turns) in values.iter_mut().zip([1, 1, 2]) {
            for [c, s] in std::iter::once(&mut mode.height)
                .chain(&mut mode.poloidal)
                .chain(&mut mode.transverse)
            {
                for _ in 0..quarter_turns {
                    (*c, *s) = (*s, -*c);
                }
            }
        }
        values
    };
    assert_eq!(
        measure_fixture(SCALED, &translate(values), &translate(rates)).balance,
        terms
    );
}

#[test]
fn flag_appends_all_fourteen_rows_with_signed_q96_columns() {
    let options = |args: &[&str]| {
        parse(args.iter().copied().map(Into::into))
            .unwrap()
            .unwrap()
    };
    let mut baseline = Vec::new();
    run(options(&[])).unwrap().write(&mut baseline).unwrap();
    let mut result = Vec::new();
    run(options(&["--moving-graph-kinetic-energy"]))
        .unwrap()
        .write(&mut result)
        .unwrap();
    assert!(result.starts_with(&baseline));
    let section = std::str::from_utf8(&result[baseline.len()..]).unwrap();
    assert!(section.starts_with("\nMatched moving-graph kinetic energy\n"));
    let mut csv = section
        .lines()
        .skip_while(|line| !line.starts_with("boundary,"));
    let header: Vec<_> = csv.next().unwrap().split(',').collect();
    assert_eq!(
        &header[..7],
        &[
            "boundary",
            "handoff_time_s",
            "endpoint_time_s",
            "duration_s",
            "method",
            "arm",
            "bed_clearance"
        ]
    );
    assert_eq!(header.len(), 23);
    for ((metric, unit), &names) in METRICS.into_iter().zip(header[7..].as_chunks::<2>().0) {
        assert_eq!(
            names,
            [
                format!("{metric}_lower_q96_{unit}"),
                format!("{metric}_upper_q96_{unit}")
            ]
        );
    }
    let rows: Vec<_> = csv.map(|row| row.split(',').collect::<Vec<_>>()).collect();
    assert_eq!(rows.len(), 14);
    for (i, row) in rows.into_iter().enumerate() {
        let boundary = i / 2 + 1;
        assert_eq!(row.len(), header.len());
        assert_eq!(row[0].parse::<usize>().unwrap(), boundary);
        assert_eq!(row[1].parse::<f64>().unwrap(), (boundary as f64) * DURATION);
        assert_eq!(
            row[2].parse::<f64>().unwrap(),
            (boundary as f64 + 1.0) * DURATION
        );
        assert_eq!(row[3].parse::<f64>().unwrap(), DURATION);
        assert_eq!(&row[4..7], &["radau-iia", ARMS[i % 2], "proved"]);
        for [lower, upper] in row[7..].as_chunks::<2>().0 {
            let lower: BigInt = lower.parse().unwrap();
            let upper: BigInt = upper.parse().unwrap();
            assert!(lower <= upper && upper - lower <= BigInt::from(1));
        }
        for word in &row[17..19] {
            assert_eq!(word.starts_with('-'), i % 2 == 0);
        }
    }
}
