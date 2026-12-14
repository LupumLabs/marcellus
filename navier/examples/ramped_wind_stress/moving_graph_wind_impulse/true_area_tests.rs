use super::super::{
    Trajectory, WindImpulseCell, degrees, moments::TimeRule, wake::WindImpulseWake,
};
use super::*;
use crate::moving_graph_kinetic_energy::tests::DEFAULT;
use crate::{CELLS, DURATION, JOIN_CELL, WORK, boundary_time, parse, run};
use navier::free_surface::response::{
    Budget, Limits, Loads, MODES, Method, ModeCoefficients, Parameters, Receipt, State, Traction,
    WAVES,
};
use std::ffi::OsString;

const ZERO_LOAD: Loads = [Traction::ZERO; MODES];

fn ratio(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn advance<'o>(state: &mut State<'o>, method: Method, [start, end]: [Loads; 2]) -> Receipt<'o> {
    let load = state
        .operator()
        .traction_cell(state.time(), DURATION, start, end)
        .unwrap();
    state
        .prepare(&load, method, Limits::default(), &mut Budget::new(WORK))
        .unwrap()
        .commit()
}

#[test]
fn nonzero_affine_wind_on_a_flat_cell_has_exactly_zero_remainder() {
    let op = Operator::new(Parameters::new(DEFAULT).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut first = ZERO_LOAD;
    let mut last = ZERO_LOAD;
    first[0].shear[1][0] = -0.25;
    last[0].shear[1][0] = 0.125;
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut state = op.rest(0.0).unwrap();
        let receipt = advance(&mut state, method, [first, last]);
        let suffix = advance(&mut state, method, [last, last]);
        let (_, degree) = degrees(op.order(), method.stages());
        let (_, kick) = WindImpulseCell::measure(&receipt, &TimeRule::new(degree), true).unwrap();
        let error = kick.area_error.as_ref().unwrap();
        assert_eq!(error.clearance, Clearance::Proved);
        assert_eq!(error.suffix_upper_q96, BigUint::ZERO);
        WindImpulseWake::measure(kick, &[Box::new(suffix)]).unwrap();
    }
}

#[test]
fn stationary_wet_graph_has_a_row_remainder_with_zero_work_allowance() {
    let op = Operator::new(Parameters::new(DEFAULT).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut initial = [ModeCoefficients::ZERO; MODES];
    initial[0].height[0] = 0.125;
    let mut load = ZERO_LOAD;
    load[0].normal[0] = 9.0 / 64.0; // (rho*g + gamma*k^2) eta
    let mut state = op.state(initial, 0.0).unwrap();
    let receipt = advance(&mut state, Method::BackwardEuler, [load; 2]);
    let path = Trajectory::new(&receipt, &Q::ONE, &Q::ONE);
    let bounds = path.source_bounds(&Q::ONE, &Q::ONE);
    let duration = word_ratio(receipt.duration().to_bits());
    assert_eq!(bounds.clearance, Clearance::Proved);
    assert_eq!(path.area_work_error(&bounds, &duration), Q::ZERO);

    // For beta_0 = r^2 the normal traction pairs a cosine with itself.
    // The true-minus-cubic integrand is nonpositive throughout. On angles
    // [pi/6, pi/3], r >= 1, phi_c^2 >= 1/2 and q >= a^2/2 for a = 1/8.
    // Writing w = sqrt(1+q) - 1 gives A-J = w^4 (w^2 + 6w + 10)/16.
    // Since q <= 1, w >= q/3. This subinterval occupies 1/12 of the period.
    let lower_remainder = ratio(5, 8) * ratio(1, 384).pow(4);
    let lower_row_error = &duration * ratio(9, 64) * ratio(1, 24) * lower_remainder;
    let galerkin = Galerkin::new(op.parameters(), op.order());
    let caps = row_caps(&galerkin, op.order(), &bounds, &duration);
    assert!(lower_row_error > Q::ZERO);
    assert!(caps[0].poloidal[0][0] > lower_row_error);
    assert_eq!(
        caps[0].poloidal[0][0],
        &duration * &bounds.area_remainder * ratio(9, 32) * bounds.depth.pow(2)
    );
    let error = AreaError::measure(&op, &galerkin, &bounds, &duration).unwrap();
    assert!(error.suffix_upper_q96 > BigUint::ZERO);
}

#[test]
fn row_caps_use_each_cartesian_component_and_both_phases() {
    let parameters = Parameters::new([2.0, 3.0, 0.125, 1.0, 0.125, 1.5]).unwrap();
    let order = VerticalOrder::STARTING;
    let galerkin = Galerkin::new(parameters, order);
    let bounds = SourceBounds {
        clearance: Clearance::Proved,
        depth: ratio(5, 4),
        area_remainder: ratio(1, 17),
        traction: [ratio(2, 3), ratio(3, 4), ratio(4, 5)],
    };
    let duration = ratio(1, 16);
    let caps = row_caps(&galerkin, order, &bounds, &duration);
    let r = &bounds.depth;
    let [tx, ty, tz] = bounds.traction.each_ref();
    let scale = duration * &bounds.area_remainder * BigInt::from(2);
    for (c, wave) in caps.iter().zip(WAVES) {
        let k = wave.map(|n| ratio(3 * i64::from(n.abs()), 2));
        let square = k.iter().map(|v| v.pow(2)).sum::<Q>();
        let along = (tx * &k[0] + ty * &k[1]) / (square * BigInt::from(2));
        let across = tx * &k[1] + ty * &k[0];
        let beta0 = (&along * r * BigInt::from(2) + tz * r.pow(2)) * &scale;
        let beta1 = (&along * (r.pow(2) * BigInt::from(3) + r * BigInt::from(2))
            + tz * (r.pow(3) + r.pow(2)))
            * &scale;
        let chi0 = across * r * &scale;
        assert_eq!(c.poloidal, [[beta0.clone(), beta0], [beta1.clone(), beta1]]);
        assert_eq!(c.transverse, [[chi0.clone(), chi0]]);
    }
}

#[test]
fn physical_inverse_uses_absolute_off_diagonal_entries() {
    let parameters = Parameters::new([1.0, 3.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let order = VerticalOrder::STARTING;
    let galerkin = Galerkin::new(parameters, order);
    let mut caps = rows(order, |_, _, _, _| Q::ZERO);
    caps[0].poloidal[0] = [ratio(2, 1), ratio(7, 1)];
    caps[0].poloidal[1] = [ratio(3, 1), ratio(5, 1)];
    let scale = ratio(3, 1);
    let bound = galerkin.mass_box_norm_square(&caps, &scale).unwrap();

    // The wave (1,0) block integrates beta_i beta_j + beta_i' beta_j'.
    let [a, b, c] = [ratio(23, 15), ratio(2, 15), ratio(1, 7)];
    let divisor = (&a * &c - b.pow(2)) * scale;
    let diagonal = (c * BigInt::from(4 + 49) + a * BigInt::from(9 + 25)) / &divisor;
    let off_diagonal = b * BigInt::from(2 * (2 * 3 + 7 * 5)) / divisor;
    assert!(off_diagonal > Q::ZERO);
    assert_eq!(bound, diagonal + off_diagonal);
}

#[test]
fn radius_and_sign_use_outward_integer_words() {
    let denominator = BigInt::from(1_u8) << FRACTIONAL_BITS;
    let scale = &denominator * &denominator;
    assert_eq!(ceil_root_q96(&Q::ZERO), BigUint::ZERO);
    assert_eq!(ceil_root_q96(&Q::new(9.into(), scale.clone())), 3_u8.into());
    assert_eq!(ceil_root_q96(&Q::new(17.into(), &scale * 2)), 3_u8.into());
    assert_eq!(ceil_root_q96(&Q::new(19.into(), &scale * 2)), 4_u8.into());
    assert_eq!(ceil_root_q96(&Q::new(1.into(), &scale * 4)), 1_u8.into());

    let mut error = AreaError {
        clearance: Clearance::Proved,
        suffix_upper_q96: BigUint::from(2_u8),
    };
    for (n, d, elapsed, expected, sign) in [
        (0, 1, 0, [0, 0], OriginSign::Zero),
        (3, 1, 1, [1, 5], OriginSign::Positive),
        (-3, 1, 1, [-5, -1], OriginSign::Negative),
        (0, 1, 1, [-2, 2], OriginSign::Indeterminate),
        (2, 1, 1, [0, 4], OriginSign::Indeterminate),
        (5, 2, 1, [0, 5], OriginSign::Indeterminate),
        (-5, 2, 1, [-5, 0], OriginSign::Indeterminate),
    ] {
        let value = ExactMean::from_parts([Q::new(n.into(), &denominator * d), Q::ZERO]);
        let enclosure = error.enclose(&value, elapsed);
        assert_eq!(enclosure.words, expected.map(BigInt::from));
        assert_eq!(enclosure.sign, sign);
        assert_eq!(
            enclosure.area_error,
            BigInt::from(if elapsed == 0 { 0 } else { 2 })
        );
    }
    error.clearance = Clearance::Unresolved;
    let value = ExactMean::from_parts([Q::new(3.into(), denominator), Q::ZERO]);
    let enclosure = error.enclose(&value, 1);
    assert_eq!(enclosure.words, [1, 5].map(BigInt::from));
    assert_eq!(enclosure.sign, OriginSign::Unresolved);
    let source = error.enclose(&ExactMean::default(), 0);
    assert_eq!(source.words, [BigInt::ZERO, BigInt::ZERO]);
    assert_eq!(source.sign, OriginSign::Unresolved);
}

fn samples(section: &str) -> impl Iterator<Item = Vec<&str>> {
    section
        .lines()
        .filter(|line| line.as_bytes().first().is_some_and(u8::is_ascii_digit))
        .map(|line| line.split(',').collect())
}

#[test]
fn all_true_area_samples_enclose_the_matched_coarsen_wakes() {
    let options = parse(
        [
            "--vertical",
            "coarsen",
            "--moving-graph-wind-impulse",
            "--moving-graph-wind-impulse-wake",
            "--moving-graph-wind-impulse-wake-true-area",
        ]
        .map(OsString::from),
    )
    .unwrap()
    .unwrap();
    let mut bytes = Vec::new();
    run(options).unwrap().write(&mut bytes).unwrap();
    let output = String::from_utf8(bytes).unwrap();
    let (legacy, exact) = output
        .split_once("\nTrue-area moving-graph wind impulse wake\n")
        .unwrap();
    let (_, cubic) = legacy
        .split_once("\nMoving-graph wind impulse wake\n")
        .unwrap();
    let mut samples_exact = samples(exact);
    let mut samples_cubic = samples(cubic);
    for boundary in 1..CELLS {
        for (arm, order) in [("candidate", ["2", "1"]), ("control", ["4", "3"])] {
            let mut suffix_radius = None;
            for elapsed in 0..CELLS - boundary {
                let a = samples_exact.next().unwrap();
                let c = samples_cubic.next().unwrap();
                assert_eq!(a.len(), 13);
                assert_eq!(a[..8], c[..8]);
                assert_eq!(a[0].parse::<usize>().unwrap(), boundary);
                assert_eq!(a[1], arm);
                assert_eq!(a[2].parse::<f64>().unwrap(), boundary_time(boundary + 1));
                assert_eq!(a[3].parse::<usize>().unwrap(), elapsed);
                assert_eq!(
                    a[4].parse::<f64>().unwrap(),
                    boundary_time(boundary + 1 + elapsed)
                );
                assert_eq!(a[5], "radau-iia");
                assert_eq!(a[6..8], order);
                assert_eq!(a[8], "proved");
                let parse_word = |word: &str| word.parse::<BigInt>().unwrap();
                let [error, lower, upper] = [a[9], a[10], a[11]].map(parse_word);
                if elapsed == 0 {
                    assert_eq!([error, lower, upper], [const { BigInt::ZERO }; 3]);
                    assert_eq!(a[12], "zero");
                } else {
                    assert_eq!(error.sign(), Sign::Plus);
                    assert_eq!(&error, suffix_radius.get_or_insert_with(|| error.clone()));
                    assert_eq!(lower, parse_word(c[8]) - &error);
                    assert_eq!(upper, parse_word(c[9]) + &error);
                    assert_eq!(a[12], c[10]);
                    if boundary == JOIN_CELL {
                        let (expected_radius, signs) = if arm == "candidate" {
                            (16_718_797_720_u64, ["negative", "negative", "positive"])
                        } else {
                            (1_141_928_280_634_u64, ["positive"; 3])
                        };
                        assert_eq!(error, expected_radius.into());
                        assert_eq!(a[12], signs[elapsed - 1]);
                    }
                }
            }
        }
    }
    assert!(samples_exact.next().is_none());
    assert!(samples_cubic.next().is_none());
}
