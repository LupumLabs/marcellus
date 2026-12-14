use super::{budget, limits, operator, state_snapshot};
use navier::cartesian::{
    Axis3, PeriodicStokes3, PreparedStokes3, Stokes3Budget, Stokes3Cancellation, Stokes3Error,
};
use navier::reference::triple;
use num_bigint::{BigInt, Sign};
use num_rational::BigRational;

const ONE: u64 = 0x3ff0000000000000;

// Independent binary64 decoder, including both signed zeros and subnormals.
fn rational(value: f64) -> BigRational {
    let word = value.to_bits();
    let exponent = (word >> 52) & 0x7ff;
    assert_ne!(exponent, 0x7ff);
    let fraction = word & ((1_u64 << 52) - 1);
    let magnitude = if exponent == 0 {
        BigInt::from(fraction)
    } else {
        BigInt::from((1_u64 << 52) | fraction) << (exponent - 1) as usize
    };
    let signed = if word >> 63 == 0 {
        magnitude
    } else {
        -magnitude
    };
    BigRational::new(signed, BigInt::from(1_u8) << 1074)
}

fn evaluated_value(row: &triple::Row<'_>) -> BigRational {
    let bytes: Vec<_> = row
        .numerator()
        .limbs()
        .iter()
        .flat_map(|limb| limb.to_le_bytes())
        .collect();
    let magnitude = BigInt::from_bytes_le(Sign::Plus, &bytes);
    let signed = if row.negative() {
        -magnitude
    } else {
        magnitude
    };
    BigRational::new(signed, BigInt::from(1_u8) << 3222)
}

// Coordinate arithmetic does not call Grid3 indexing or the momentum stencil.
fn neighbor(shape: [usize; 3], cell: usize, axis: usize, forward: bool) -> usize {
    let [nx, ny, _] = shape;
    let mut point = [cell % nx, cell / nx % ny, cell / (nx * ny)];
    point[axis] = if forward {
        (point[axis] + 1) % shape[axis]
    } else {
        (point[axis] + shape[axis] - 1) % shape[axis]
    };
    point[0] + nx * (point[1] + ny * point[2])
}

// Unit differences observe the stored coefficient words without reconstructing
// them from lengths, viscosity or the rounded inverse spacings.
pub(super) fn stored_coefficients(op: &PeriodicStokes3) -> ([f64; 3], [f64; 3]) {
    let shape = op.grid().shape();
    let n: usize = shape.into_iter().product();
    let tail = n - 1;
    let mut inverse = [0.0; 3];
    let mut rates = [0.0; 3];
    for (direction, axis) in [Axis3::X, Axis3::Y, Axis3::Z].into_iter().enumerate() {
        let head = neighbor(shape, tail, direction, true);
        let mut pressure = vec![0.0; n];
        pressure[head] = 1.0;
        inverse[direction] =
            op.gradient(&op.pressure(pressure).unwrap()).unwrap()[axis.index() * n + tail];
        let mut velocity = vec![0.0; 3 * n];
        velocity[head] = 1.0;
        rates[direction] = op.viscous(&op.velocity(velocity).unwrap()).unwrap()[tail];
    }
    (inverse, rates)
}

pub(super) fn complete_row_oracle(
    prepared: &PreparedStokes3<'_, '_>,
    inverse: [f64; 3],
    rates: [f64; 3],
    face: usize,
) -> BigRational {
    let shape = prepared.source().velocity().operator().grid().shape();
    let n: usize = shape.into_iter().product();
    let component = face / n;
    let cell = face % n;
    let offset = component * n;
    let velocity = prepared.candidate().velocity().as_slice();
    let source = prepared.source().velocity().as_slice();
    let pressure = prepared.candidate().pressure().as_slice();
    let force = prepared.receipt().force().as_slice();
    let timestep = rational(prepared.receipt().timestep());
    let mut result = rational(velocity[face]) - rational(source[face]);
    for (direction, rate) in rates.into_iter().enumerate() {
        let ahead = neighbor(shape, cell, direction, true);
        let back = neighbor(shape, cell, direction, false);
        let difference = rational(velocity[offset + ahead]) - rational(velocity[face])
            + rational(velocity[offset + back])
            - rational(velocity[face]);
        result -= timestep.clone() * rational(rate) * difference;
    }
    let head = neighbor(shape, cell, component, true);
    result += timestep.clone()
        * rational(inverse[component])
        * (rational(pressure[head]) - rational(pressure[cell]));
    result - timestep * rational(force[face])
}

pub(super) fn source_values(count: usize) -> Vec<f64> {
    (0..count)
        .map(|i| {
            let value = ((i * 19 + 7) % 37) as f64 - 18.0;
            if value == 0.0 { -0.0 } else { value / 32.0 }
        })
        .collect()
}

pub(super) fn force_values(count: usize) -> Vec<f64> {
    (0..count)
        .map(|i| (((i * 13 + 11) % 29) as f64 - 14.0) / 64.0)
        .collect()
}

#[test]
fn independent_coordinate_big_rational_rows_cover_all_components_and_anisotropic_seams() {
    let op = operator([3, 4, 5], [1.7, 3.1, 6.2], 0.37);
    let n = op.grid().cells();
    let (inverse, rates) = stored_coefficients(&op);
    let mut state = op.state(source_values(3 * n), vec![0.0; n], 1.0).unwrap();
    let mut allowance = budget();
    let prepared = state
        .prepare(
            op.force(force_values(3 * n)).unwrap(),
            0.13,
            limits(&op),
            &mut allowance,
        )
        .unwrap();
    let remaining = allowance.remaining();
    let velocity = prepared.candidate().velocity().as_slice();
    let pressure = prepared.candidate().pressure().as_slice();
    let timestep = prepared.receipt().timestep().to_bits();
    for face in 0..3 * n {
        let row = prepared.momentum_row(face).unwrap();
        assert_eq!(row.face(), face);
        assert!(std::ptr::eq(row.prepared(), &prepared));
        let exact = row.evaluate().unwrap();
        assert!(std::ptr::eq(exact.terms(), &row.terms()[..]));
        assert_eq!(
            evaluated_value(&exact),
            complete_row_oracle(&prepared, inverse, rates, face),
            "face {face}"
        );
        let component = face / n;
        let cell = face % n;
        for (direction, rate) in rates.into_iter().enumerate() {
            let ahead = component * n + neighbor([3, 4, 5], cell, direction, true);
            let back = component * n + neighbor([3, 4, 5], cell, direction, false);
            assert_eq!(
                row.terms()[2 + 4 * direction].factors,
                [timestep, rate.to_bits(), velocity[ahead].to_bits()]
            );
            assert_eq!(
                row.terms()[4 + 4 * direction].factors,
                [timestep, rate.to_bits(), velocity[back].to_bits()]
            );
        }
        let head = neighbor([3, 4, 5], cell, component, true);
        assert_eq!(
            row.terms()[14].factors,
            [
                timestep,
                inverse[component].to_bits(),
                pressure[head].to_bits()
            ]
        );
        assert_eq!(
            row.terms()[15].factors,
            [
                timestep,
                inverse[component].to_bits(),
                pressure[cell].to_bits()
            ]
        );
    }
    assert_eq!(allowance.remaining(), remaining);
}

#[test]
fn momentum_row_reads_stored_coefficient_bits_instead_of_nominal_reconstruction() {
    let op = operator([3, 4, 5], [1.7, 3.1, 6.2], 0.37);
    let n = op.grid().cells();
    let (inverse, rates) = stored_coefficients(&op);
    let mut state = op.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    let prepared = state
        .prepare(
            op.force(vec![0.0; 3 * n]).unwrap(),
            0.13,
            limits(&op),
            &mut budget(),
        )
        .unwrap();
    for component in 0..3 {
        let row = prepared.momentum_row(component * n + n - 1).unwrap();
        assert_eq!(row.terms()[14].factors[1], inverse[component].to_bits());
        let spacing = rational(op.grid().spacing()[component]);
        assert_ne!(
            rational(inverse[component]) * spacing.clone(),
            BigRational::from_integer(BigInt::from(1_u8))
        );
        assert_ne!(
            rational(rates[component]) * spacing.clone() * spacing,
            rational(op.viscosity())
        );
        for (direction, rate) in rates.into_iter().enumerate() {
            for slot in 2 + 4 * direction..6 + 4 * direction {
                assert_eq!(row.terms()[slot].factors[1], rate.to_bits());
            }
        }
    }
}

#[test]
fn momentum_row_rejects_face_count_and_usize_max() {
    let op = operator([3, 4, 5], [3.0, 4.0, 5.0], 0.25);
    let n = op.grid().cells();
    let mut state = op.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    let prepared = state
        .prepare(
            op.force(vec![0.0; 3 * n]).unwrap(),
            0.125,
            limits(&op),
            &mut budget(),
        )
        .unwrap();
    assert!(prepared.momentum_row(3 * n).is_none());
    assert!(prepared.momentum_row(usize::MAX).is_none());
    assert!(prepared.momentum_row(0).is_some());
    assert!(prepared.momentum_row(3 * n - 1).is_some());
}

#[test]
fn momentum_row_retains_actual_sources_and_cancellation_does_not_install() {
    let op = operator([3, 4, 5], [1.7, 3.1, 6.2], 0.37);
    let n = op.grid().cells();
    let mut state = op.state(source_values(3 * n), vec![0.0; n], 1.0).unwrap();
    let before = state_snapshot(&state);
    let cancellation = Stokes3Cancellation::default();
    let mut allowance = Stokes3Budget::with_cancellation(100_000_000, cancellation.clone());
    let prepared = state
        .prepare(
            op.force(force_values(3 * n)).unwrap(),
            0.13,
            limits(&op),
            &mut allowance,
        )
        .unwrap();
    cancellation.cancel();
    let remaining = allowance.remaining();
    {
        let face = 3 * n - 1;
        let row = prepared.momentum_row(face).unwrap();
        assert!(std::ptr::eq(row.prepared(), &prepared));
        let source = row.prepared().source().velocity().as_slice();
        let velocity = row.prepared().candidate().velocity().as_slice();
        let force = row.prepared().receipt().force().as_slice();
        assert_eq!(row.terms()[0].factors, [ONE, ONE, velocity[face].to_bits()]);
        assert_eq!(row.terms()[1].factors, [ONE, ONE, source[face].to_bits()]);
        assert_eq!(
            row.terms()[16].factors,
            [0.13_f64.to_bits(), ONE, force[face].to_bits()]
        );
        assert_ne!(
            (prepared.candidate().time() - prepared.source().time()).to_bits(),
            prepared.receipt().timestep().to_bits()
        );
        assert!(row.evaluate().is_ok());
    }
    assert_eq!(allowance.remaining(), remaining);
    drop(prepared);
    assert_eq!(state_snapshot(&state), before);
    assert!(matches!(
        state.prepare(
            op.force(force_values(3 * n)).unwrap(),
            0.13,
            limits(&op),
            &mut allowance
        ),
        Err(Stokes3Error::Cancelled)
    ));
    assert_eq!(state_snapshot(&state), before);
}
