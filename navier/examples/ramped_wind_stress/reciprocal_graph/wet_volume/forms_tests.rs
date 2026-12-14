use super::*;
use crate::{PRESSURE_DEPTH, PRESSURE_POINT, WORK, commit_cell, start_ramp};
use navier::free_surface::response::{Budget, Operator, Parameters, Receipt, VerticalOrder};
use num_bigint::Sign;

fn with_slab(order: VerticalOrder, test: impl FnOnce(&Slab, &Receipt<'_>)) {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let operator = Operator::new(parameters, order).unwrap();
    let (mut state, mut probe) = start_ramp(&operator, PRESSURE_POINT, PRESSURE_DEPTH).unwrap();
    let cell = commit_cell(&mut state, &mut probe, None, 0, &mut Budget::new(WORK)).unwrap();
    test(&Slab::enriched(cell.receipt()), cell.receipt());
}

#[test]
fn zero_graph_recovers_all_native_slab_entries() {
    for order in [VerticalOrder::STARTING, VerticalOrder::new(4, 3).unwrap()] {
        with_slab(order, |slab, cell| {
            let flat = Geometry::new(&WAVES, &[0.0; 6], slab.depth()).unwrap();
            let forms = assemble(slab, &flat).unwrap();
            let (native, _) = slab.problem(cell, slab.velocity_waves().to_vec()).unwrap();
            for (actual, expected) in [
                (forms.mass, native.mass),
                (forms.viscosity, native.viscosity),
            ] {
                for (actual, expected) in
                    actual.iter().flatten().zip(expected.into_iter().flatten())
                {
                    assert_eq!(actual.parts(), &[expected, Q::ZERO]);
                }
            }
        });
    }
}

fn two_coordinate_quadratic(
    matrix: &Matrix<ExactMean>,
    [i, j]: [usize; 2],
    phase: i32,
) -> ExactMean {
    let mut value = matrix[i][i].clone();
    value.add_scaled(&matrix[j][j], &Q::ONE);
    value.add_scaled(&matrix[i][j], &Q::from_integer((2 * phase).into()));
    value
}

#[test]
fn transverse_cross_wave_forms_follow_the_frozen_graph_phase() {
    with_slab(VerticalOrder::STARTING, |slab, _| {
        let wave_pair = [[1, 2], [1, 4]];
        let rows = wave_pair.map(|wave| slab.row_waves().position(|k| k == wave).unwrap() + 4);
        let [i, j] = rows;
        let a = Q::new(1.into(), 1024.into());
        let [positive, negative] = [1.0, -1.0].map(|sign| {
            let heights = [0.0, 0.0, sign / 1024.0, 0.0, 0.0, 0.0];
            assemble(
                slab,
                &Geometry::new(&WAVES, &heights, slab.depth()).unwrap(),
            )
            .unwrap()
        });
        let flat = assemble(
            slab,
            &Geometry::new(&WAVES, &[0.0; 6], slab.depth()).unwrap(),
        )
        .unwrap();

        // For the transverse pair the horizontal vector inner product is 9.
        // The horizontal strain contraction is 77 and the vertical one is 9.
        let mass_limb = (&a / BigInt::from(2) + a.pow(3) / BigInt::from(4)) * BigInt::from(9);
        let strain_limb = (&a * BigInt::from(43) + a.pow(3) * BigInt::from(77) / BigInt::from(4))
            / BigInt::from(8);
        for (positive, negative, flat, radical) in [
            (&positive.mass, &negative.mass, &flat.mass, mass_limb),
            (
                &positive.viscosity,
                &negative.viscosity,
                &flat.viscosity,
                strain_limb,
            ),
        ] {
            assert_eq!(positive[i][j].parts(), &[Q::ZERO, radical.clone()]);
            assert_eq!(positive[j][i], positive[i][j]);
            assert_eq!(positive[i + 1][j + 1], positive[i][j]);
            assert_eq!(positive[i][j + 1], ExactMean::default());
            assert_eq!(negative[i][j].parts(), &[Q::ZERO, -radical]);
            assert_eq!(flat[i][j], ExactMean::default());
            for (phase, sign) in [(1, Sign::Plus), (-1, Sign::Minus)] {
                let a = two_coordinate_quadratic(positive, rows, phase);
                assert_eq!(a.sign(), Sign::Plus);
                let mut change = a;
                change.add_scaled(&two_coordinate_quadratic(flat, rows, phase), &-Q::ONE);
                assert_eq!(change.sign(), sign);
            }
        }
    });
}
