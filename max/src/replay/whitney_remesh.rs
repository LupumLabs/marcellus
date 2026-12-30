//! Exact integration controls for a bounded planar Whitney remap.

use crate::replay::curl::RationalValue;
use crate::replay::whitney::{
    PlanarApplyError, PlanarMeshError, PlanarTimeEdgeError, PlanarWhitneyRemap, PlanarWhitneySplit,
    PlanarWhitneyTriangle, PlanarWriteError, PlanarWriteWitness,
};

use super::fixtures::whitney_remesh as fixture;

use fixture::*;

fn equivalent(actual: RationalValue, expected: RationalValue) -> bool {
    i128::from(actual.numerator) * i128::from(expected.denominator.get())
        == i128::from(expected.numerator) * i128::from(actual.denominator.get())
}

fn assert_field(actual: &[RationalValue], expected: &[RationalValue]) {
    assert_eq!(actual.len(), expected.len());
    for (entry, (&actual, &expected)) in actual.iter().zip(expected).enumerate() {
        assert!(
            equivalent(actual, expected),
            "entry {entry}: expected {expected:?}, got {actual:?}",
        );
    }
}

fn scaled_numerator(value: RationalValue, denominator: u64) -> i64 {
    let numerator = i128::from(value.numerator) * i128::from(denominator);
    let old_denominator = i128::from(value.denominator.get());
    assert_eq!(numerator % old_denominator, 0);
    i64::try_from(numerator / old_denominator).unwrap()
}

fn signed_edge_row(edges: &[[usize; 2]], [tail, head]: [usize; 2]) -> (usize, i64) {
    let (endpoints, sign) = if tail < head {
        ([tail, head], 1)
    } else {
        ([head, tail], -1)
    };
    let row = edges.iter().position(|&edge| edge == endpoints).unwrap();
    (row, sign)
}

fn signed_curl(edges: &[[usize; 2]], field: &[RationalValue], [a, b, c]: [usize; 3]) -> i64 {
    [[a, b], [b, c], [c, a]]
        .into_iter()
        .map(|edge| {
            let (row, sign) = signed_edge_row(edges, edge);
            sign * scaled_numerator(field[row], 45)
        })
        .sum()
}

fn original_edge_rows<const N: usize>(
    original: &[[usize; 2]; N],
    relabelled: &[[usize; 2]],
    inverse_labels: &[usize],
) -> [(usize, i64); N] {
    assert_eq!(relabelled.len(), N);
    assert!(relabelled.iter().all(|[tail, head]| tail < head));
    assert!(relabelled.windows(2).all(|pair| pair[0] < pair[1]));
    std::array::from_fn(|row| {
        let edge = relabelled[row].map(|vertex| inverse_labels[vertex]);
        signed_edge_row(original, edge)
    })
}

fn electric_energy(
    field: &[RationalValue],
    support: [usize; 6],
    mass_times_48: [[i64; 6]; 6],
) -> RationalValue {
    let scaled = support.map(|edge| scaled_numerator(field[edge], 50));
    let mut energy = 0;
    for (i, row) in mass_times_48.iter().enumerate() {
        for (j, mass) in row.iter().enumerate() {
            energy += scaled[i] * mass * scaled[j];
        }
    }
    rational(energy, 48 * 50 * 50)
}

#[test]
fn fan_requires_the_joint_budget_and_radius_one_for_this_witness() {
    let remap = PlanarWhitneyRemap::register(FAN).unwrap();
    assert_eq!(remap.coarse_edges(), &FAN_COARSE_EDGES);
    assert_eq!(remap.fine_edges(), &FAN_FINE_EDGES);
    assert_eq!(
        remap.write_release_layers(),
        &[1, 1, 2, 2, 0, 1, 1, 3, 3, 3]
    );

    assert_eq!(
        remap.verify(1, rational(1, 4), FAN_WITNESS).err(),
        Some(PlanarWriteError::Budget),
    );
    let writer = remap.verify(1, FAN_EXCESS, FAN_WITNESS).unwrap();
    assert_eq!(writer.radius(), 1);
    assert!(equivalent(writer.excess(), FAN_EXCESS));
    assert_eq!(
        remap.verify(0, FAN_EXCESS, FAN_WITNESS).err(),
        Some(PlanarWriteError::ExteriorWrite { edge: 0 }),
    );
}

#[test]
fn fan_projection_certifies_unit_gain_when_its_rows_are_released() {
    let remap = PlanarWhitneyRemap::register(FAN).unwrap();
    let projection = PlanarWriteWitness {
        correction: &FAN_PROJECTION,
        ..FAN_WITNESS
    };
    assert!(matches!(
        remap.verify(1, ZERO, projection),
        Err(PlanarWriteError::ExteriorWrite { .. })
    ));
    assert!(remap.verify(2, ZERO, projection).is_ok());
}

#[test]
fn disk_with_valid_unit_gain_write_is_not_an_annulus() {
    let remap = PlanarWhitneyRemap::register(FAN).unwrap();
    let witness = PlanarWriteWitness {
        correction: &FAN_PROJECTION,
        ..FAN_WITNESS
    };
    assert!(remap.verify(2, ZERO, witness).is_ok());
    assert_eq!(
        remap.verify_loop_time_edge(2, ZERO, witness).err(),
        Some(PlanarTimeEdgeError::NotAnnulus),
    );
}

#[test]
fn squared_gain_checks_the_off_diagonal_energy() {
    let remap = PlanarWhitneyRemap::register(FAN).unwrap();
    let mut correction = FAN_PROJECTION;
    // Add a curl-free coarse gradient at vertex 5 in each column.
    correction[8] = [rational(1, 4), rational(-1, 3)];
    correction[9] = correction[8];
    let witness = PlanarWriteWitness {
        correction: &correction,
        ..FAN_WITNESS
    };

    // At 1/4 the slack diagonals are 13/432 and 1/27. The determinant is -61/3888.
    assert_eq!(
        remap.verify(3, rational(1, 4), witness).err(),
        Some(PlanarWriteError::Budget),
    );
    let verified = remap.verify(3, rational(1, 1), witness).unwrap();

    let [median, tail, head] =
        [[0, 6], [1, 6], [2, 6]].map(|edge| signed_edge_row(remap.fine_edges(), edge).0);
    let mut median_detail = [ZERO; 12];
    median_detail[median] = rational(1, 1);
    let mut boundary_detail = [ZERO; 12];
    boundary_detail[tail] = rational(1, 1);
    boundary_detail[head] = rational(1, 1);
    for (column, fine) in [median_detail, boundary_detail].iter().enumerate() {
        let expected = correction.map(|row| row[column]);
        let result = verified.apply(fine, &[ZERO; 6]).unwrap();
        assert_field(&result.electric, &expected);
    }
}

#[test]
fn fan_applies_signed_edges_and_aggregates_cell_flux() {
    let remap = PlanarWhitneyRemap::register(FAN).unwrap();
    let verified = remap.verify(1, FAN_EXCESS, FAN_WITNESS).unwrap();
    let electric = SAMPLE_FINE_NUMERATORS.map(|n| rational(n, 3));
    let magnetic = [-1, 2, -3, 4, -5, 6].map(|n| rational(n, 2));
    let coarse = verified.apply(&electric, &magnetic).unwrap();

    assert_field(
        &coarse.electric,
        &SAMPLE_COARSE_NUMERATORS.map(|n| rational(n, 45)),
    );
    for (coarse_edge, fine_edge) in [(2, 2), (3, 3), (7, 9), (8, 10), (9, 11)] {
        let copy = coarse.electric[coarse_edge];
        let input = electric[fine_edge];
        assert_eq!(
            (copy.numerator, copy.denominator),
            (input.numerator, input.denominator),
        );
    }
    assert_field(
        &coarse.magnetic,
        &[
            rational(5, 2),
            magnetic[1],
            magnetic[2],
            magnetic[3],
            magnetic[4],
        ],
    );

    let [
        first_child,
        across_02,
        across_03,
        across_04,
        far,
        second_child,
    ] = FAN_FINE_CELLS.map(|cell| signed_curl(remap.fine_edges(), &electric, cell));
    let coarse_curls =
        FAN_CELLS.map(|cell| signed_curl(remap.coarse_edges(), &coarse.electric, cell.vertices));
    assert_eq!(
        coarse_curls,
        [
            first_child + second_child,
            across_02,
            across_03,
            across_04,
            far
        ],
    );
}

#[test]
fn relabelled_fan_preserves_the_verdict_and_signed_application() {
    // Swap vertices 0 and 2. The permutation is its own inverse. The CCW
    // parent traverses the split 1 → 0, opposite to the canonical edge.
    const RELABEL: [usize; 7] = [2, 1, 0, 3, 4, 5, 6];
    let vertices: [[i16; 2]; 6] = std::array::from_fn(|vertex| FAN.vertices[RELABEL[vertex]]);
    let mut cells = FAN_CELLS.map(|cell| PlanarWhitneyTriangle {
        vertices: cell.vertices.map(|vertex| RELABEL[vertex]),
        ..cell
    });
    cells.swap(0, 2);
    let remap = PlanarWhitneyRemap::register(PlanarWhitneySplit {
        vertices: &vertices,
        cells: &cells,
        split_edge: [0, 1],
    })
    .unwrap();

    let coarse_rows = original_edge_rows(&FAN_COARSE_EDGES, remap.coarse_edges(), &RELABEL);
    let fine_rows = original_edge_rows(&FAN_FINE_EDGES, remap.fine_edges(), &RELABEL);
    let with_sign = |value: RationalValue, sign| RationalValue {
        numerator: value.numerator * sign,
        ..value
    };
    let projected = coarse_rows.map(|(row, sign)| FAN_PROJECTION[row].map(|v| with_sign(v, sign)));
    let correction = coarse_rows.map(|(row, sign)| FAN_CORRECTION[row].map(|v| with_sign(v, sign)));
    let witness = PlanarWriteWitness {
        projected: &projected,
        correction: &correction,
    };
    assert_eq!(
        remap.verify(1, rational(1, 4), witness).err(),
        Some(PlanarWriteError::Budget),
    );
    assert!(matches!(
        remap.verify(0, FAN_EXCESS, witness),
        Err(PlanarWriteError::ExteriorWrite { .. }),
    ));
    let verified = remap.verify(1, FAN_EXCESS, witness).unwrap();

    let electric = fine_rows.map(|(row, sign)| rational(sign * SAMPLE_FINE_NUMERATORS[row], 3));
    let magnetic = [-3, 2, -1, 4, -5, 6].map(|n| rational(n, 2));
    let coarse = verified.apply(&electric, &magnetic).unwrap();
    assert_field(
        &coarse.electric,
        &coarse_rows.map(|(row, sign)| rational(sign * SAMPLE_COARSE_NUMERATORS[row], 45)),
    );
    assert_field(&coarse.magnetic, &[-3, 2, 5, 4, -5].map(|n| rational(n, 2)));
}

#[test]
fn fan_attains_the_verified_gain_in_the_original_masses() {
    let remap = PlanarWhitneyRemap::register(FAN).unwrap();
    let verified = remap.verify(1, FAN_EXCESS, FAN_WITNESS).unwrap();
    let electric = ATTAINING_FINE.map(|n| rational(n, 10));
    let coarse = verified.apply(&electric, &[ZERO; 6]).unwrap();
    assert_field(&coarse.electric, &ATTAINING_COARSE.map(|n| rational(n, 50)));

    let input = electric_energy(&electric, FINE_SUPPORT, FINE_MASS_TIMES_48);
    let output = electric_energy(&coarse.electric, COARSE_SUPPORT, COARSE_MASS_TIMES_48);
    assert_field(&[input, output], &[rational(11, 5), rational(363, 125)]);
    // The fixture evaluates both energies at the same denominator.
    assert_eq!(output.numerator * 25, input.numerator * 33);
}

#[test]
fn verification_rejects_bad_shapes_projection_and_correction() {
    let remap = PlanarWhitneyRemap::register(FAN).unwrap();
    let mut bad_projection = FAN_PROJECTION;
    bad_projection[0][1] = ZERO;
    let mut bad_correction = FAN_CORRECTION;
    bad_correction[0][0] = ZERO;

    for (witness, error) in [
        (
            PlanarWriteWitness {
                projected: &FAN_PROJECTION[..9],
                ..FAN_WITNESS
            },
            PlanarWriteError::ProjectionShape,
        ),
        (
            PlanarWriteWitness {
                correction: &FAN_CORRECTION[..9],
                ..FAN_WITNESS
            },
            PlanarWriteError::CorrectionShape,
        ),
        (
            PlanarWriteWitness {
                projected: &bad_projection,
                ..FAN_WITNESS
            },
            PlanarWriteError::ProjectionMismatch { edge: 0, detail: 1 },
        ),
        (
            PlanarWriteWitness {
                correction: &bad_correction,
                ..FAN_WITNESS
            },
            PlanarWriteError::CorrectionCurl { cell: 0, detail: 0 },
        ),
    ] {
        assert_eq!(remap.verify(1, FAN_EXCESS, witness).err(), Some(error));
    }
    assert_eq!(
        remap.verify(1, rational(-1, 25), FAN_WITNESS).err(),
        Some(PlanarWriteError::NegativeBudget),
    );
}

#[test]
fn apply_rejects_bad_field_shape_and_unrepresentable_flux() {
    let remap = PlanarWhitneyRemap::register(FAN).unwrap();
    let verified = remap.verify(1, FAN_EXCESS, FAN_WITNESS).unwrap();
    assert_eq!(
        verified.apply(&[ZERO; 11], &[ZERO; 6]).err(),
        Some(PlanarApplyError::ElectricShape),
    );
    assert_eq!(
        verified.apply(&[ZERO; 12], &[ZERO; 5]).err(),
        Some(PlanarApplyError::MagneticShape),
    );

    let mut magnetic = [ZERO; 6];
    magnetic[0] = rational(i64::MAX, 1);
    magnetic[5] = rational(1, 1);
    assert_eq!(
        verified.apply(&[ZERO; 12], &magnetic).err(),
        Some(PlanarApplyError::Arithmetic),
    );
}

#[test]
fn registration_rejects_a_hanging_vertex_on_another_cells_edge() {
    let vertices = [[0, 0], [4, 0], [0, 4], [2, 0], [1, -2]];
    let cells = [triangle([0, 1, 2], IDENTITY), triangle([0, 4, 3], IDENTITY)];
    assert_eq!(
        PlanarWhitneyRemap::register(PlanarWhitneySplit {
            vertices: &vertices,
            cells: &cells,
            split_edge: [1, 2],
        })
        .err(),
        Some(PlanarMeshError::NonconformingCells {
            first: 0,
            second: 1,
        }),
    );
}

#[test]
fn registration_rejects_a_pinched_boundary_on_an_edge_connected_mesh() {
    let vertices: Vec<_> = (0..4)
        .flat_map(|y| (0..4).map(move |x| [x, y]))
        .skip(1)
        .collect();
    let mut cells = Vec::new();
    for y in 0..3 {
        for x in 0..3 {
            if (x, y) == (0, 0) || (x, y) == (1, 1) {
                continue;
            }
            let lower_left = 4 * y + x - 1;
            for vertices in [
                [lower_left, lower_left + 1, lower_left + 5],
                [lower_left, lower_left + 5, lower_left + 4],
            ] {
                cells.push(PlanarWhitneyTriangle {
                    vertices,
                    electric: [rational(1, 1), ZERO, rational(1, 1)],
                    magnetic: rational(1, 1),
                });
            }
        }
    }
    let result = PlanarWhitneyRemap::register(PlanarWhitneySplit {
        vertices: &vertices,
        cells: &cells,
        split_edge: [0, 1],
    });
    assert_eq!(
        result.err(),
        Some(PlanarMeshError::InvalidBoundaryDegree {
            vertex: 4,
            degree: 4,
        })
    );
}

#[test]
fn exact_projection_can_fail_global_curl_preflight() {
    let remap = PlanarWhitneyRemap::register(REFUSAL).unwrap();
    let witness = PlanarWriteWitness {
        projected: &REFUSAL_PROJECTION,
        correction: &REFUSAL_PROJECTION,
    };
    // In both coarse cells, the two columns of C Q are -1/2 and -1/4.
    assert_eq!(
        remap.verify(1, ZERO, witness).err(),
        Some(PlanarWriteError::GlobalCurl { cell: 0, detail: 0 }),
    );
}
