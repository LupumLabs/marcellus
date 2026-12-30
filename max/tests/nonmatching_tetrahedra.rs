//! Certified physical work and heat on two tetrahedral partitions of one solid.

use max::mesh::{
    AffineFieldCounts, TetraMesh, TetraOverlapPiece, TetraTransfer, TetraTransferError,
    TickTetrahedron,
};
use max::{Axis, Circuit, Face, Limits, Node, PotentialInputs, SolveOptions};

const O: [i16; 3] = [0, 0, 0];
const B: [i16; 3] = [6, 0, 0];
const C: [i16; 3] = [0, 6, 0];
const D: [i16; 3] = [0, 0, 6];
const M: [i16; 3] = [3, 0, 0];
const N: [i16; 3] = [0, 3, 0];
const P: [i16; 3] = [2, 2, 0];
const CONDUCTOR: [TickTetrahedron; 2] = [[O, M, C, D], [M, B, C, D]];
const FIELD: [TickTetrahedron; 2] = [[O, B, N, D], [N, B, C, D]];
const PIECES: [TetraOverlapPiece; 5] = [
    piece(0, 0, [O, M, P, D]),
    piece(0, 0, [O, P, N, D]),
    piece(0, 1, [N, P, C, D]),
    piece(1, 0, [M, B, P, D]),
    piece(1, 1, [P, B, C, D]),
];
const MOMENTS: [[[i128; 4]; 2]; 2] = [
    [[288, 252, 252, 432], [144, 72, 396, 216]],
    [[144, 396, 72, 216], [288, 576, 576, 432]],
];

// One metre per tick. The affine field is 6 B × p + 6 c (1,2,1)
// for B=(0,1,−2), with c=1 or 3 on the two field cells.
const MOTION: [AffineFieldCounts; 2] = [
    [[6, 0, 12, 6], [12, -12, 0, 0], [6, -6, 0, 0]],
    [[18, 0, 12, 6], [36, -12, 0, 0], [18, -6, 0, 0]],
];
const DRIVE: [f64; 2] = [19.0, 5.0];
const DENSITY_SCALE: i128 = 2;

const fn piece(conductor: usize, field: usize, vertices: TickTetrahedron) -> TetraOverlapPiece {
    TetraOverlapPiece {
        conductor,
        field,
        vertices,
    }
}

fn mode_circuit() -> Circuit {
    let faces = (0..2)
        .flat_map(|cell| {
            [
                (Node::Electrode(2 * cell), Node::Cell(cell)),
                (Node::Cell(cell), Node::Electrode(2 * cell + 1)),
            ]
        })
        // Each mode carries unit current through its two exterior ports.
        // The two scalar links each have half its physical resistance 4/9 Ω.
        .map(|(tail, head)| Face {
            tail,
            head,
            axis: Axis::X,
            area: 1.0,
            distance: 1.0,
            conductivity: 4.5,
        })
        .collect();
    Circuit::new(
        vec![18.0; 2],
        4,
        faces,
        Limits {
            cells: 2,
            electrodes: 4,
            faces: 4,
        },
    )
    .unwrap()
}

fn paired_work(
    numerators: &[[i128; 3]],
    density_counts: &[[i32; 3]; 2],
    loads: &[[[i128; 4]; 3]],
) -> i128 {
    let forward: i128 = numerators
        .iter()
        .zip(density_counts)
        .flat_map(|(row, density)| row.iter().zip(density))
        .map(|(&numerator, &current)| numerator * i128::from(current))
        .sum();
    let transpose: i128 = loads
        .iter()
        .zip(&MOTION)
        .flat_map(|(load, field)| load.iter().zip(field))
        .flat_map(|(row, field)| row.iter().zip(field))
        .map(|(&numerator, &field)| numerator * i128::from(field))
        .sum();
    assert_eq!(forward, transpose);
    -forward
}

#[test]
fn crossing_tetrahedral_meshes_certify_both_signs_of_volume_work_and_heat() {
    let transfer = TetraTransfer::new(&CONDUCTOR, &FIELD, &PIECES).unwrap();
    for (i, row) in MOMENTS.iter().enumerate() {
        for (j, &moments) in row.iter().enumerate() {
            assert_eq!(transfer.overlap_moment_numerators(i, j), Some(moments));
        }
    }

    let numerators = transfer.integrate_field(&MOTION).unwrap();
    let denominator = TetraTransfer::DENOMINATOR;
    assert_eq!(
        numerators,
        [[666, 198, 99], [738, 18, 9]].map(|row| row.map(|value| denominator * value))
    );
    // The unit-current density (0,1,−1)/9 is tangent to the shared
    // conductor face. Its integral against the affine field is the mode voltage.
    let voltage = [0, 1].map(|cell| {
        let difference = numerators[cell][1] - numerators[cell][2];
        assert_eq!(difference % (9 * denominator), 0);
        i32::try_from(difference / (9 * denominator)).unwrap()
    });
    assert_eq!(voltage, [11, 1]);
    let velocity =
        std::array::from_fn::<_, 4, _>(|link| [0.0, f64::from(voltage[link / 2]) / 2.0, 0.0]);

    let circuit = mode_circuit();
    for (sign, current, work, steady_heat) in [
        (1.0, [67.5, 13.5], -756, 2106.0),
        (-1.0, [-18.0, -9.0], 207, 180.0),
    ] {
        let accepted = circuit
            .solve_potential_with_heat_certificate(
                PotentialInputs {
                    electrode_potential: &[sign * DRIVE[0], 0.0, sign * DRIVE[1], 0.0],
                    velocity: &velocity,
                    magnetic_induction: &[[0.0, 0.0, 1.0]; 4],
                    boundary_inflow: &[0.0; 2],
                },
                SolveOptions {
                    tolerance_amperes: 0.0,
                    max_iterations: 1,
                },
            )
            .unwrap();
        let solution = accepted.solution();
        assert_eq!(solution.continuity_residual(), &[0.0; 2]);
        assert_eq!(
            solution.cell_potential(),
            &DRIVE.map(|drive| sign * drive / 2.0)
        );
        let state = solution.currents();
        let faces = state.faces();
        let densities = std::array::from_fn(|cell| {
            let left = faces[2 * cell].current();
            assert_eq!(left, current[cell]);
            assert_eq!(faces[2 * cell + 1].current(), left);
            // Each mode's physical port flux is 9 times its density amplitude.
            let count = (left * 2.0 / 9.0) as i32;
            assert_eq!(f64::from(count) * 4.5, left);
            [0, count, -count]
        });
        let loads = transfer.weak_load(&densities).unwrap();
        for (j, load) in loads.iter().enumerate() {
            for (axis, row) in load.iter().enumerate() {
                let expected = std::array::from_fn(|term| {
                    i128::from(densities[0][axis]) * MOMENTS[0][j][term]
                        + i128::from(densities[1][axis]) * MOMENTS[1][j][term]
                });
                assert_eq!(*row, expected);
            }
        }
        assert_eq!(
            paired_work(&numerators, &densities, &loads),
            i128::from(work) * denominator * DENSITY_SCALE
        );
        assert_eq!(state.power().mechanical_power(), f64::from(work));
        assert_eq!(solution.electrode_power(), steady_heat + f64::from(work));
        assert_eq!(solution.electrical_balance_residual(), 0.0);

        let certificate = accepted.certificate().unwrap();
        assert_eq!(certificate.gap_upper(), 0.0);
        assert_eq!(certificate.reported_heat(), steady_heat);
        let interval = certificate.steady_heat();
        assert_eq!([interval.lower(), interval.upper()], [steady_heat; 2]);
    }
}

#[test]
fn duplicate_pieces_incomplete_coverage_and_wrong_parents_are_refused() {
    let mut duplicate = PIECES;
    duplicate[1] = duplicate[0];
    assert_eq!(
        TetraTransfer::new(&CONDUCTOR, &FIELD, &duplicate).unwrap_err(),
        TetraTransferError::UnseparatedPieces {
            first: 0,
            second: 1,
        }
    );
    assert_eq!(
        TetraTransfer::new(&CONDUCTOR, &FIELD, &PIECES[1..]).unwrap_err(),
        TetraTransferError::Coverage {
            mesh: TetraMesh::Conductor,
            cell: 0,
            parent_volume6: 108,
            piece_volume6: 72,
        }
    );
    let whole_field = [[O, B, C, D]];
    let conductor_half = [CONDUCTOR[0]];
    let only_piece = [piece(0, 0, conductor_half[0])];
    assert_eq!(
        TetraTransfer::new(&conductor_half, &whole_field, &only_piece).unwrap_err(),
        TetraTransferError::Coverage {
            mesh: TetraMesh::Field,
            cell: 0,
            parent_volume6: 216,
            piece_volume6: 108,
        }
    );
    let mut wrong_parent = PIECES;
    wrong_parent[0].field = 1;
    assert_eq!(
        TetraTransfer::new(&CONDUCTOR, &FIELD, &wrong_parent).unwrap_err(),
        TetraTransferError::OutsideParent {
            piece: 0,
            mesh: TetraMesh::Field,
            cell: 1,
        }
    );
}

#[test]
fn coplanar_parents_and_refinement_pieces_are_refused() {
    let coplanar = [O, M, P, N];
    assert_eq!(
        TetraTransfer::new(&[coplanar], &[coplanar], &[]).unwrap_err(),
        TetraTransferError::DegenerateParent {
            mesh: TetraMesh::Conductor,
            cell: 0,
        }
    );
    let mut pieces = PIECES.to_vec();
    pieces.push(piece(0, 0, [O, M, P, [1, 1, 0]]));
    assert_eq!(
        TetraTransfer::new(&CONDUCTOR, &FIELD, &pieces).unwrap_err(),
        TetraTransferError::DegeneratePiece {
            piece: PIECES.len()
        }
    );
}

#[test]
fn overlapping_parents_and_absent_parent_indices_are_refused() {
    assert_eq!(
        TetraTransfer::new(&CONDUCTOR, &[FIELD[0]; 2], &PIECES).unwrap_err(),
        TetraTransferError::UnseparatedParents {
            mesh: TetraMesh::Field,
            first: 0,
            second: 1,
        }
    );
    let mut pieces = PIECES;
    pieces[0].conductor = CONDUCTOR.len();
    assert_eq!(
        TetraTransfer::new(&CONDUCTOR, &FIELD, &pieces).unwrap_err(),
        TetraTransferError::ParentIndex {
            piece: 0,
            mesh: TetraMesh::Conductor,
            cell: CONDUCTOR.len(),
        }
    );
}

#[test]
fn touching_cells_have_zero_cross_moments_with_either_vertex_order() {
    let original_pieces = [piece(0, 0, CONDUCTOR[0]), piece(1, 1, CONDUCTOR[1])];
    let original = TetraTransfer::new(&CONDUCTOR, &CONDUCTOR, &original_pieces).unwrap();
    let mut reversed = CONDUCTOR;
    reversed[0].swap(0, 1);
    reversed[1].swap(0, 1);
    let pieces = [piece(0, 0, reversed[0]), piece(1, 1, reversed[1])];
    let transfer = TetraTransfer::new(&CONDUCTOR, &reversed, &pieces).unwrap();
    for cell in 0..CONDUCTOR.len() {
        assert_eq!(
            transfer.overlap_moment_numerators(cell, cell),
            original.overlap_moment_numerators(cell, cell)
        );
    }
    assert_eq!(transfer.overlap_moment_numerators(0, 1), Some([0; 4]));
    assert_eq!(transfer.overlap_moment_numerators(1, 0), Some([0; 4]));
    assert_eq!(transfer.overlap_moment_numerators(2, 0), None);
    assert_eq!(
        transfer.weak_load(&[[0; 3]]).unwrap_err(),
        TetraTransferError::Shape {
            mesh: TetraMesh::Conductor,
            expected: 2,
            actual: 1,
        }
    );
}

#[test]
fn full_range_ticks_and_signed_inputs_keep_action_numerators_exact() {
    let lo = i16::MIN;
    let hi = i16::MAX;
    let tet = [[lo; 3], [hi, lo, lo], [lo, hi, lo], [lo, lo, hi]];
    let transfer = TetraTransfer::new(&[tet], &[tet], &[piece(0, 0, tet)]).unwrap();
    let width = i128::from(hi) - i128::from(lo);
    let volume6 = width.pow(3);
    let coordinate_moment = volume6 * (3 * i128::from(lo) + i128::from(hi));
    let expected = [
        4 * volume6,
        coordinate_moment,
        coordinate_moment,
        coordinate_moment,
    ];
    assert_eq!(transfer.overlap_moment_numerators(0, 0), Some(expected));
    assert_eq!(
        transfer.integrate_field(&[[[i32::MAX; 4]; 3]]).unwrap(),
        [[expected.iter().sum::<i128>() * i128::from(i32::MAX); 3]]
    );
    assert_eq!(
        transfer.weak_load(&[[i32::MIN; 3]]).unwrap(),
        [[expected.map(|moment| moment * i128::from(i32::MIN)); 3]]
    );
}
