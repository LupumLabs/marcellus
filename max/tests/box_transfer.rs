//! Exact native controls for registered box transfer.

use max::Axis;
use max::mesh::{BoxIndex, BoxTransfer, BoxTransferError};

const CONDUCTOR: [&[u16]; 3] = [&[0, 50, 100]; 3];
const FIELD: [&[u16]; 3] = [&[0, 28, 70, 100], &[0, 38, 63, 100], &[0, 31, 74, 100]];
const COMPONENT: [i32; 3] = [1, 2, -1];
const AXES: [Axis; 3] = [Axis::X, Axis::Y, Axis::Z];

fn axis_number(axis: Axis) -> usize {
    match axis {
        Axis::X => 0,
        Axis::Y => 1,
        Axis::Z => 2,
    }
}

fn fixture_indices(axis: usize, shape: [usize; 3]) -> impl Iterator<Item = BoxIndex> {
    (0..shape[0]).flat_map(move |x| {
        (0..shape[1]).flat_map(move |y| {
            (0..shape[2]).map(move |z| BoxIndex {
                axis: AXES[axis],
                knots: [x, y, z],
            })
        })
    })
}

// For a constant current the longitudinal normalized edge basis integrates
// to one. Across the other two directions each basis is a triangular hat,
// whose integral is half the sum of its adjacent widths.
fn independent_volume_load(edge: &BoxIndex) -> (i128, i128) {
    let a = axis_number(edge.axis);
    let mut numerator = i128::from(COMPONENT[a]);
    for (d, grid) in FIELD.into_iter().enumerate() {
        if d != a {
            let knot = edge.knots[d];
            numerator *= i128::from(grid[(knot + 1).min(3)] - grid[knot.saturating_sub(1)]);
        }
    }
    (numerator, 4 * 100 * 100)
}

// Integrate each hat by evaluating its quadratic primitive on each
// intersecting grid segment. This independently checks every assembled row
// and column, including coefficients unused by the constant-field pairing.
fn primitive_hat_average(grid: &[u16], knot: usize, interval: [u16; 2]) -> (i128, i128) {
    let [low, high] = interval;
    let mut numerator = 0;
    let mut denominator = 1;
    for (wing, endpoints) in grid.windows(2).enumerate() {
        let start = low.max(endpoints[0]);
        let end = high.min(endpoints[1]);
        if end <= start {
            continue;
        }
        let primitive_difference = if wing + 1 == knot {
            i128::from(end - endpoints[0]).pow(2) - i128::from(start - endpoints[0]).pow(2)
        } else if wing == knot {
            i128::from(endpoints[1] - start).pow(2) - i128::from(endpoints[1] - end).pow(2)
        } else {
            continue;
        };
        let wing_denominator = 2 * i128::from(endpoints[1] - endpoints[0]);
        numerator = numerator * wing_denominator + primitive_difference * denominator;
        denominator *= wing_denominator;
    }
    (numerator, denominator * i128::from(high - low))
}

fn independent_volume_coefficient(
    conductor: [&[u16]; 3],
    field: [&[u16]; 3],
    face: &BoxIndex,
    edge: &BoxIndex,
) -> (i128, i128) {
    if face.axis != edge.axis {
        return (0, 1);
    }
    let normal = axis_number(face.axis);
    let mut numerator = 1;
    let mut denominator = 1;
    for d in 0..3 {
        let c = face.knots[d];
        let f = edge.knots[d];
        let (top, bottom) = if d == normal {
            primitive_hat_average(conductor[d], c, [field[d][f], field[d][f + 1]])
        } else {
            primitive_hat_average(field[d], f, [conductor[d][c], conductor[d][c + 1]])
        };
        numerator *= top;
        denominator *= bottom;
    }
    (numerator, denominator)
}

fn point_hat(grid: &[u16], knot: usize, point: u16) -> (i128, i128) {
    let peak = grid[knot];
    if point == peak {
        (1, 1)
    } else if point < peak && knot > 0 && point > grid[knot - 1] {
        (
            i128::from(point - grid[knot - 1]),
            i128::from(peak - grid[knot - 1]),
        )
    } else if point > peak && knot + 1 < grid.len() && point < grid[knot + 1] {
        (
            i128::from(grid[knot + 1] - point),
            i128::from(grid[knot + 1] - peak),
        )
    } else {
        (0, 1)
    }
}

// Reference line-load deposition integrates on the centre-to-centre path,
// rather than over transverse boxes. The fixture's common denominator
// contains all the three field width factors used by each line coefficient.
fn independent_path_numerator(face: &BoxIndex, edge: &BoxIndex, denominator: i128) -> i128 {
    if face.axis != edge.axis {
        return 0;
    }
    let a = axis_number(face.axis);
    let (tail, head) = [(0_u16, 25_u16), (25, 75), (75, 100)][face.knots[a]];
    let field_edge = (FIELD[a][edge.knots[a]], FIELD[a][edge.knots[a] + 1]);
    let mut top = i128::from(
        head.min(field_edge.1)
            .saturating_sub(tail.max(field_edge.0)),
    );
    let mut bottom = i128::from(field_edge.1 - field_edge.0);
    for (d, grid) in FIELD.into_iter().enumerate() {
        if d != a {
            let (hat, width) = point_hat(grid, edge.knots[d], [25, 75][face.knots[d]]);
            top *= hat;
            bottom *= width;
        }
    }
    assert_eq!(denominator % bottom, 0);
    top * (denominator / bottom)
}

#[test]
fn shifted_box_volume_transfer_matches_every_manufactured_edge_load() {
    let transfer = BoxTransfer::new(CONDUCTOR, FIELD).unwrap();
    let expected_faces: Vec<_> = fixture_indices(0, [3, 2, 2])
        .chain(fixture_indices(1, [2, 3, 2]))
        .chain(fixture_indices(2, [2, 2, 3]))
        .collect();
    let expected_edges: Vec<_> = fixture_indices(0, [3, 4, 4])
        .chain(fixture_indices(1, [4, 3, 4]))
        .chain(fixture_indices(2, [4, 4, 3]))
        .collect();
    assert_eq!(transfer.faces(), expected_faces);
    assert_eq!(transfer.edges(), expected_edges);
    assert_eq!(expected_faces.len(), 36);
    assert_eq!(expected_edges.len(), 144);

    let denominator = i128::from(transfer.denominator());
    assert_eq!(denominator, 42_000 * 3_515_000 * 3_465_800);
    let mut nonzero = 0;
    for (row, face) in expected_faces.iter().enumerate() {
        for (col, edge) in expected_edges.iter().enumerate() {
            let (top, bottom) = independent_volume_coefficient(CONDUCTOR, FIELD, face, edge);
            let actual = i128::from(transfer.coefficient_numerator(row, col).unwrap());
            assert_eq!(
                actual * bottom,
                top * denominator,
                "coefficient ({row}, {col})"
            );
            nonzero += usize::from(actual != 0);
        }
    }
    assert_eq!(nonzero, 756);

    assert_eq!(
        i128::from(transfer.coefficient_numerator(0, 0).unwrap()) * 62_500,
        5_301 * denominator
    );

    // Voltages are supplied in centivolts and currents in quarter amperes.
    let voltages: Vec<_> = expected_edges
        .iter()
        .map(|edge| {
            let a = axis_number(edge.axis);
            let k = edge.knots[a];
            COMPONENT[a] * i32::from(FIELD[a][k + 1] - FIELD[a][k])
        })
        .collect();
    let currents: Vec<_> = expected_faces
        .iter()
        .map(|face| COMPONENT[axis_number(face.axis)])
        .collect();
    let face_voltages = transfer.voltage(&voltages).unwrap();
    let loads = transfer.weak_load(&currents).unwrap();

    let mut side_supplies = [0; 6];
    for (row, (face, &voltage)) in expected_faces.iter().zip(&face_voltages).enumerate() {
        let a = axis_number(face.axis);
        let plane = face.knots[a];
        let length = [25, 50, 25][plane];
        assert_eq!(
            voltage,
            i128::from(COMPONENT[a] * length) * denominator,
            "face {row}"
        );
        if plane == 0 {
            side_supplies[2 * a] += currents[row];
        } else if plane == 2 {
            side_supplies[2 * a + 1] -= currents[row];
        }
    }
    assert_eq!(side_supplies, [4, -4, 8, -8, -4, 4]);

    let mut path_loads = Vec::new();
    let mut totals = [[0; 3]; 2];
    for (column, (edge, &load)) in expected_edges.iter().zip(&loads).enumerate() {
        let (volume, area_scale) = independent_volume_load(edge);
        assert_eq!(
            load * area_scale,
            volume * 4 * denominator,
            "field edge {column}: {edge:?}"
        );
        let path_load: i128 = expected_faces
            .iter()
            .zip(&currents)
            .map(|(face, &current)| {
                i128::from(current) * independent_path_numerator(face, edge, denominator)
            })
            .sum();
        let a = axis_number(edge.axis);
        totals[0][a] += load;
        totals[1][a] += path_load;
        path_loads.push(path_load);
    }

    let circuit_work: i128 = currents
        .iter()
        .zip(face_voltages)
        .map(|(&current, voltage)| i128::from(current) * voltage)
        .sum();
    let field_work: i128 = voltages
        .iter()
        .zip(&loads)
        .map(|(&voltage, &load)| i128::from(voltage) * load)
        .sum();
    let path_work: i128 = voltages
        .iter()
        .zip(&path_loads)
        .map(|(&voltage, &load)| i128::from(voltage) * load)
        .sum();
    let six_watts = 6 * 4 * 100 * denominator;
    assert_eq!(circuit_work, six_watts);
    assert_eq!(field_work, six_watts);
    assert_eq!(path_work, six_watts);
    assert_eq!(totals[0], totals[1]);
    assert_ne!(
        path_loads, loads,
        "the line-path control has incorrect basis loads"
    );
}

#[test]
fn unequal_axis_registrations_and_actions_match_volume_pairing() {
    let conductor: [&[u16]; 3] = [&[0, 12], &[0, 5, 12], &[0, 3, 8, 12]];
    let field: [&[u16]; 3] = [&[0, 4, 9, 12], &[0, 12], &[0, 7, 12]];
    let transfer = BoxTransfer::new(conductor, field).unwrap();
    let expected_faces: Vec<_> = fixture_indices(0, [2, 2, 3])
        .chain(fixture_indices(1, [1, 3, 3]))
        .chain(fixture_indices(2, [1, 2, 4]))
        .collect();
    let expected_edges: Vec<_> = fixture_indices(0, [3, 2, 3])
        .chain(fixture_indices(1, [4, 1, 3]))
        .chain(fixture_indices(2, [4, 2, 2]))
        .collect();
    assert_eq!(transfer.faces(), expected_faces);
    assert_eq!(transfer.edges(), expected_edges);

    let denominator = i128::from(transfer.denominator());
    assert_eq!(denominator, 1_440 * 840 * 4_200);
    let currents: Vec<_> = (0..29).map(|row| row - 13).collect();
    let voltages: Vec<_> = (0..46).map(|col| 23 - col).collect();
    let mut expected_voltage = vec![0; expected_faces.len()];
    let mut expected_load = vec![0; expected_edges.len()];
    for (row, face) in expected_faces.iter().enumerate() {
        for (col, edge) in expected_edges.iter().enumerate() {
            let (top, bottom) = independent_volume_coefficient(conductor, field, face, edge);
            let scaled_top = top * denominator;
            assert_eq!(scaled_top % bottom, 0);
            let coefficient = scaled_top / bottom;
            assert_eq!(
                transfer.coefficient_numerator(row, col).map(i128::from),
                Some(coefficient),
                "coefficient ({row}, {col})"
            );
            expected_voltage[row] += coefficient * i128::from(voltages[col]);
            expected_load[col] += coefficient * i128::from(currents[row]);
        }
    }
    assert_eq!(transfer.voltage(&voltages).unwrap(), expected_voltage);
    assert_eq!(transfer.weak_load(&currents).unwrap(), expected_load);
}

#[test]
fn retained_slab_projection_has_a_signed_physical_residual() {
    let unit = &[0, 1];
    let full = BoxTransfer::new([unit, unit, &[0, 2]], [unit, unit, &[0, 1, 2]]).unwrap();
    let retained = BoxTransfer::new([unit; 3], [unit; 3]).unwrap();
    let full_scale = i128::from(full.denominator());
    let retained_scale = i128::from(retained.denominator());
    let current = -2_i32;
    let i = i128::from(current);

    let work = |transfer: &BoxTransfer, height: i32, a: i32, b: i32| {
        // Face integrals of i e_x and edge integrals of a ∇[x(z−1)] + b y e_x.
        let fluxes: Vec<_> = transfer
            .faces()
            .iter()
            .map(|face| {
                if face.axis == Axis::X {
                    height * current
                } else {
                    0
                }
            })
            .collect();
        let voltages: Vec<_> = transfer
            .edges()
            .iter()
            .map(|edge| {
                // With unit spacing, each knot index is also its physical coordinate.
                let [x, y, z] = edge.knots.map(|knot| i32::try_from(knot).unwrap());
                match edge.axis {
                    Axis::X => a * (z - 1) + b * y,
                    Axis::Y => 0,
                    Axis::Z => a * x,
                }
            })
            .collect();
        if height == 1 {
            assert_eq!(voltages, [-a, 0, b - a, b, 0, 0, 0, 0, 0, 0, a, a]);
        }
        let voltage = transfer.voltage(&voltages).unwrap();
        let load = transfer.weak_load(&fluxes).unwrap();
        assert_eq!(voltage.len(), transfer.faces().len());
        assert_eq!(load.len(), transfer.edges().len());
        let scale = i128::from(transfer.denominator());
        for (edge, &entry) in transfer.edges().iter().zip(&load) {
            // The x-edge basis integrates to one along x and to 1/2 along y.
            // Its z hat integrates to 1 at an interior knot and 1/2 at an endpoint.
            let interior = edge.knots[2] == 1 && height == 2;
            let weight = i128::from(edge.axis == Axis::X) * (1 + i128::from(interior));
            assert_eq!(4 * entry, i * scale * weight);
        }
        let current_work: i128 = fluxes
            .iter()
            .zip(voltage)
            .map(|(&n, v)| i128::from(n) * v)
            .sum();
        let field_work: i128 = voltages
            .iter()
            .zip(load)
            .map(|(&n, v)| i128::from(n) * v)
            .sum();
        assert_eq!(current_work, field_work);
        current_work
    };

    let raw_gradient = work(&retained, 1, 1, 0);
    let raw_complement = work(&retained, 1, 0, 1);
    assert_eq!(2 * raw_gradient, -i * retained_scale);
    assert_eq!(2 * raw_complement, i * retained_scale);
    for (a, b) in [(2, 0), (2, 3), (0, 3)] {
        let reference = work(&full, 2, a, b);
        let raw = work(&retained, 1, a, b);
        // Integrate a(z−1) + b y over the full box and bottom slab, respectively.
        assert_eq!(reference, i * i128::from(b) * full_scale);
        assert_eq!(2 * raw, i * i128::from(b - a) * retained_scale);

        // The full volume Gram is diag(4/3, 2/3), so Q removes only a.
        // Applying Q on the field and Qᵀ on the coordinate load gives the same work.
        let projected = work(&retained, 1, 0, b);
        assert_eq!(projected, i128::from(b) * raw_complement);
        assert_eq!(projected, raw - i128::from(a) * raw_gradient);

        let residual = projected * full_scale - reference * retained_scale;
        let scale = full_scale * retained_scale;
        assert_eq!(2 * residual, -i * i128::from(b) * scale);
        if a == 0 {
            // Current energy is 2i². On this probe the volume and graph energies
            // are 2b²/3 and 8b²/3, since curl(y e_x) = −e_z and ℓ = 1.
            // The probe attains the squared volume and graph bounds 3/16 and 3/64.
            let energy_product = 2 * i.pow(2) * i128::from(b).pow(2) * scale.pow(2);
            assert_eq!(16 * residual.pow(2), 2 * energy_product);
            assert_eq!(64 * residual.pow(2), 8 * energy_product);
            assert!(residual > 0);
        }
    }
}

#[test]
fn retained_chart_actions_attain_the_curved_slab_bounds() {
    let grid: [&[u16]; 3] = [&[0, 1]; 3];
    let transfer = BoxTransfer::new(grid, grid).unwrap();
    let scale = i128::from(transfer.denominator());
    let current = -2;
    let fluxes = [current, current, 0, 0, 0, 0];
    for (a, b, field_diagonal, bound_num, bound_den) in
        [(45, 103, 30, 333, 1288), (135, 103, 120, 1071, 11024)]
    {
        // The Piola maps preserve these moments along the sheared faces and edges.
        let circulations = [-a, 0, b - a, b, 0, 0, 0, 0, 0, 0, a, a];
        let voltage_work: i128 = fluxes
            .iter()
            .zip(transfer.voltage(&circulations).unwrap())
            .map(|(&flux, voltage)| i128::from(flux) * voltage)
            .sum();
        let load_work: i128 = circulations
            .iter()
            .zip(transfer.weak_load(&fluxes).unwrap())
            .map(|(&circulation, load)| i128::from(circulation) * load)
            .sum();
        assert_eq!(load_work, voltage_work);

        let (i, a, b) = (i128::from(current), i128::from(a), i128::from(b));
        assert_eq!(2 * voltage_work, i * (b - a) * scale);
        let residual = voltage_work - i * b * scale;
        // Clear the chart denominator and the physical energy denominators 3 and 45.
        let field_energy_times_45 = 88 * a.pow(2) - 30 * a * b + field_diagonal * b.pow(2);
        assert_eq!(
            135 * bound_den * residual.pow(2),
            bound_num * 8 * i.pow(2) * field_energy_times_45 * scale.pow(2)
        );
    }
}

#[test]
fn terminal_transverse_edge_is_valid_for_both_actions() {
    let grid: [&[u16]; 3] = [&[0, 1]; 3];
    let transfer = BoxTransfer::new(grid, grid).unwrap();
    let face = BoxIndex {
        axis: Axis::X,
        knots: [1, 0, 0],
    };
    let edge = BoxIndex {
        axis: Axis::Y,
        knots: [1, 0, 1],
    };
    assert_eq!(transfer.faces()[1], face);
    assert_eq!(transfer.edges()[7], edge);
    assert_eq!(transfer.denominator(), 8);

    // The y edge may sit at the last x knot. An x-segment lookup there
    // would be out of bounds. Only the two y faces couple to this edge.
    let mut voltages = [0; 12];
    voltages[7] = 1;
    assert_eq!(transfer.voltage(&voltages).unwrap(), [0, 0, 1, 1, 0, 0]);
    let mut currents = [0; 6];
    currents[1] = 1;
    assert_eq!(
        transfer.weak_load(&currents).unwrap(),
        [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
    );
}

#[test]
fn exact_scaling_and_work_can_require_wider_arithmetic() {
    let knots: [&[u16]; 3] = [&[0, 1024, 2048]; 3];
    let transfer = BoxTransfer::new(knots, knots).unwrap();
    let denominator = transfer.denominator();
    assert_eq!(denominator, 1_u64 << 63);
    assert!(denominator.checked_mul(100).is_none());
    assert_eq!(u128::from(denominator) * 100, 100_u128 << 63);

    let currents = vec![i32::MIN; transfer.faces().len()];
    let voltages = vec![i32::MIN; transfer.edges().len()];
    let face_voltages = transfer.voltage(&voltages).unwrap();
    let loads = transfer.weak_load(&currents).unwrap();
    for (inputs, outputs) in [(&currents, &face_voltages), (&voltages, &loads)] {
        // Each product fits in i128 on this pair. Their nonnegative sum overflows.
        let work = inputs
            .iter()
            .zip(outputs)
            .try_fold(0_i128, |sum, (&input, &output)| {
                sum.checked_add(i128::from(input).checked_mul(output).unwrap())
            });
        assert!(work.is_none());
    }
}

#[test]
fn repeated_width_keeps_a_representable_denominator() {
    let conductor_x = [0, 757, 1518, 2291, 3072, 11264, 19456];
    let field_x: Vec<u16> = (0..=19456).step_by(512).collect();
    let unit: &[u16] = &[0, 1];

    // The first five widths are coprime. Multiplying by the repeated
    // width before dividing by its gcd would overflow.
    let lcm = 757_u64 * 761 * 773 * 781 * 8192;
    assert!(lcm.checked_mul(8192).is_none());
    let transfer = BoxTransfer::new([&conductor_x, unit, unit], [&field_x, unit, unit]).unwrap();
    assert_eq!(transfer.denominator(), 8 * lcm * 512);
}

#[test]
fn matching_box_fallback_preserves_both_volume_actions() {
    let wide: [&[u16]; 3] = [&[0, 100, 201]; 3];
    let small: [&[u16]; 3] = [&[0, 2, 5]; 3];
    let reduced = BoxTransfer::new(wide, wide).unwrap();
    let regular = BoxTransfer::new(small, small).unwrap();

    assert_eq!(reduced.denominator(), 8);
    assert_eq!(regular.denominator(), 8 * 6_u64.pow(6));
    assert_eq!(reduced.faces(), regular.faces());
    assert_eq!(reduced.edges(), regular.edges());
    assert_eq!(reduced.faces().len(), 36);
    assert_eq!(reduced.edges().len(), 54);

    let currents: Vec<_> = (0..36).map(|row| row - 17).collect();
    let voltages: Vec<_> = (0..54).map(|col| 53 - 2 * col).collect();
    let mut expected_voltage = vec![0; currents.len()];
    let mut expected_load = vec![0; voltages.len()];
    let regular_factor = i128::from(regular.denominator() / reduced.denominator());
    let mut nonzero = 0;

    for (row, face) in reduced.faces().iter().enumerate() {
        for (col, edge) in reduced.edges().iter().enumerate() {
            let (top, bottom) = independent_volume_coefficient(wide, wide, face, edge);
            let scaled_top = top * i128::from(reduced.denominator());
            assert_eq!(scaled_top % bottom, 0);
            let coefficient = scaled_top / bottom;
            assert_eq!(
                reduced.coefficient_numerator(row, col).map(i128::from),
                Some(coefficient),
            );
            assert_eq!(
                regular.coefficient_numerator(row, col).map(i128::from),
                Some(coefficient * regular_factor),
            );
            expected_voltage[row] += coefficient * i128::from(voltages[col]);
            expected_load[col] += coefficient * i128::from(currents[row]);
            nonzero += usize::from(coefficient != 0);
        }
    }

    assert_eq!(nonzero, 192);
    assert_eq!(reduced.voltage(&voltages).unwrap(), expected_voltage);
    assert_eq!(reduced.weak_load(&currents).unwrap(), expected_load);
    assert_eq!(
        regular.voltage(&voltages).unwrap(),
        expected_voltage
            .iter()
            .map(|value| value * regular_factor)
            .collect::<Vec<_>>(),
    );
    assert_eq!(
        regular.weak_load(&currents).unwrap(),
        expected_load
            .iter()
            .map(|value| value * regular_factor)
            .collect::<Vec<_>>(),
    );

    let mismatched: [&[u16]; 3] = [wide[0], wide[1], &[0, 101, 201]];
    assert_eq!(
        BoxTransfer::new(wide, mismatched).unwrap_err(),
        BoxTransferError::Denominator
    );
}

#[test]
fn only_matching_grids_recover_from_denominator_overflow() {
    let regular: [&[u16]; 3] = [&[0, 1024, 2048]; 3];
    let coarser_x: [&[u16]; 3] = [&[0, 2048], regular[1], regular[2]];
    // The axis scales are 2^22, 2^21, and 2^21, so the last product is 2^64.
    assert_eq!(
        BoxTransfer::new(regular, coarser_x).unwrap_err(),
        BoxTransferError::Denominator
    );

    // The first product overflows. A wrapping product would still fit
    // when multiplied by the third scale.
    let wide_xy: [&[u16]; 3] = [&[0, 47_000], &[0, 47_000], &[0, 2]];
    assert_eq!(BoxTransfer::new(wide_xy, wide_xy).unwrap().denominator(), 8);
    let finer_z: [&[u16]; 3] = [wide_xy[0], wide_xy[1], &[0, 1, 2]];
    assert_eq!(
        BoxTransfer::new(wide_xy, finer_z).unwrap_err(),
        BoxTransferError::Denominator
    );

    // The first axis LCM exceeds u64. Distinct axis lengths expose reordering.
    let primes = [0, 997, 1988, 2971, 3948, 4919, 5886, 6839];
    let wide_x: [&[u16]; 3] = [&primes, &[0, 1], &[0, 1, 2]];
    let reduced = BoxTransfer::new(wide_x, wide_x).unwrap();
    let expected_faces: Vec<_> = fixture_indices(0, [8, 1, 2])
        .chain(fixture_indices(1, [7, 2, 2]))
        .chain(fixture_indices(2, [7, 1, 3]))
        .collect();
    let expected_edges: Vec<_> = fixture_indices(0, [7, 2, 3])
        .chain(fixture_indices(1, [8, 1, 3]))
        .chain(fixture_indices(2, [8, 2, 2]))
        .collect();
    assert_eq!(reduced.denominator(), 8);
    assert_eq!(reduced.faces(), expected_faces);
    assert_eq!(reduced.edges(), expected_edges);
}

#[test]
fn registration_capacity_limits_are_inclusive() {
    let over_pair_limit: [&[u16]; 3] = [&[0, 100, 201, 301, 402, 502, 603]; 3];
    assert_eq!(
        BoxTransfer::new(over_pair_limit, over_pair_limit).unwrap_err(),
        BoxTransferError::Capacity
    );

    let mut dense_x: Vec<_> = (u16::MAX - 64..=u16::MAX).collect();
    let x_extent = [dense_x[0], u16::MAX];
    let coarse: [&[u16]; 3] = [&x_extent, &[0, 1], &[0, 1]];
    assert_eq!(
        BoxTransfer::new(coarse, [&dense_x, coarse[1], coarse[2]]).unwrap_err(),
        BoxTransferError::Capacity
    );
    dense_x.remove(1);
    let transfer = BoxTransfer::new(coarse, [&dense_x, coarse[1], coarse[2]]).unwrap();
    assert_eq!(dense_x.len(), 64);
    assert_eq!(transfer.faces().len(), 6);
    assert_eq!(transfer.edges().len(), 508);

    let conductor: [&[u16]; 3] = [&[0, 7, 14], &[0, 7, 14, 21, 28], &[0, 11, 22, 33, 44]];
    let field_x: Vec<_> = (0..=14).step_by(2).collect();
    let field_y: Vec<_> = (0..=28).step_by(4).collect();
    let mut field_z: Vec<_> = (0..=44).step_by(4).collect();
    let transfer = BoxTransfer::new(conductor, [&field_x, &field_y, &field_z]).unwrap();
    assert_eq!(transfer.faces().len(), 128);
    assert_eq!(transfer.edges().len(), 2048);
    assert_eq!(transfer.voltage(&[0; 2048]).unwrap(), [0; 128]);
    assert_eq!(transfer.weak_load(&[0; 128]).unwrap(), [0; 2048]);

    field_z.insert(1, 2);
    assert_eq!(
        BoxTransfer::new(conductor, [&field_x, &field_y, &field_z]).unwrap_err(),
        BoxTransferError::Capacity
    );
}

#[test]
fn axis_admission_reports_the_first_error() {
    let valid: &[u16] = &[0, 4];
    let duplicate: &[u16] = &[0, 1, 1];
    let oversized: &[u16] = &[0; 65];

    // The conductor's y grid is empty. Only a valid x pair reaches it.
    for (conductor_x, field_x, expected) in [
        (oversized, duplicate, BoxTransferError::Capacity),
        (
            duplicate,
            oversized,
            BoxTransferError::ConductorKnots(Axis::X),
        ),
        (valid, oversized, BoxTransferError::Capacity),
        (valid, duplicate, BoxTransferError::FieldKnots(Axis::X)),
        (valid, &[1, 4][..], BoxTransferError::Support(Axis::X)),
        (valid, valid, BoxTransferError::ConductorKnots(Axis::Y)),
    ] {
        let conductor = [conductor_x, &[], valid];
        let field = [field_x, valid, valid];
        assert_eq!(BoxTransfer::new(conductor, field).unwrap_err(), expected);
    }
}

#[test]
fn registration_and_action_refuse_invalid_inputs() {
    let good: [&[u16]; 3] = [&[0, 100]; 3];
    assert_eq!(
        BoxTransfer::new([&[], good[1], good[2]], good).unwrap_err(),
        BoxTransferError::ConductorKnots(Axis::X)
    );
    assert_eq!(
        BoxTransfer::new(good, [good[0], good[1], &[0]]).unwrap_err(),
        BoxTransferError::FieldKnots(Axis::Z)
    );
    assert_eq!(
        BoxTransfer::new([&[1, 100], good[1], good[2]], good).unwrap_err(),
        BoxTransferError::Support(Axis::X)
    );
    assert_eq!(
        BoxTransfer::new([&[0, 0, 100], good[1], good[2]], good).unwrap_err(),
        BoxTransferError::ConductorKnots(Axis::X)
    );
    assert_eq!(
        BoxTransfer::new(good, [good[0], &[0, 99], good[2]]).unwrap_err(),
        BoxTransferError::Support(Axis::Y)
    );
    assert_eq!(
        BoxTransfer::new(good, [good[0], good[1], &[0, 100, 90]]).unwrap_err(),
        BoxTransferError::FieldKnots(Axis::Z)
    );

    let primes = [0, 997, 1988, 2971, 3948, 4919, 5886, 6839];
    assert_eq!(
        BoxTransfer::new([&primes, good[1], good[2]], [&[0, 6839], good[1], good[2]]).unwrap_err(),
        BoxTransferError::Denominator,
    );
    let transfer = BoxTransfer::new(good, good).unwrap();
    assert_eq!(
        transfer.voltage(&[]),
        Err(BoxTransferError::Shape {
            expected: 12,
            actual: 0
        })
    );
    assert_eq!(
        transfer.weak_load(&[0; 7]),
        Err(BoxTransferError::Shape {
            expected: 6,
            actual: 7
        })
    );
    assert_eq!(transfer.coefficient_numerator(6, 0), None);
    assert_eq!(transfer.coefficient_numerator(0, 12), None);
    assert_eq!(transfer.weak_load(&[0; 6]).unwrap(), [0; 12]);
}
