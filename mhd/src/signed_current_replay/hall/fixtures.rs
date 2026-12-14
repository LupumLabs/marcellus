use super::{Shape, evaluate};

#[test]
fn periodic_pulses_preserve_energy_and_helicity() {
    let shape = Shape::new([3, 3, 1], 9).unwrap();
    let mut potential = [[0; 3]; 9];
    potential[0][0] = 1;
    potential[4][2] = 1;
    let tangent = evaluate(shape, &potential, [0; 3], 1).unwrap();

    assert_eq!(tangent.energy_rate_numerator, 0);
    assert_eq!(tangent.helicity_rate_numerator, Some(0));
    assert_eq!(
        tangent.electric_numerators,
        [
            [0, -7, 0],
            [0, -10, 0],
            [0, -7, 0],
            [1, 10, 3],
            [1, 7, 1],
            [-2, 7, 0],
            [0, -3, -1],
            [1, 3, -3],
            [-1, 0, 0],
        ]
    );
    assert_eq!(
        tangent.magnetic_rate_numerators,
        [
            [-4, 0, 4],
            [-4, 0, 0],
            [0, 0, -4],
            [1, 1, 0],
            [3, -3, 4],
            [0, 2, -4],
            [3, -3, -4],
            [1, 1, -4],
            [0, 2, 8],
        ]
    );
    for values in [
        &tangent.magnetic_numerators,
        &tangent.magnetic_rate_numerators,
    ] {
        for y in 0..3 {
            for x in 0..3 {
                let dx = values[y * 3 + (x + 1) % 3][0] - values[y * 3 + (x + 2) % 3][0];
                let dy = values[((y + 1) % 3) * 3 + x][1] - values[((y + 2) % 3) * 3 + x][1];
                assert_eq!(dx + dy, 0);
            }
        }
    }

    for row in &mut potential {
        row[1] += 7;
    }
    let shifted = evaluate(shape, &potential, [0; 3], 1).unwrap();
    assert_eq!(shifted.electric_numerators, tangent.electric_numerators);
    assert_eq!(shifted.helicity_rate_numerator, Some(0));
}

#[test]
fn one_sided_gather_can_pass_energy_while_leaking_helicity() {
    let shape = Shape::new([3, 3, 1], 9).unwrap();
    let mut potential = [[0; 3]; 9];
    potential[0][0] = 1;
    potential[4][2] = 1;
    let tangent = evaluate(shape, &potential, [0; 3], 1).unwrap();
    // E = J × G B, in the same units as the paired assembly.
    let mismatched_emf = [
        [0, 0, 0],
        [0, -32, 0],
        [0, 0, 0],
        [-16, 32, 16],
        [16, 0, 0],
        [0, 0, 0],
        [0, -32, 0],
        [16, 32, -32],
        [-16, 0, 16],
    ];
    let pair = |field: &[[i64; 3]]| {
        field
            .iter()
            .zip(mismatched_emf)
            .map(|(u, e)| u.iter().zip(e).map(|(&u, e)| u * e).sum::<i64>())
            .sum::<i64>()
    };
    assert_eq!(-pair(&tangent.current_numerators), 0);
    assert_eq!(-2 * pair(&tangent.magnetic_numerators), 64); // 1/16 at denominator 1024.
}

#[test]
fn positive_guide_and_coefficient_give_positive_whistler_response() {
    let shape = Shape::new([1, 1, 3], 3).unwrap();
    let potential = [[0, 0, 0], [0, -1, 0], [0, 1, 0]];
    let positive = evaluate(shape, &potential, [0, 0, 1], 1).unwrap();
    assert_eq!(
        positive.magnetic_numerators,
        [[2, 0, 2], [-1, 0, 2], [-1, 0, 2]]
    );
    assert_eq!(
        positive.magnetic_rate_numerators,
        [[0, 768, 0], [0, -384, 0], [0, -384, 0]]
    );
    assert_eq!(positive.energy_rate_numerator, 0);
    assert_eq!(positive.helicity_rate_numerator, None);

    let reversed = evaluate(shape, &potential, [0, 0, 1], -1).unwrap();
    assert_eq!(
        reversed.magnetic_rate_numerators,
        [[0, -768, 0], [0, 384, 0], [0, 384, 0]]
    );
    assert_eq!(reversed.energy_rate_numerator, 0);
}

#[test]
fn asymmetric_grid_wraps_each_axis_in_x_fastest_order() {
    let shape = Shape::new([4, 3, 5], 60).unwrap();
    let at = |x: usize, y: usize, z: usize| x + 4 * (y + 3 * z);
    let mut potential = [[0; 3]; 60];
    potential[at(3, 2, 4)] = [1, -2, 3];
    potential[at(0, 0, 0)] = [0, 2, -1];
    potential[at(1, 2, 0)] = [2, 1, 0];
    let tangent = evaluate(shape, &potential, [0; 3], 1).unwrap();

    for (site, magnetic, electric, rate) in [
        (at(0, 2, 4), [0, 3, 2], [-232, -40, 66], [-120, 14, -34]),
        (at(3, 0, 4), [-3, 0, 1], [0, 154, 8], [32, -92, 58]),
        (at(3, 2, 0), [-2, -1, 0], [6, -46, -60], [22, -120, 224]),
    ] {
        assert_eq!(tangent.magnetic_numerators[site], magnetic);
        assert_eq!(tangent.electric_numerators[site], electric);
        assert_eq!(tangent.magnetic_rate_numerators[site], rate);
    }
    assert_eq!(tangent.energy_rate_numerator, 0);
    assert_eq!(tangent.helicity_rate_numerator, Some(0));
}
