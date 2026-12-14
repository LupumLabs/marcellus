use super::{HallError, Shape, evaluate};

#[test]
fn checks_shape_and_potential_count() {
    assert_eq!(
        Shape::new([1, 0, 3], 9),
        Err(HallError::EmptyAxis { axis: 1 })
    );
    for extents in [[usize::MAX, 2, 1], [usize::MAX, 1, 2]] {
        assert_eq!(
            Shape::new(extents, u32::MAX),
            Err(HallError::SiteCountOverflow)
        );
    }
    assert_eq!(
        Shape::new([2, 1, 3], 5),
        Err(HallError::SiteLimit { count: 6, limit: 5 })
    );

    if let Ok(count) = usize::try_from(u64::from(u32::MAX) + 1) {
        assert_eq!(
            Shape::new([count, 1, 1], u32::MAX),
            Err(HallError::SiteLimit {
                count,
                limit: u32::MAX,
            })
        );
    }

    let shape = Shape::new([2, 1, 3], 6).unwrap();
    assert_eq!(shape.site_count(), 6);
    for potential in [&[][..], &[[0; 3]; 7][..]] {
        assert_eq!(
            evaluate(shape, potential, [0; 3], 1).unwrap_err(),
            HallError::PotentialCount {
                expected: 6,
                actual: potential.len(),
            }
        );
    }
}

#[test]
fn coincident_centered_neighbors_cancel() {
    let shape = Shape::new([1, 2, 2], 4).unwrap();
    let potential = [
        [i16::MIN, i16::MAX, i16::MIN],
        [i16::MAX, i16::MIN, i16::MAX],
        [1, 0, -1],
        [3, 6, 9],
    ];
    let tangent = evaluate(shape, &potential, [3, -5, 7], i16::MIN).unwrap();

    assert_eq!(tangent.magnetic_numerators, [[6, -10, 14]; 4]);
    assert_eq!(tangent.current_numerators, [[0; 3]; 4]);
    assert_eq!(tangent.electric_numerators, [[0; 3]; 4]);
    assert_eq!(tangent.magnetic_rate_numerators, [[0; 3]; 4]);
    assert_eq!(tangent.energy_rate_numerator, 0);
    assert_eq!(tangent.helicity_rate_numerator, None);
}

#[test]
fn two_site_gather_counts_both_wrapped_neighbors() {
    let shape = Shape::new([2, 1, 3], 6).unwrap();
    // Only x=0 carries the z mode. Gathering in x averages the two
    // columns at each z, giving half the unit-guide whistler amplitude.
    let potential = [[0; 3], [0; 3], [0, -1, 0], [0; 3], [0, 1, 0], [0; 3]];
    let tangent = evaluate(shape, &potential, [0, 0, 1], 1).unwrap();

    assert_eq!(
        tangent.magnetic_rate_numerators,
        [
            [0, 384, 0],
            [0, 384, 0],
            [0, -192, 0],
            [0, -192, 0],
            [0, -192, 0],
            [0, -192, 0],
        ]
    );
}

#[test]
fn maximal_mantissas_keep_large_terms_exact() {
    let shape = Shape::new([3, 3, 3], 27).unwrap();
    let potential: [[i16; 3]; 27] = std::array::from_fn(|site| {
        [0, 1, 2].map(|component| {
            if (17 * site + 11 * component) % 13 < 6 {
                i16::MIN
            } else {
                i16::MAX
            }
        })
    });
    let guide = [i16::MIN, i16::MAX, i16::MIN];
    let tangent = evaluate(shape, &potential, guide, i16::MIN).unwrap();

    assert_eq!(tangent.magnetic_numerators[0], [-131_071, 65_534, -131_071]);
    assert_eq!(tangent.current_numerators[0], [-196_605, 131_070, 65_535]);
    assert_eq!(
        tangent.electric_numerators[0],
        [
            -5_066_343_424_327_680,
            5_207_205_464_801_280,
            9_428_995_112_140_800,
        ]
    );
    assert_eq!(
        tangent.magnetic_rate_numerators[0],
        [
            14_495_776_616_448_000,
            -8_162_611_116_441_600,
            -10_554_937_967_738_880,
        ]
    );
    assert_eq!(tangent.energy_rate_numerator, 0);
    assert_eq!(tangent.helicity_rate_numerator, None);

    let zero_guide = evaluate(shape, &potential, [0; 3], i16::MIN).unwrap();
    assert_eq!(zero_guide.energy_rate_numerator, 0);
    assert_eq!(zero_guide.helicity_rate_numerator, Some(0));

    let zero_coefficient = evaluate(shape, &potential, [0; 3], 0).unwrap();
    assert_eq!(
        zero_coefficient.magnetic_numerators,
        zero_guide.magnetic_numerators
    );
    assert_eq!(
        zero_coefficient.current_numerators,
        zero_guide.current_numerators
    );
    assert_eq!(zero_coefficient.electric_numerators, [[0; 3]; 27]);
    assert_eq!(zero_coefficient.magnetic_rate_numerators, [[0; 3]; 27]);
    assert_eq!(zero_coefficient.energy_rate_numerator, 0);
    assert_eq!(zero_coefficient.helicity_rate_numerator, Some(0));
}
