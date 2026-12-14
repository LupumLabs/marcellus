use super::super::{InputField, NativeCtError, Shape, WorkLedger, evaluate, fixtures::step};
use super::{ideal_rate_row, site_neighbors};

fn assert_work_identities(work: WorkLedger) {
    assert_eq!(
        work.ideal_edge_work_numerator,
        work.ideal_magnetic_work_numerator
    );
    assert_eq!(
        work.ideal_magnetic_work_numerator,
        -work.lorentz_work_numerator
    );
    assert_eq!(
        work.joule_loss_numerator,
        -work.resistive_magnetic_work_numerator
    );
    assert_eq!(
        work.pressure_divergence_work_numerator,
        work.pressure_force_work_numerator
    );
    assert_eq!(
        work.viscous_loss_numerator,
        -work.viscous_force_work_numerator
    );
    assert!(work.joule_loss_numerator >= 0);
    assert!(work.viscous_loss_numerator >= 0);
}

fn sample(index: usize, seed: usize) -> i16 {
    ((index * index * (seed + 2) + index * (seed + 3) + seed) % 23) as i16 - 11
}

fn assert_closed_with_zero_cut_flux(field: &[[i64; 3]], extents: [usize; 3]) {
    for (site, row) in field.iter().enumerate() {
        let divergence: i64 = (0..3)
            .map(|axis| field[step(site, extents, axis, 1)][axis] - row[axis])
            .sum();
        assert_eq!(divergence, 0, "shape {extents:?}, site {site}");
    }
    for (axis, extent) in extents.into_iter().enumerate() {
        let stride = extents[..axis].iter().product::<usize>();
        let mut cuts = vec![0; extent];
        for (site, row) in field.iter().enumerate() {
            cuts[(site / stride) % extent] += row[axis];
        }
        assert_eq!(cuts, vec![0; extent], "shape {extents:?}, axis {axis}");
    }
}

#[test]
fn incidence_compositions_dual_charge_and_every_cut_are_exact() {
    for extents in [
        [4, 3, 5],
        [2, 3, 2],
        [1, 2, 3],
        [3, 1, 2],
        [2, 3, 1],
        [1; 3],
    ] {
        let sites = extents.iter().product::<usize>();
        let shape = Shape::new(extents, sites as u32).unwrap();
        let scalar: Vec<_> = (0..sites).map(|site| i64::from(sample(site, 4))).collect();
        let gradient: Vec<_> = (0..sites)
            .map(|site| {
                std::array::from_fn(|axis| scalar[step(site, extents, axis, 1)] - scalar[site])
            })
            .collect();
        let edge: Vec<_> = (0..sites)
            .map(|site| std::array::from_fn(|axis| i64::from(sample(site, axis + 7))))
            .collect();
        let curl = |field: &[[i64; 3]]| {
            (0..sites)
                .map(|site| ideal_rate_row(field, site, site_neighbors(&shape.layout, site).1))
                .collect::<Vec<_>>()
        };
        assert_eq!(curl(&gradient), vec![[0; 3]; sites]);
        assert_closed_with_zero_cut_flux(&curl(&edge), extents);

        let velocity: Vec<_> = (0..sites)
            .map(|site| std::array::from_fn(|axis| sample(site, axis + 1)))
            .collect();
        let flux: Vec<_> = (0..sites)
            .map(|site| std::array::from_fn(|axis| sample(site, axis + 6)))
            .collect();
        let pressure: Vec<_> = (0..sites).map(|site| sample(site, 2)).collect();
        let tangent = evaluate(shape, [2, 3, 5], &velocity, &flux, &pressure, [1, -3, 2]).unwrap();
        for (site, row) in tangent.current_numerators.iter().enumerate() {
            let dual_charge: i64 = (0..3)
                .map(|axis| {
                    tangent.current_numerators[step(site, extents, axis, -1)][axis] - row[axis]
                })
                .sum();
            assert_eq!(dual_charge, 0, "shape {extents:?}, site {site}");
        }
        assert_closed_with_zero_cut_flux(&tangent.ideal_rate_numerators, extents);
        assert_closed_with_zero_cut_flux(&tangent.resistive_rate_numerators, extents);
        assert_work_identities(tangent.work);
    }
}

#[test]
fn harmonic_flux_and_constant_velocity_have_zero_rates_despite_nonzero_guide() {
    let shape = Shape::new([2, 3, 2], 12).unwrap();
    let velocity = [[1, 3, 5]; 12];
    // A_i times the constant physical field [1, 2, 3].
    let flux = [[15, 20, 18]; 12];
    let pressure = std::array::from_fn::<_, 12, _>(|site| sample(site, 3));
    let tangent = evaluate(shape, [2, 3, 5], &velocity, &flux, &pressure, [5, -3, 2]).unwrap();
    for field in [
        tangent.current_numerators,
        tangent.ideal_rate_numerators,
        tangent.resistive_rate_numerators,
        tangent.lorentz_numerators,
    ] {
        assert_eq!(field, [[0; 3]; 12]);
    }
    assert_work_identities(tangent.work);
    assert_eq!(tangent.work.pressure_divergence_work_numerator, 0);
    assert_eq!(tangent.work.viscous_loss_numerator, 0);
}

#[test]
fn pressure_gauge_shift_preserves_both_work_pairings() {
    let shape = Shape::new([2, 3, 1], 6).unwrap();
    let velocity =
        std::array::from_fn::<_, 6, _>(|site| std::array::from_fn(|axis| sample(site, axis + 9)));
    let flux = [[0; 3]; 6];
    let pressure = [0, 1, -1, 5, -7, 3];
    let base = evaluate(shape, [1, 2, 3], &velocity, &flux, &pressure, [0; 3]).unwrap();
    let shifted = evaluate(
        shape,
        [1, 2, 3],
        &velocity,
        &flux,
        &pressure.map(|p| p + 3000),
        [0; 3],
    )
    .unwrap();
    assert_ne!(base.work.pressure_divergence_work_numerator, 0);
    assert_eq!(base.work, shifted.work);
    assert_work_identities(base.work);
}

#[test]
fn two_site_axis_retains_resistive_and_viscous_loss() {
    let shape = Shape::new([2, 1, 1], 2).unwrap();
    let tangent = evaluate(
        shape,
        [2, 3, 5],
        &[[0, 1, 0], [0, -1, 0]],
        &[[0, 3, 0], [0, -3, 0]],
        &[5, -5],
        [1, 0, 0],
    )
    .unwrap();
    assert_eq!(tangent.current_numerators, [[0, 0, 54], [0, 0, -54]]);
    assert_eq!(
        tangent.resistive_rate_numerators,
        [[0, -2700, 0], [0, 2700, 0]]
    );
    assert_eq!(tangent.ideal_rate_numerators, [[0; 3]; 2]);
    assert_eq!(tangent.lorentz_numerators, [[0; 3]; 2]);
    assert_eq!(tangent.work.joule_loss_numerator, 2 * 54 * 1350);
    assert_eq!(tangent.work.viscous_loss_numerator, 1800);
    assert_work_identities(tangent.work);
}

#[test]
fn full_width_signed_data_and_axis_lengths_keep_wide_work_exact() {
    let shape = Shape::new([3, 4, 5], 60).unwrap();
    let extreme = |index: usize, seed: usize| {
        if sample(index, seed) < 0 {
            i16::MIN
        } else {
            i16::MAX
        }
    };
    let velocity =
        std::array::from_fn::<_, 60, _>(|site| std::array::from_fn(|axis| extreme(site, axis + 1)));
    let flux = std::array::from_fn::<_, 60, _>(|site| {
        std::array::from_fn(|axis| extreme(site, axis + 10))
    });
    let pressure = std::array::from_fn::<_, 60, _>(|site| extreme(site, 6));
    let tangent = evaluate(
        shape,
        [255, 254, 253],
        &velocity,
        &flux,
        &pressure,
        [i16::MIN, i16::MAX, i16::MIN],
    )
    .unwrap();
    assert!(tangent.work.joule_loss_numerator > i128::from(i64::MAX));
    assert!(tangent.work.viscous_loss_numerator > i128::from(i64::MAX));
    assert_work_identities(tangent.work);
}

#[test]
fn rejects_empty_overflow_and_over_cap_shapes_before_field_allocation() {
    for axis in 0..3 {
        let mut extents = [1; 3];
        extents[axis] = 0;
        assert_eq!(
            Shape::new(extents, u32::MAX),
            Err(NativeCtError::EmptyAxis { axis })
        );
    }
    for extents in [[usize::MAX, 2, 1], [1, usize::MAX, 2]] {
        assert_eq!(
            Shape::new(extents, u32::MAX),
            Err(NativeCtError::SiteCountOverflow)
        );
    }
    assert_eq!(
        Shape::new([2, 3, 2], 11),
        Err(NativeCtError::SiteLimit {
            count: 12,
            limit: 11
        })
    );
    assert_eq!(
        Shape::new([1; 3], 0),
        Err(NativeCtError::SiteLimit { count: 1, limit: 0 })
    );
    let max_sites = u32::MAX as usize;
    assert_eq!(
        Shape::new([max_sites, 1, 1], u32::MAX)
            .unwrap()
            .site_count(),
        max_sites
    );
    if let Some(count) = max_sites.checked_add(1) {
        assert_eq!(
            Shape::new([count, 1, 1], u32::MAX),
            Err(NativeCtError::SiteLimit {
                count,
                limit: u32::MAX
            })
        );
    }
}

#[test]
fn rejects_zero_axis_lengths_and_exact_field_length_mismatches() {
    let shape = Shape::new([2, 1, 1], 2).unwrap();
    let rows = [[0; 3]; 2];
    let pressure = [0; 2];
    for axis in 0..3 {
        let mut lengths = [1; 3];
        lengths[axis] = 0;
        assert_eq!(
            evaluate(shape, lengths, &rows, &rows, &pressure, [0; 3]).unwrap_err(),
            NativeCtError::ZeroAxisLength { axis }
        );
    }
    let too_many = [[0; 3]; 3];
    for (u, b, p, field, actual) in [
        (
            &rows[..1],
            &rows[..],
            &pressure[..],
            InputField::Velocity,
            1,
        ),
        (
            &rows[..],
            &too_many[..],
            &pressure[..],
            InputField::MagneticFlux,
            3,
        ),
        (
            &rows[..],
            &rows[..],
            &pressure[..0],
            InputField::Pressure,
            0,
        ),
    ] {
        assert_eq!(
            evaluate(shape, [1; 3], u, b, p, [0; 3]).unwrap_err(),
            NativeCtError::CountMismatch {
                field,
                expected: 2,
                actual,
            }
        );
    }
}
