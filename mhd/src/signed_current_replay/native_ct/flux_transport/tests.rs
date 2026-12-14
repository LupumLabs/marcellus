use super::super::kernel::curl;
use super::{
    Direction, FluxTransportError, InputField, MAX_LAYERS, NativeCtError, WholeCellReceipt,
    verify_whole_cell,
};

#[test]
fn three_cell_seam_transports_signed_flux_in_both_directions() {
    let before = [1, 0, 0];
    for (direction, potential, voltage, flux) in [
        (Direction::PositiveZ, [7, 8, 7], [-1, 1, 0], [-1, 1, 0]),
        (Direction::NegativeZ, [7, 7, 8], [-1, 0, 1], [0, -1, 1]),
    ] {
        let ledger = verify_whole_cell(
            direction,
            &before,
            WholeCellReceipt {
                potential: &potential,
                motional_voltage: &voltage,
                face_flux: &flux,
            },
        )
        .unwrap();
        assert_eq!(ledger.potential_range(), 1);
        assert_eq!(ledger.magnetic_energy_numerator(), 2);
    }
}

#[test]
fn five_cell_shift_preserves_range_and_face_energy() {
    let ledger = verify_whole_cell(
        Direction::PositiveZ,
        &[0, 0, 0, 0, 1],
        WholeCellReceipt {
            potential: &[1, 0, 0, 0, 0],
            motional_voltage: &[1, 0, 0, 0, -1],
            face_flux: &[1, 0, 0, 0, -1],
        },
    )
    .unwrap();
    assert_eq!(ledger.potential_range(), 1);
    assert_eq!(ledger.magnetic_energy_numerator(), 2);
}

#[test]
fn centered_midpoint_candidate_fails_the_sweep_with_equal_face_energy() {
    // The three-cell centered midpoint solution in nineteenth-of-a-label units.
    let before = [19, 0, 0];
    let centered = [15, 10, -6];
    let before_flux = [19, 0, -19];
    let centered_flux = [5, 16, -21];
    let centered_voltage = [-4, 10, -6];
    for layer in 0..3 {
        let previous = (layer + 2) % 3;
        let upper = (layer + 1) % 3;
        let center = [0, i64::from(centered_voltage[layer]), 0];
        let next = [0, i64::from(centered_voltage[upper]), 0];
        assert_eq!(
            4 * centered_voltage[layer],
            before_flux[previous]
                + before_flux[layer]
                + centered_flux[previous]
                + centered_flux[layer]
        );
        assert_eq!(
            i64::from(before_flux[layer]) + curl(center, center, center, next)[0],
            i64::from(centered_flux[layer])
        );
    }
    assert_eq!(
        centered_flux.map(|v| v * v).iter().sum::<i32>(),
        2 * 19 * 19
    );
    assert_eq!(centered[0] - centered[2], 21);
    assert_eq!(
        verify_whole_cell(
            Direction::PositiveZ,
            &before,
            WholeCellReceipt {
                potential: &centered,
                motional_voltage: &centered_voltage,
                face_flux: &centered_flux,
            }
        ),
        Err(FluxTransportError::MotionalVoltageMismatch {
            layer: 0,
            expected: -19,
            actual: -4,
        })
    );
}

#[test]
fn signed_face_flux_and_constant_gauge_are_checked_separately() {
    let receipt = WholeCellReceipt {
        potential: &[0, 1, 0],
        motional_voltage: &[-1, 1, 0],
        face_flux: &[-1, 1, 0],
    };
    assert_eq!(
        verify_whole_cell(
            Direction::PositiveZ,
            &[1, 0, 0],
            WholeCellReceipt {
                face_flux: &[1, -1, 0],
                ..receipt
            },
        ),
        Err(FluxTransportError::FaceFluxMismatch {
            layer: 0,
            expected: -1,
            actual: 1,
        })
    );
    assert_eq!(
        verify_whole_cell(
            Direction::PositiveZ,
            &[1, 0, 0],
            WholeCellReceipt {
                potential: &[0, -1, 0],
                ..receipt
            },
        ),
        Err(FluxTransportError::GaugeMismatch {
            layer: 1,
            expected: 0,
            actual: -2,
        })
    );
}

#[test]
fn wrapped_neighbors_support_one_and_two_layers() {
    let single = verify_whole_cell(
        Direction::NegativeZ,
        &[i16::MIN],
        WholeCellReceipt {
            potential: &[i16::MAX],
            motional_voltage: &[0],
            face_flux: &[0],
        },
    )
    .unwrap();
    assert_eq!(single.potential_range(), 0);
    assert_eq!(single.magnetic_energy_numerator(), 0);

    for direction in [Direction::PositiveZ, Direction::NegativeZ] {
        let pair = verify_whole_cell(
            direction,
            &[i16::MIN, i16::MAX],
            WholeCellReceipt {
                potential: &[i16::MAX, i16::MIN],
                motional_voltage: &[65_535, -65_535],
                face_flux: &[65_535, -65_535],
            },
        )
        .unwrap();
        assert_eq!(pair.potential_range(), 65_535);
        assert_eq!(pair.magnetic_energy_numerator(), 2 * 65_535_u64.pow(2));
    }
}

#[test]
fn grid_and_counts_are_admitted_before_replay() {
    let empty = WholeCellReceipt {
        potential: &[],
        motional_voltage: &[],
        face_flux: &[],
    };
    assert_eq!(
        verify_whole_cell(Direction::PositiveZ, &[], empty),
        Err(FluxTransportError::Grid(NativeCtError::EmptyAxis {
            axis: 2
        }))
    );
    assert_eq!(
        verify_whole_cell(
            Direction::PositiveZ,
            &[1, 0, 0],
            WholeCellReceipt {
                potential: &[0, 1, 0],
                motional_voltage: &[-1, 1, 0],
                face_flux: &[0; 2],
            },
        ),
        Err(FluxTransportError::CountMismatch {
            field: InputField::FaceFlux,
            expected: 3,
            actual: 2,
        })
    );
    let too_many = MAX_LAYERS as usize + 1;
    assert_eq!(
        verify_whole_cell(Direction::PositiveZ, &vec![0; too_many], empty),
        Err(FluxTransportError::Grid(NativeCtError::SiteLimit {
            count: too_many,
            limit: MAX_LAYERS,
        }))
    );
}

#[test]
fn extreme_fluxes_at_the_layer_cap_preserve_the_full_energy_sum() {
    let layers = MAX_LAYERS as usize;
    let before: Vec<i16> = (0..layers)
        .map(|i| if i % 2 == 0 { i16::MIN } else { i16::MAX })
        .collect();
    let after: Vec<i16> = (0..layers)
        .map(|i| if i % 2 == 0 { i16::MAX } else { i16::MIN })
        .collect();
    let oriented: Vec<i32> = (0..layers)
        .map(|i| if i % 2 == 0 { 65_535 } else { -65_535 })
        .collect();
    let ledger = verify_whole_cell(
        Direction::PositiveZ,
        &before,
        WholeCellReceipt {
            potential: &after,
            motional_voltage: &oriented,
            face_flux: &oriented,
        },
    )
    .unwrap();
    assert_eq!(ledger.potential_range(), 65_535);
    assert_eq!(
        ledger.magnetic_energy_numerator(),
        u64::from(MAX_LAYERS) * 65_535_u64.pow(2)
    );
}
