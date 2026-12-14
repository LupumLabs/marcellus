use navier::reference::{
    NonZeroRegister, Register,
    release::{CoordinateError, Geometry},
};
use num_bigint::BigUint;
use proptest::prelude::*;

fn register(value: &BigUint) -> Register<33> {
    let words = value.to_u64_digits();
    assert!(words.len() <= 33);
    let mut limbs = [0; 33];
    limbs[..words.len()].copy_from_slice(&words);
    Register::from_limbs(limbs)
}

fn integer(value: &Register<33>) -> BigUint {
    BigUint::from_bytes_le(
        &value
            .limbs()
            .iter()
            .flat_map(|word| word.to_le_bytes())
            .collect::<Vec<_>>(),
    )
}

fn check(cells: usize, length: &BigUint, position: &BigUint) {
    let geometry = Geometry::new(cells, NonZeroRegister::new(register(length)).unwrap()).unwrap();
    let input = register(position);
    let result = geometry.locate(&input).unwrap();
    let numerator = BigUint::from(cells) * position;
    assert_eq!(BigUint::from(result.left()), &numerator / length);
    assert_eq!(integer(result.remainder()), &numerator % length);
    assert!(result.left() < cells);
    assert_eq!(integer(&input), *position);
}

#[test]
fn centers_cover_every_six_bit_index() {
    for cells in 3..=64 {
        for cell in 0..cells {
            check(cells, &BigUint::from(cells), &BigUint::from(cell));
        }
    }
}

#[test]
fn smallest_scale_fractional_coordinates_and_periodic_seam() {
    for cells in 3..=64 {
        check(cells, &BigUint::from(1_u8), &BigUint::from(0_u8));
        check(cells, &BigUint::from(67_u8), &BigUint::from(66_u8));
        check(cells, &BigUint::from(67_u8), &BigUint::from(1_u8));
    }
    let maximum = (BigUint::from(1_u8) << 2098) - BigUint::from(1_u8);
    check(64, &maximum, &(&maximum - BigUint::from(1_u8)));
}

#[test]
fn invalid_geometry_and_outside_positions_are_refused() {
    let unit = NonZeroRegister::new(register(&BigUint::from(1_u8))).unwrap();
    for cells in [0, 1, 2, 65, usize::MAX] {
        assert_eq!(
            Geometry::new(cells, unit.clone()),
            Err(CoordinateError::Dimension { actual: cells }),
        );
    }
    let oversized = register(&(BigUint::from(1_u8) << 2098));
    assert_eq!(
        Geometry::new(3, NonZeroRegister::new(oversized.clone()).unwrap()),
        Err(CoordinateError::LengthRange),
    );
    assert_eq!(
        Geometry::new(2, NonZeroRegister::new(oversized.clone()).unwrap()),
        Err(CoordinateError::Dimension { actual: 2 }),
    );
    let geometry = Geometry::new(3, unit.clone()).unwrap();
    assert_eq!(
        geometry.locate(unit.register()),
        Err(CoordinateError::Position)
    );
    assert_eq!(geometry.locate(&oversized), Err(CoordinateError::Position));
    assert!(geometry.locate(&Register::ZERO).is_ok());
}

proptest! {
    #[test]
    fn six_round_coordinates_match_independent_integer_division(
        cells in 3_usize..=64,
        mut length in any::<[u64; 33]>(),
        position in any::<[u64; 33]>(),
    ) {
        length[32] &= (1_u64 << 50) - 1;
        if length.iter().all(|word| *word == 0) {
            length[0] = 1;
        }
        let length = integer(&Register::from_limbs(length));
        let position = integer(&Register::from_limbs(position)) % &length;
        check(cells, &length, &position);
    }
}
