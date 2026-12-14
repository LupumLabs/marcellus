use super::LocalVelocityTrace;
use crate::{Grid, LOCAL_VELOCITY_SCALE};

pub(super) fn same_point(
    coarse_grid: Grid,
    coarse: LocalVelocityTrace,
    fine_grid: Grid,
    fine: LocalVelocityTrace,
) -> bool {
    let scale = i128::from(LOCAL_VELOCITY_SCALE);
    for axis in 0..3 {
        let coarse_offset = grid_offset(coarse, axis);
        let fine_offset = grid_offset(fine, axis);
        let coarse_origin = coarse_grid.origin_m()[axis];
        let fine_origin = fine_grid.origin_m()[axis];
        let coarse_size = coarse_grid.cell_size_m();
        let fine_size = fine_grid.cell_size_m();
        let matches = if coarse_origin == fine_origin && coarse_size == fine_size {
            coarse_offset == fine_offset
        } else {
            dyadic_sum_is_zero([
                binary64_term(coarse_origin, scale),
                binary64_term(coarse_size, coarse_offset),
                binary64_term(fine_origin, -scale),
                binary64_term(fine_size, -fine_offset),
            ])
        };
        if !matches {
            return false;
        }
    }
    true
}

fn grid_offset(trace: LocalVelocityTrace, axis: usize) -> i128 {
    trace.cell[axis] as i128 * i128::from(LOCAL_VELOCITY_SCALE) + i128::from(trace.fractions[axis])
}

fn dyadic_sum_is_zero(mut terms: [(i32, i128); 4]) -> bool {
    terms.sort_unstable_by_key(|&(power, _)| power);
    let mut power = terms[0].0;
    let mut carry = 0_i128;
    // Admitted offsets are at most MAX_CELLS * D and binary64 significands
    // have at most 53 bits. The sum of four such products needs under 104 bits.
    for (next_power, coefficient) in terms {
        if carry != 0 {
            let shift = (next_power - power) as u32;
            // Later terms cannot cancel a bit below their least possible power.
            if shift > carry.trailing_zeros() {
                return false;
            }
            carry >>= shift;
        }
        carry += coefficient;
        power = next_power;
    }
    carry == 0
}

// Grid construction has already checked finiteness. Decode the bits rather
// than round the exact affine point through floating addition or subtraction.
fn binary64_term(value: f64, multiplier: i128) -> (i32, i128) {
    let bits = value.to_bits();
    let exponent = ((bits >> 52) & 0x7ff) as i32;
    let fraction = bits & ((1_u64 << 52) - 1);
    let (significand, power) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1 << 52), exponent - 1075)
    };
    let coefficient = i128::from(significand) * multiplier;
    (
        power,
        if bits >> 63 == 0 {
            coefficient
        } else {
            -coefficient
        },
    )
}
