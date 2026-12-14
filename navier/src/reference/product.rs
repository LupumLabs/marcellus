//! Exact finite binary64 magnitude products in units of 2^-2148.

use super::Register;
use crate::binary64::Nonnegative;

pub(super) fn product(left: Nonnegative, right: Nonnegative) -> Register<66> {
    let (left, left_shift) = left.parts();
    let (right, right_shift) = right.parts();
    let (low, high) = Register::from_limbs([left]).mul_word(right);
    let full = Register::from_limbs([low.limbs[0], high]);
    let mut result = Register { limbs: [0; 66] };
    let mut index = 0;
    while index < 66 {
        result.limbs[index] = full.shifted_limb(left_shift + right_shift, index);
        index += 1;
    }
    result
}
