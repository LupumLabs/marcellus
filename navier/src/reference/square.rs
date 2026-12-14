//! Concrete widened squares for exact residual numerators.

use super::Register;

/// Returns the exact square of any 99-limb unsigned integer.
///
/// The input remains borrowed. Two fixed 99-iteration loops use one output
/// register, with no allocation or cancellation point. Every intermediate
/// fits u128, and the full result fits 198 limbs.
pub fn square99(input: &Register<99>) -> Register<198> {
    let mut result = [0_u64; 198];
    let mut first = 0;
    while first < 99 {
        let mut carry = 0_u128;
        let mut second = 0;
        while second < 99 {
            // A maximal limb product, output limb and carry total 2^128 - 1.
            let wide = u128::from(input.limbs[first]) * u128::from(input.limbs[second])
                + u128::from(result[first + second])
                + carry;
            result[first + second] = wide as u64;
            carry = wide >> 64;
            second += 1;
        }
        // Earlier rows end before this limb; the destination is still zero.
        result[first + 99] = carry as u64;
        first += 1;
    }
    Register { limbs: result }
}
