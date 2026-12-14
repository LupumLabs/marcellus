//! Concrete widened square for a quartic row numerator.

use super::Register;

/// Returns the exact square of any 132-limb unsigned integer.
///
/// The borrowed input is unchanged. Two fixed 132-iteration loops retain each
/// product, output digit and carry in u128, with no allocation or cancellation.
pub(crate) fn square132(input: &Register<132>) -> Register<264> {
    let mut result = [0_u64; 264];
    let mut first = 0;
    while first < 132 {
        let mut carry = 0_u128;
        let mut second = 0;
        while second < 132 {
            let wide = u128::from(input.limbs[first]) * u128::from(input.limbs[second])
                + u128::from(result[first + second])
                + carry;
            result[first + second] = wide as u64;
            carry = wide >> 64;
            second += 1;
        }
        // Earlier product rows end before this still-zero destination.
        result[first + 132] = carry as u64;
        first += 1;
    }
    Register { limbs: result }
}
