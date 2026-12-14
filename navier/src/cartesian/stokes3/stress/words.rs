//! Original coefficient words, without an intervening floating product.

use crate::reference::triple::Term;

pub(super) fn coefficient_terms(nu: u64, inverse: u64, rate: u64) -> [Term; 2] {
    const ONE: u64 = 0x3ff0_0000_0000_0000;
    [
        Term {
            factors: [nu, inverse, inverse],
            subtract: false,
        },
        Term {
            factors: [rate, ONE, ONE],
            subtract: true,
        },
    ]
}
