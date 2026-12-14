//! Bounded scalar arithmetic for the signed transport receipt.

pub(super) fn difference(positive: i16, negative: i16) -> i32 {
    positive as i32 - negative as i32
}

pub(super) fn squared_flux(flux: i32) -> u64 {
    let flux = flux as i64;
    (flux * flux) as u64
}
