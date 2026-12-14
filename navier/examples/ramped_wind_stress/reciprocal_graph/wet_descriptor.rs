/// The exponent and divisor of the primitive of a reference-depth monomial.
pub(crate) fn column_primitive(degree: u32) -> Option<u32> {
    degree.checked_add(1)
}

/// Weight of an upper-triangular strain component before multiplying by viscosity.
/// The diagonal component is the undoubled coordinate derivative.
pub(crate) fn strain_weight(first: u32, second: u32) -> u32 {
    if first == second { 2 } else { 1 }
}
