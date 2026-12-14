//! Temporal moment of two-stage Radau work minus the affine chart integral.

/// Squared velocity has degree at most ten on the admitted depth spaces.
pub(crate) fn radau_excess(degree: u32) -> Option<(u32, u32)> {
    if degree > 10 {
        return None;
    }
    if degree <= 2 {
        return Some((0, 1));
    }
    let mut power = 1;
    let mut exponent = 0;
    while exponent < degree {
        power *= 3;
        exponent += 1;
    }
    // 3/(4·3^k) + 1/4 − 1/(k+1), over a common positive denominator.
    let divisor = degree + 1;
    Some((3 * divisor + (degree - 3) * power, 4 * divisor * power))
}
