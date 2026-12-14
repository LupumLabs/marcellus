//! Strict separation of the closed trace cylinder.

/// Affine supply in the four entries of WQ, in one common positive unit.
///
/// For exact tag coefficients include the factor four from symmetric pairing
/// in WQ coordinates. A rational direction may also bound the dual norm.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Supply {
    /// Constant term.
    pub constant: i32,
    /// Coefficient of the unconstrained entry X.
    pub x: i32,
    /// Coefficient of Z.
    pub z: i32,
    /// Coefficient of V.
    pub v: i32,
    /// Coefficient of T.
    pub t: i32,
}

/// Squared radius of the closed cylinder in WQ coordinates.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RadiusSquared {
    /// Nonnegative numerator.
    pub numerator: u32,
    /// Positive denominator, checked at replay.
    pub denominator: u32,
}

/// Why the supplied affine form failed to separate the cylinder.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SupportError {
    /// The squared radius is undefined.
    ZeroDenominator,
    /// A nonzero X coefficient gives unbounded support.
    Unbounded,
    /// The maximum is nonnegative, including tangency.
    Inconclusive,
}

fn square(value: i32) -> i128 {
    let wide = value as i128;
    wide * wide
}

/// Check strict negativity everywhere on `Z² + V² + 2T² ≤ radius`, with X free.
///
/// Exclusion also needs PSD tags with zero summed X coefficient. In the same
/// units this form must bound their intercept and dual norm from above.
pub fn verify_support(form: Supply, radius: RadiusSquared) -> Result<(), SupportError> {
    if radius.denominator == 0 {
        return Err(SupportError::ZeroDenominator);
    }
    if form.x != 0 {
        return Err(SupportError::Unbounded);
    }
    if form.constant >= 0 {
        return Err(SupportError::Inconclusive);
    }

    // Twice the squared dual norm. Clearing the radius costs at most 97 bits.
    let dual = 2 * (square(form.z) + square(form.v)) + square(form.t);
    let margin = 2 * square(form.constant) * radius.denominator as i128;
    if dual * (radius.numerator as i128) < margin {
        Ok(())
    } else {
        Err(SupportError::Inconclusive)
    }
}
