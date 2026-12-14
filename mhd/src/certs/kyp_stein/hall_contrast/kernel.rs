//! Exact storage replay for the six-layer Hall pencil.

/// Nonnegative contrast and integer rate relative to the fixed supply.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Profile {
    /// Numerator of the material contrast.
    pub contrast_num: u8,
    /// Positive denominator of the material contrast.
    pub contrast_den: u8,
    /// Common rate scale. The first candidate integer rate is three.
    pub rate: u8,
}

/// One normalized modal design.
///
/// With offsets x, y, z, w in storage positions 01, 23, 02, 13, the
/// coordinates are Ωx, Ωy, Wz, λ(z−w). Here W = 3λ/4 and Ω = √3 λ/2.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Design {
    /// Numerator of Ωx.
    pub x: i16,
    /// Numerator of Ωy.
    pub y: i16,
    /// Numerator of Wz.
    pub z: i16,
    /// Numerator of λ(z−w).
    pub difference: i16,
    /// Common positive denominator.
    pub denominator: u16,
}

/// A six-layer design symmetric on the live space.
///
/// Both modes use the slow design's z, difference and denominator.
/// Only the two mixed coordinates may vary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SplitDesign {
    /// Slow mode and shared coordinates.
    pub slow: Design,
    /// Fast numerator of Ωx.
    pub fast_x: i16,
    /// Fast numerator of Ωy.
    pub fast_y: i16,
}

/// A failed witness check gives no exclusion certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rejection {
    /// A denominator is zero.
    ZeroDenominator,
    /// The requested integer rate is below three.
    RateBelowThree,
    /// At least one slow block lacks strict positivity.
    SlowMode,
    /// At least one fast block lacks strict positivity.
    FastMode,
}

struct Block {
    a: i128,
    b: i128,
    d: i128,
}

// Test H B - P vvᵀ. Cancel the quadratic term in P before multiplying.
// For the field widths above, |a,b,d| < 2^33, |x,y| < 2^18,
// H < 2^36 and P < 2^16. All products and sums fit signed i128.
fn positive(block: Block, h: i128, p: i128, x: i128, y: i128) -> bool {
    let det = block.a * block.b - block.d * block.d;
    let correction = block.a * y * y + block.b * x * x - 2 * block.d * x * y;
    (h * block.a > p * x * x) & (h * det > p * correction)
}

// r = num / den. The affine blocks are scaled by 15 den q after
// dividing their second row and column by √3. q is the design denominator.
fn endpoint(w: Design, rate: u8, num: i128, den: i128) -> bool {
    let x = w.x as i128;
    let y = w.y as i128;
    let z = w.z as i128;
    let l = w.difference as i128;
    let q = w.denominator as i128;
    let scale = rate as i128;
    let h = 12 * q * scale * scale;
    let p = 75 * den;
    let left = Block {
        a: 15 * (4 * (num * z - den * x) - den * q),
        b: den * (7 * q + 20 * y),
        d: 15 * (den * l + num * y),
    };
    let right = Block {
        a: 15 * den * (4 * x - q),
        b: 7 * den * q - 20 * (num * z + den * y),
        d: 15 * (den * l - num * x),
    };
    positive(left, h, p, 4 * z, 2 * y) & positive(right, h, p, 4 * z - 3 * l, 2 * y)
}

/// Verify strict common modal storage on the live six-layer space.
///
/// The internal rotation stays fixed across endpoints. Acceptance concerns
/// the prescribed supply and permits first differences in physical space.
pub fn verify(profile: Profile, design: Design) -> Result<(), Rejection> {
    verify_split(
        profile,
        SplitDesign {
            slow: design,
            fast_x: design.x,
            fast_y: design.y,
        },
    )
}

/// Verify strict nearest-neighbor storage symmetric on live six-layer inputs.
///
/// The extension need not be symmetric on the full space. Use [`verify`]
/// for a common design. Rejection concerns only the supplied witness.
pub fn verify_split(profile: Profile, design: SplitDesign) -> Result<(), Rejection> {
    if profile.contrast_den == 0 || design.slow.denominator == 0 {
        return Err(Rejection::ZeroDenominator);
    }
    if profile.rate < 3 {
        return Err(Rejection::RateBelowThree);
    }
    if !endpoint(design.slow, profile.rate, 1, 1) {
        return Err(Rejection::SlowMode);
    }
    let den = 3 * profile.contrast_den as i128;
    let num = den + 2 * profile.contrast_num as i128;
    let fast = Design {
        x: design.fast_x,
        y: design.fast_y,
        ..design.slow
    };
    if !endpoint(fast, profile.rate, num, den) {
        return Err(Rejection::FastMode);
    }
    Ok(())
}
