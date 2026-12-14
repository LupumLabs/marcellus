//! Exact coalescing owner classification on the signed 1/256 grid.

#![forbid(unsafe_code)]

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ShearProfile {
    /// The gap is x².
    Touch,
    /// The gap is x² - 1/4.
    Split,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ShearStratum {
    Outside,
    Positive,
    Negative,
    LeftCrossing,
    RightCrossing,
    DoubleTouch,
}

/// Classify the shear base. Both x endpoints are included and 0 < y <= 1.
// Primitive comparisons keep the extraction self-contained.
#[allow(clippy::manual_range_contains)]
pub fn classify_shear(profile: ShearProfile, x: i16) -> ShearStratum {
    if x < -256 || x > 256 {
        return ShearStratum::Outside;
    }
    match profile {
        ShearProfile::Touch => {
            if x == 0 {
                ShearStratum::DoubleTouch
            } else {
                ShearStratum::Positive
            }
        }
        ShearProfile::Split => {
            if x < -128 || x > 128 {
                ShearStratum::Positive
            } else if x == -128 {
                ShearStratum::LeftCrossing
            } else if x == 128 {
                ShearStratum::RightCrossing
            } else {
                ShearStratum::Negative
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FoldOwner {
    Outside,
    Connected,
    Lower,
    Upper,
}

/// Classify the fold at λ = 3/4, with the common face convention 0 < y <= 1.
pub fn classify_fold(x: i16, z: i16) -> FoldOwner {
    if x <= 0 || x > 256 {
        return FoldOwner::Outside;
    }
    let x = (x as i32) * 256;
    let z = z as i32;
    // Squaring every i16 in i32 is safe, including -32768.
    let z_squared = z * z;
    let fold = 49_152; // (3/4) times the square of the grid denominator.
    if z_squared < x - fold || z_squared >= x {
        return FoldOwner::Outside;
    }
    if x <= fold {
        FoldOwner::Connected
    } else if z < 0 {
        FoldOwner::Lower
    } else {
        FoldOwner::Upper
    }
}
