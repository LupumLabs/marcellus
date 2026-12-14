//! The six coefficients and the cut use a common arbitrary positive unit.

/// Fixed coefficients for rotations a, b and storage (X, Z, V, −Y).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RotationSlice {
    /// Scaled storage entry 13.
    pub z: i16,
    /// Scaled storage entry 24.
    pub v: i16,
    /// Product aX.
    pub p: i16,
    /// Product bY.
    pub b: i16,
    /// Cross term bZ − aV − Y.
    pub h: i16,
    /// Cross term aZ − bV − X.
    pub k: i16,
}

/// Position of a cut relative to the unique compatible Y.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Position {
    /// The cut is strictly smaller.
    Below,
    /// The cut is exactly the compatible value.
    Equal,
    /// The cut is strictly larger.
    Above,
}

/// A failed guard on the positive rotation chart.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ChartError {
    /// Z must strictly exceed |V|.
    Transverse,
    /// Both products must be positive.
    Product,
    /// Y must be nonnegative.
    Cut,
}

fn compare(left: i128, right: i128) -> Position {
    if left < right {
        Position::Below
    } else if left > right {
        Position::Above
    } else {
        Position::Equal
    }
}

// Opposite signs make −c/m positive. Evaluate the quadratic there
// after clearing m². For N = 2^15, |l| ≤ 3N² and |c| ≤ 4N³.
// The result and every intermediate fit in 29N⁷ < 2^110.
fn resultant(z: i128, l: i128, dp: i128, c: i128, m: i128) -> i128 {
    z * c * c - l * c * m - dp * m * m
}

fn position(z: i128, l: i128, dp: i128, c: i128, m: i128) -> Position {
    if m == 0 {
        compare(c, 0)
    } else if m > 0 {
        if c >= 0 {
            Position::Above
        } else {
            compare(0, resultant(z, l, dp, c, m))
        }
    } else if c <= 0 {
        Position::Below
    } else {
        compare(resultant(z, l, dp, c, m), 0)
    }
}

/// Compare a nonnegative cut to Y. All inputs have the same scale.
/// An exact hit certifies rotation compatibility alone.
pub fn locate(slice: RotationSlice, cut: i16) -> Result<Position, ChartError> {
    let z = slice.z as i128;
    let v = slice.v as i128;
    if z <= v || z + v <= 0 {
        return Err(ChartError::Transverse);
    }
    if slice.p <= 0 || slice.b <= 0 {
        return Err(ChartError::Product);
    }
    if cut < 0 {
        return Err(ChartError::Cut);
    }
    let p = slice.p as i128;
    let b = slice.b as i128;
    let h = slice.h as i128;
    let k = slice.k as i128;
    let y = cut as i128;

    // At the positive root of zX² + lX = dp, the second residual is c + mX.
    let d = z * z - v * v;
    let l = z * k + v * (y + h);
    let c = y * (z * (y + h) + v * k) - d * b;
    let m = y * v;
    Ok(position(z, l, d * p, c, m))
}
