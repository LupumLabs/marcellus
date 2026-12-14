//! Exact heat and pressure symbols on the streamwise-independent Fourier plane.

/// The transverse block of the Leray projector is [[yy, yz], [yz, zz]] / rate.
/// A zero rate deletes the whole mode, including the streamwise component.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PlaneSymbol {
    /// Squared wave number.
    pub rate: i64,
    /// Numerator of the yy entry.
    pub yy: i64,
    /// Numerator of both off-diagonal entries.
    pub yz: i64,
    /// Numerator of the zz entry.
    pub zz: i64,
}

/// Evaluate at a signed receiving wave. The sum of squares can reach 2^31.
#[must_use]
pub fn plane_symbol(y: i16, z: i16) -> PlaneSymbol {
    let y = i64::from(y);
    let z = i64::from(z);
    let yy = z * z;
    let zz = y * y;
    PlaneSymbol {
        rate: yy + zz,
        yy,
        yz: -y * z,
        zz,
    }
}
