//! Exact electron-pressure battery receipts on the native periodic grid.
//!
//! Each node supplies the normalized thermodynamic coordinates `x = n^(2/3)`
//! and `s = p/n^(5/3)`. Each coordinate uses its own common unit across the
//! grid. The edge EMF integrates `(5/2) s dx + x ds` along the straight
//! segment in `(x, s)`, with elementary charge absorbed into the units.
//! The source is the positively oriented native curl of this edge field.

use std::{error::Error, fmt, num::NonZeroU16};

use super::{
    Shape,
    kernel::{curl, site_neighbors},
};

mod kernel;

#[cfg(test)]
mod tests;

/// Maximum number of sites admitted by battery replay.
pub const MAX_SITES: u32 = 4096;

/// Authoritative positive coordinates of one manufactured thermodynamic state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThermodynamicState {
    /// Mantissa of `n^(2/3)` in the common `x` unit.
    pub x: NonZeroU16,
    /// Mantissa of `p/n^(5/3)` in the common entropy unit.
    pub entropy: NonZeroU16,
}

/// Complete edge and face rows in x-fastest site order.
///
/// Each row gives components in x, y, z order at the native lower vertex.
/// Each numerator counts quarters of the product of the two coordinate units.
#[derive(Clone, Copy, Debug)]
pub struct BatteryReceipt<'a> {
    /// EMF along the three positively oriented edges at each site.
    pub edge_quarters: &'a [[i64; 3]],
    /// Curl through the three positively oriented faces at each site.
    pub curl_quarters: &'a [[i64; 3]],
}

/// Dense input table whose row count is checked against the grid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputField {
    /// Nodal thermodynamic coordinates.
    State,
    /// Edge EMF numerators.
    Edge,
    /// Face source numerators.
    Curl,
}

impl fmt::Display for InputField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::State => "thermodynamic state",
            Self::Edge => "edge EMF",
            Self::Curl => "curl",
        })
    }
}

/// Why a battery receipt or subdivision could not be admitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BatteryError {
    /// The grid exceeds the fixed replay cap.
    SiteLimit {
        /// Product of the extents.
        count: usize,
        /// Maximum admitted site count.
        limit: u32,
    },
    /// A dense input must supply one row per site.
    CountMismatch {
        /// Table whose row count differs from the shape.
        field: InputField,
        /// Number of rows in the checked shape.
        expected: usize,
        /// Number of supplied rows.
        actual: usize,
    },
    /// An edge EMF row differs from the thermodynamic model.
    EdgeMismatch {
        /// First failing site in x-fastest order.
        site: usize,
        /// Modeled row in quarters.
        expected: [i64; 3],
        /// Supplied row in quarters.
        actual: [i64; 3],
    },
    /// A face source row differs from the native curl of the verified edges.
    CurlMismatch {
        /// First failing site in x-fastest order.
        site: usize,
        /// Modeled row in quarters.
        expected: [i64; 3],
        /// Supplied row in quarters.
        actual: [i64; 3],
    },
    /// The intermediate state lies outside the closed segment between endpoints.
    InvalidSubdivision,
}

impl fmt::Display for BatteryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::SiteLimit { count, limit } => {
                write!(f, "{count} battery sites exceed the limit of {limit}")
            }
            Self::CountMismatch {
                field,
                expected,
                actual,
            } => write!(f, "expected {expected} battery {field} rows, got {actual}"),
            Self::EdgeMismatch {
                site,
                expected,
                actual,
            } => write!(
                f,
                "expected battery edge EMF {expected:?} at site {site}, got {actual:?}"
            ),
            Self::CurlMismatch {
                site,
                expected,
                actual,
            } => write!(
                f,
                "expected battery curl {expected:?} at site {site}, got {actual:?}"
            ),
            Self::InvalidSubdivision => {
                f.write_str("battery subdivision state is outside the straight segment")
            }
        }
    }
}

impl Error for BatteryError {}

/// Verify the complete signed edge field and its native curl.
///
/// The thermodynamic states are in the shape's x-fastest site order.
/// Replay checks the entire edge table against those states before using any
/// supplied EMF in a curl stencil. Work is linear in the admitted site count
/// and uses constant scratch space with no allocation.
pub fn verify(
    shape: Shape,
    states: &[ThermodynamicState],
    receipt: BatteryReceipt<'_>,
) -> Result<(), BatteryError> {
    let count = shape.site_count();
    if count > MAX_SITES as usize {
        return Err(BatteryError::SiteLimit {
            count,
            limit: MAX_SITES,
        });
    }
    let BatteryReceipt {
        edge_quarters,
        curl_quarters,
    } = receipt;
    for (field, actual) in [
        (InputField::State, states.len()),
        (InputField::Edge, edge_quarters.len()),
        (InputField::Curl, curl_quarters.len()),
    ] {
        if actual != count {
            return Err(BatteryError::CountMismatch {
                field,
                expected: count,
                actual,
            });
        }
    }

    for (site, &actual) in edge_quarters.iter().enumerate() {
        let (_, plus) = site_neighbors(&shape.layout, site);
        let from = states[site];
        let expected = plus.map(|neighbor| {
            let to = states[neighbor];
            kernel::edge_quarters(
                from.x.get(),
                from.entropy.get(),
                to.x.get(),
                to.entropy.get(),
            )
        });
        if actual != expected {
            return Err(BatteryError::EdgeMismatch {
                site,
                expected,
                actual,
            });
        }
    }

    // Each checked edge has magnitude below 7 * 2^33 from the u16 bounds.
    // Each curl component combines four such edges and fits in i64.
    for (site, &actual) in curl_quarters.iter().enumerate() {
        let (_, [x, y, z]) = site_neighbors(&shape.layout, site);
        let expected = curl(
            edge_quarters[site],
            edge_quarters[x],
            edge_quarters[y],
            edge_quarters[z],
        );
        if actual != expected {
            return Err(BatteryError::CurlMismatch {
                site,
                expected,
                actual,
            });
        }
    }
    Ok(())
}

/// Verify a straight subdivision between two thermodynamic states.
///
/// An admitted intermediate state lies on the closed segment, so the two
/// directed edge integrals add to the original integral. Endpoint splits
/// and constant paths are valid.
pub fn verify_subdivision(
    from: ThermodynamicState,
    through: ThermodynamicState,
    to: ThermodynamicState,
) -> Result<(), BatteryError> {
    if kernel::on_segment(
        from.x.get(),
        from.entropy.get(),
        through.x.get(),
        through.entropy.get(),
        to.x.get(),
        to.entropy.get(),
    ) {
        Ok(())
    } else {
        Err(BatteryError::InvalidSubdivision)
    }
}
