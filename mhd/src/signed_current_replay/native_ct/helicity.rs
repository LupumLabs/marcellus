//! Exact guide-flux helicity receipts on a rectangular periodic grid.
//!
//! Fluxes and potentials are signed face and edge integrals at the lower
//! vertex in x-fastest order. Cell lengths and cochain units are normalized.
//! Each endpoint supplies a primitive of its fluctuation. A verified curl plus
//! the constant guide gives zero divergence and the guide's flux on every cut.
//! The caller supplies the fixed physical context and binds the receipt to
//! the step or event it represents, including the origin of the history.

use std::{
    fmt,
    num::{NonZeroU8, NonZeroU16},
};

use crate::cert::common::PeriodicGrid;

use super::{
    NativeCtError, Shape,
    kernel::{curl as curl_row, site_neighbors},
};

/// Anchored continuation certificates for implicit Hall midpoint branches.
pub mod branch;
mod ledger;
mod midpoint;
/// Discrete-to-continuous Hall ODE helicity-exchange bridge and spectral tail tiers.
pub mod ode_bridge;
mod remap;
/// Signed native helicity comparison over a common physical time window.
pub mod terminal;

#[cfg(test)]
mod remap_tests;

pub use midpoint::{MidpointLedger, MidpointReceipt, verify_midpoint};
pub use remap::{RemapLedger, RemapReceipt, verify_remap};

/// Maximum number of sites on either grid of an exact receipt.
pub const MAX_SITES: u32 = 4096;

/// A bounded periodic grid with positive integer cell lengths.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Grid {
    shape: Shape,
    lengths: [NonZeroU8; 3],
}

impl Grid {
    /// Check the x, y, z extents against both the caller's cap and the
    /// fixed replay cap. Lengths are in the common spatial unit.
    pub fn new(
        extents: [usize; 3],
        axis_lengths: [NonZeroU8; 3],
        site_limit: u32,
    ) -> Result<Self, Error> {
        let shape = Shape::new(extents, site_limit.min(MAX_SITES)).map_err(Error::Grid)?;
        Ok(Self {
            shape,
            lengths: axis_lengths,
        })
    }

    /// Convert to the shared Tier-1 [`PeriodicGrid`].
    pub const fn as_periodic_grid(self) -> PeriodicGrid {
        PeriodicGrid::from_parts(self.shape.as_periodic_shape(), self.lengths)
    }

    /// Number of dense rows in each field.
    pub const fn site_count(self) -> usize {
        self.shape.site_count()
    }

    /// Site extents in x, y, z order.
    pub const fn extents(self) -> [usize; 3] {
        self.shape.as_periodic_shape().extents()
    }

    /// Cell lengths in x, y, z order.
    pub fn axis_lengths(self) -> [u8; 3] {
        self.lengths.map(NonZeroU8::get)
    }

    /// Denominator of the stored integrated midpoint EMF numerators.
    /// For cell volume `V`, this is `2048 V³`.
    pub fn emf_denominator(self) -> i128 {
        let [x, y, z] = self.axis_lengths().map(i128::from);
        2048 * (x * y * z).pow(3)
    }

    fn neighbors(self, site: usize) -> ([usize; 3], [usize; 3]) {
        site_neighbors(&self.shape.layout, site)
    }

    fn coordinates(self, site: usize) -> [usize; 3] {
        self.shape
            .as_periodic_shape()
            .coordinates(site)
            .expect("site index is checked by grid site count")
    }

    fn index(self, coords: [usize; 3]) -> usize {
        self.shape
            .as_periodic_shape()
            .checked_index(coords)
            .expect("grid coordinates are checked against extents")
    }
}

impl From<Grid> for PeriodicGrid {
    fn from(grid: Grid) -> Self {
        grid.as_periodic_grid()
    }
}

/// An exact positive step length in the normalized time unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Duration {
    numerator: NonZeroU16,
    denominator: NonZeroU16,
}

impl Duration {
    /// Use the supplied positive ratio exactly.
    pub const fn new(numerator: NonZeroU16, denominator: NonZeroU16) -> Self {
        Self {
            numerator,
            denominator,
        }
    }

    /// Numerator of the exact time interval.
    pub const fn numerator(self) -> u16 {
        self.numerator.get()
    }

    /// Denominator of the exact time interval.
    pub const fn denominator(self) -> u16 {
        self.denominator.get()
    }
}

/// Signed history `s` in sixteenths of the normalized helicity unit.
///
/// The anchored readout is `H_b + 2s`. This encoding gives both terms
/// the same eighth units across grids and time steps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuideHistory(i128);

impl GuideHistory {
    /// Interpret the signed history numerator in sixteenths.
    pub const fn from_sixteenths(numerator: i128) -> Self {
        Self(numerator)
    }

    /// Return the signed history numerator.
    pub const fn sixteenths(self) -> i128 {
        self.0
    }
}

/// Evidence for one endpoint on its declared grid and fixed guide.
#[derive(Clone, Copy, Debug)]
pub struct Checkpoint<'a> {
    /// Oriented total magnetic flux, including the guide.
    pub flux: &'a [[i16; 3]],
    /// Periodic edge primitive of the fluctuation.
    pub potential: &'a [[i16; 3]],
    /// Guide history at the endpoint.
    pub history: GuideHistory,
}

/// Exact fluctuation and cut measurements of a native endpoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FluctuationLedger {
    /// Raw fluctuation-helicity numerator in eighths of the squared cochain
    /// word unit. Terminal receipts decode it with [`terminal::Query::helicity_denominator`].
    pub helicity_eighths: i128,
    /// Signed flux mantissas through the three positively oriented coordinate cuts.
    pub periods: [i64; 3],
}

/// Exact measurements of an endpoint with guide history.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EndpointLedger {
    /// Fluctuation helicity in eighths.
    pub helicity_eighths: i128,
    /// Fluctuation helicity plus twice the guide history, in eighths.
    pub anchored_eighths: i128,
    /// Flux through the three positively oriented coordinate cuts.
    pub periods: [i64; 3],
}

/// Endpoint of a step or an instantaneous regrid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Endpoint {
    /// Starting or fine-grid state.
    Before,
    /// Ending or coarse-grid state.
    After,
}

/// Dense table whose row count is checked against the grid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    /// Magnetic face flux at an endpoint.
    Flux(Endpoint),
    /// Edge primitive at an endpoint.
    Potential(Endpoint),
    /// Authoritative Hall coefficient sampled at the cell centers.
    Coefficient,
    /// Stored integrated midpoint electric field.
    Emf,
}

/// Why the exact receipt could not be admitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A grid failed shape admission.
    Grid(NativeCtError),
    /// A dense input has the wrong number of rows.
    CountMismatch {
        /// Input table.
        input: Input,
        /// Grid size.
        expected: usize,
        /// Number of supplied rows.
        actual: usize,
    },
    /// The primitive and constant guide do not reconstruct the endpoint.
    InvalidPrimitive {
        /// Endpoint with the invalid witness.
        endpoint: Endpoint,
        /// First failing site.
        site: usize,
    },
    /// The stored EMF differs from the declared Hall assembly.
    EmfMismatch {
        /// First failing site.
        site: usize,
    },
    /// The stored EMF does not give the declared flux update.
    FaradayMismatch {
        /// First failing site.
        site: usize,
    },
    /// The endpoint increment disagrees with the signed guide contraction.
    GuideExchangeMismatch,
    /// The history differs from the required step update or remap carry.
    HistoryMismatch,
    /// The grids are not aligned integer subdivisions of the same box.
    RemapGridMismatch {
        /// First incompatible axis.
        axis: usize,
    },
    /// An oriented sum of fine faces disagrees with the coarse receipt.
    RemapFluxMismatch {
        /// First failing coarse site.
        site: usize,
    },
    /// Restricting the fine primitive and then curling fails the coarse check.
    RemapCurlMismatch {
        /// First failing coarse site.
        site: usize,
    },
    /// A required exact operation exceeded the supported word range.
    ArithmeticLimit,
    /// A bounded dense work buffer could not be reserved.
    Allocation {
        /// Number of requested site rows.
        sites: usize,
    },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Grid(error) => error.fmt(f),
            Self::CountMismatch {
                input,
                expected,
                actual,
            } => write!(f, "{input:?} has {actual} rows, expected {expected}"),
            Self::InvalidPrimitive { endpoint, site } => {
                write!(
                    f,
                    "{endpoint:?} primitive and guide disagree with flux at site {site}"
                )
            }
            Self::EmfMismatch { site } => write!(f, "midpoint EMF mismatch at site {site}"),
            Self::FaradayMismatch { site } => write!(f, "Faraday mismatch at site {site}"),
            Self::GuideExchangeMismatch => f.write_str("signed guide exchange mismatch"),
            Self::HistoryMismatch => f.write_str("guide history mismatch"),
            Self::RemapGridMismatch { axis } => write!(f, "unaligned remap grid on axis {axis}"),
            Self::RemapFluxMismatch { site } => {
                write!(f, "restricted flux mismatch at coarse site {site}")
            }
            Self::RemapCurlMismatch { site } => {
                write!(f, "restricted curl mismatch at coarse site {site}")
            }
            Self::ArithmeticLimit => f.write_str("helicity receipt arithmetic limit exceeded"),
            Self::Allocation { sites } => write!(f, "could not reserve {sites} Hall work rows"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Grid(error) => Some(error),
            _ => None,
        }
    }
}

impl From<ledger::Failure> for Error {
    fn from(error: ledger::Failure) -> Self {
        match error {
            ledger::Failure::Arithmetic => Self::ArithmeticLimit,
            ledger::Failure::Exchange => Self::GuideExchangeMismatch,
            ledger::Failure::History => Self::HistoryMismatch,
        }
    }
}

fn require_rows(input: Input, expected: usize, actual: usize) -> Result<(), Error> {
    if actual == expected {
        Ok(())
    } else {
        Err(Error::CountMismatch {
            input,
            expected,
            actual,
        })
    }
}

fn verify_checkpoint(
    grid: Grid,
    guide: [i64; 3],
    checkpoint: Checkpoint<'_>,
    endpoint: Endpoint,
) -> Result<EndpointLedger, Error> {
    let readout = verify_fluctuation(grid, guide, checkpoint.flux, checkpoint.potential, endpoint)?;
    let anchored_eighths =
        ledger::anchored(readout.helicity_eighths, checkpoint.history.sixteenths())
            .ok_or(Error::ArithmeticLimit)?;
    Ok(EndpointLedger {
        helicity_eighths: readout.helicity_eighths,
        anchored_eighths,
        periods: readout.periods,
    })
}

fn verify_fluctuation(
    grid: Grid,
    guide: [i64; 3],
    b: &[[i16; 3]],
    a: &[[i16; 3]],
    endpoint: Endpoint,
) -> Result<FluctuationLedger, Error> {
    let sites = grid.site_count();
    require_rows(Input::Flux(endpoint), sites, b.len())?;
    require_rows(Input::Potential(endpoint), sites, a.len())?;
    let mut helicity_eighths = 0_i128;
    for site in 0..sites {
        let (_, plus) = grid.neighbors(site);
        let [x, y, z] = plus.map(|next| a[next].map(i64::from));
        let curl = curl_row(a[site].map(i64::from), x, y, z);
        for i in 0..3 {
            if !ledger::exact_flux_component(b[site][i], curl[i], guide[i]) {
                return Err(Error::InvalidPrimitive { endpoint, site });
            }

            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let (_, next) = grid.neighbors(plus[j]);
            let corners = [site, plus[j], plus[k], next[k]];
            let edges = corners.into_iter().map(|p| i64::from(a[p][i])).sum();
            let faces = i64::from(b[site][i]) + i64::from(b[plus[i]][i]) - 2 * guide[i];
            // V/(edge length · face area) = 1. The 4×2 averages supply the divisor.
            // Guide components are i16 words times at most MAX_SITES children.
            helicity_eighths += ledger::wedge_term(edges, faces);
        }
    }
    let extents = grid.extents();
    let periods = std::array::from_fn(|axis| guide[axis] * (sites / extents[axis]) as i64);
    Ok(FluctuationLedger {
        helicity_eighths,
        periods,
    })
}
