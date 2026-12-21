mod application;
mod coordinate;
mod registry;
mod resolution;
mod revision;
mod stream;

#[cfg(test)]
mod tests;

use coordinate::CurrencyResolutionCoordinateRef;

pub use application::{CurrencyScaleError, ResolvedCurrency, ResolvedMonetaryAmount};
pub use coordinate::{CurrencyResolutionCoordinate, CurrencyResolutionCoordinateError};
pub use registry::{CurrencyResolutions, InvalidCurrencyResolutions};
pub use resolution::CurrencyResolutionError;
pub use revision::{
    CurrencyResolutionEvidence, CurrencyResolutionPayload, CurrencyResolutionRevision,
    InvalidCurrencyResolutionEvidence,
};
pub use stream::{
    CurrencyResolutionAt, CurrencyResolutionSelection, CurrencyResolutionStream,
    InvalidCurrencyResolutionStream,
};
