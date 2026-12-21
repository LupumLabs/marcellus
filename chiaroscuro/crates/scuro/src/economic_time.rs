mod coordinate;
mod registry;
mod resolution;
mod revision;
mod stream;
mod time;

#[cfg(test)]
mod tests;

use coordinate::EconomicTimeCoordinateRef;

pub use coordinate::EconomicTimeCoordinate;
pub use registry::{EconomicTimes, InvalidEconomicTimes};
pub use resolution::{EconomicTimeResolutionError, ResolvedEconomicTime, TimedMonetaryObservation};
pub use revision::{
    EconomicTimeEvidence, EconomicTimePayload, EconomicTimeRevision, InvalidEconomicTimeEvidence,
};
pub use stream::{
    EconomicTimeAt, EconomicTimeSelection, EconomicTimeStream, InvalidEconomicTimeStream,
};
pub use time::{EconomicPeriod, EconomicTime, InvalidEconomicPeriod};
