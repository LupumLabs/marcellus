//! Periodic reciprocal material supplied independently of the solver samples.
//!
//! For C equal phase bins, each input band encloses `scale / k` throughout
//! its bin. Encode jumps at bin boundaries, or enclose all values across a
//! jump. Point samples alone do not establish these bounds.

mod kernel;
mod refine;

#[cfg(test)]
pub(crate) use kernel::enclosure::push as push_whole;
pub(crate) use refine::refine;

pub use kernel::enclosure::{Band, Drift};
use kernel::{Segment, construction};

/// Invalid material information or grid registration.
#[derive(Debug, thiserror::Error, PartialEq, Eq)]
pub enum ProfileError {
    /// The reciprocal unit must be positive.
    #[error("zero reciprocal scale")]
    ZeroScale,
    /// A period must contain between one and 65535 equal bins.
    #[error("invalid reciprocal bin count {0}")]
    BinCount(usize),
    /// Band endpoints must be positive and ordered.
    #[error("nonpositive or reversed reciprocal band at bin {0}")]
    Band(usize),
    /// The prefix tables could not be allocated.
    #[error("could not allocate reciprocal prefix tables")]
    Allocation,
    /// A centered line requires at least three and at most u32::MAX sites.
    #[error("unsupported normal extent {0}")]
    Extent(usize),
    /// At least one material period is required.
    #[error("zero material periods")]
    ZeroPeriods,
    /// The phase must lie in the first period.
    #[error("phase tick {tick} outside period of {period} ticks")]
    Phase {
        /// Supplied phase.
        tick: u64,
        /// Exclusive upper bound.
        period: u64,
    },
    /// The requested center is outside the registered grid.
    #[error("material center {0} outside the normal grid")]
    Center(usize),
}

fn reserve(count: usize) -> Result<Vec<Segment>, ProfileError> {
    let mut bins = Vec::new();
    bins.try_reserve_exact(count)
        .map_err(|_| ProfileError::Allocation)?;
    Ok(bins)
}

/// Immutable one-period prefix tables. Construction takes O(C) time and storage.
#[derive(Debug)]
pub struct ReciprocalProfile {
    scale: u64,
    count: u16,
    lower: construction::Prefix,
    upper: construction::Prefix,
}

impl ReciprocalProfile {
    /// Enclose the positive reciprocal coefficient by `[lower, upper] / scale`
    /// in each successive phase bin, starting at phase zero. Exact integer
    /// heights use equal endpoints. Input conversion must round outwards.
    pub fn new(scale: u64, bands: &[Band]) -> Result<Self, ProfileError> {
        if scale == 0 {
            return Err(ProfileError::ZeroScale);
        }
        let count = u16::try_from(bands.len()).map_err(|_| ProfileError::BinCount(bands.len()))?;
        if count == 0 {
            return Err(ProfileError::BinCount(0));
        }
        for (i, band) in bands.iter().enumerate() {
            if band.lower == 0 || band.lower > band.upper {
                return Err(ProfileError::Band(i));
            }
        }
        let (lower, upper) =
            construction::build(bands, reserve(bands.len())?, reserve(bands.len())?);
        Ok(Self {
            scale,
            count,
            lower,
            upper,
        })
    }

    /// Register M full periods across n grid spacings. A period has n*C ticks.
    /// At node j the material phase is `M*j/n + phase_ticks/(n*C)` modulo one.
    /// The origin is exact. Recompute its tick representation on refinement.
    pub fn on_grid(
        &self,
        sites: usize,
        periods: u32,
        phase_ticks: u64,
    ) -> Result<Sampling<'_>, ProfileError> {
        let n = u32::try_from(sites).map_err(|_| ProfileError::Extent(sites))?;
        if n < 3 {
            return Err(ProfileError::Extent(sites));
        }
        if periods == 0 {
            return Err(ProfileError::ZeroPeriods);
        }
        let period = u64::from(n) * u64::from(self.count);
        if phase_ticks >= period {
            return Err(ProfileError::Phase {
                tick: phase_ticks,
                period,
            });
        }
        Ok(Sampling {
            profile: self,
            n,
            periods,
            phase_ticks,
        })
    }
}

/// A profile with fixed normal extent, period count and phase.
#[derive(Clone, Copy, Debug)]
pub struct Sampling<'a> {
    profile: &'a ReciprocalProfile,
    n: u32,
    periods: u32,
    phase_ticks: u64,
}

impl Sampling<'_> {
    /// Registered normal extent.
    pub fn sites(self) -> usize {
        self.n as usize
    }

    /// Common denominator of reciprocal heights.
    pub fn scale(self) -> u64 {
        self.profile.scale
    }

    /// Preserve the exact integral numerators until fractional refinement.
    pub(crate) fn fine_link(self, center: usize) -> Result<(u128, u128), ProfileError> {
        if center >= self.sites() {
            return Err(ProfileError::Center(center));
        }
        let (low, high, length) = kernel::integrals(
            construction::column(&self.profile.lower),
            construction::column(&self.profile.upper),
            self.n,
            self.profile.count,
            self.periods,
            self.phase_ticks,
            center as u32,
        );
        Ok(refine(low, high, u128::from(length)))
    }

    /// Outward enclosure of the average of `scale / k` from node j−1 to
    /// node j+1, centered at material site j. Multiply the result by
    /// `2 dx / scale` for the integrated resistance. Evaluation takes O(1)
    /// work and scratch, including links spanning many full periods.
    pub fn link(self, center: usize) -> Result<Band, ProfileError> {
        if center >= self.sites() {
            return Err(ProfileError::Center(center));
        }
        Ok(kernel::evaluate(
            construction::column(&self.profile.lower),
            construction::column(&self.profile.upper),
            self.n,
            self.profile.count,
            self.periods,
            self.phase_ticks,
            center as u32,
        ))
    }
}

#[cfg(test)]
mod layer_tests;
