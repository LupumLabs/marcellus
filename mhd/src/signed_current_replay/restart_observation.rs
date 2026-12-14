//! Exact bounded replay for the three-coordinate analog restart fixture.
//!
//! The fixture has unit damping, zero active motion and zero applied force.
//! Each coordinate owner reports 3/16 on the window `[0, ln 2]`. Its analog
//! error radius is `3ρ/16`. The forecast owner is half the orthogonal
//! projector onto the plane perpendicular to `(1, 1, 1)` and measures heat
//! on `[ln 2, ln 4]` on the same clock.
//!
//! A signed coordinate mantissa `m` represents `m/D`, where `D` is the
//! fixture's positive scale. Its meter is compatible exactly when
//! `D² − q ≤ m² ≤ D² + q`, with `ρ = q/D²`. These three meter tests imply
//! the initial energy cap `3(1 + ρ)/2`. All forecast heat,
//! candidate, and tolerance numerators use the unit `1/(64D²)`. The
//! analytic bounds cover the full analog model. A replayed signed witness
//! additionally uses the bounded `i16` coordinate format.

use std::{error::Error, fmt, num::NonZeroU16};

mod kernel;

#[cfg(test)]
mod tests;

pub use kernel::Verdict;

/// The decoded coordinate scale and common noise radius for the fixed record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fixture {
    scale: NonZeroU16,
    noise_numerator: u32,
}

impl Fixture {
    /// Check that `ρ = noise_numerator / scale²` is in `[0, 1)`.
    pub fn new(scale: NonZeroU16, noise_numerator: u32) -> Result<Self, ReplayError> {
        let denominator = Self::scale_squared(scale);
        if u64::from(noise_numerator) >= denominator {
            return Err(ReplayError::NoiseOutOfRange {
                numerator: noise_numerator,
                denominator,
            });
        }
        Ok(Self {
            scale,
            noise_numerator,
        })
    }

    /// The positive denominator `D` for signed coordinate mantissas.
    pub const fn scale(self) -> NonZeroU16 {
        self.scale
    }

    /// The numerator `q` of `ρ` in units of `1/D²`.
    pub const fn noise_numerator(self) -> u32 {
        self.noise_numerator
    }

    const fn scale_squared(scale: NonZeroU16) -> u64 {
        let scale = scale.get() as u64;
        scale * scale
    }

    /// The positive denominator common to forecast heat, candidate and tolerance.
    pub const fn heat_denominator(self) -> u64 {
        64 * Self::scale_squared(self.scale)
    }

    /// Bind a scalar forecast and closed absolute tolerance to this fixture.
    /// Both numerators use [`Self::heat_denominator`].
    pub const fn query(self, candidate_numerator: i64, tolerance_numerator: u64) -> HeatQuery {
        HeatQuery {
            fixture: self,
            candidate_numerator,
            tolerance_numerator,
        }
    }
}

/// Why the supplied noise level or signed restart was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayError {
    /// The common relative noise is at least one.
    NoiseOutOfRange {
        /// Numerator of the supplied relative noise.
        numerator: u32,
        /// Denominator `D²` of the supplied relative noise.
        denominator: u64,
    },
    /// A coordinate of the signed candidate fails its meter test.
    IncompatibleMeter {
        /// First incompatible coordinate, starting at zero.
        coordinate: usize,
        /// The incompatible signed mantissa.
        mantissa: i16,
    },
}

impl fmt::Display for ReplayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::NoiseOutOfRange {
                numerator,
                denominator,
            } => write!(f, "noise numerator {numerator} must be below {denominator}"),
            Self::IncompatibleMeter {
                coordinate,
                mantissa,
            } => write!(
                f,
                "coordinate {coordinate} with mantissa {mantissa} fails its meter bound"
            ),
        }
    }
}

impl Error for ReplayError {}

/// A forecast query in the heat units of its checked fixture.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeatQuery {
    fixture: Fixture,
    candidate_numerator: i64,
    tolerance_numerator: u64,
}

impl HeatQuery {
    /// The fixed full record, noise level and units used by this query.
    pub const fn fixture(self) -> Fixture {
        self.fixture
    }

    /// The signed scalar forecast numerator.
    pub const fn candidate_numerator(self) -> i64 {
        self.candidate_numerator
    }

    /// The nonnegative absolute tolerance numerator.
    pub const fn tolerance_numerator(self) -> u64 {
        self.tolerance_numerator
    }

    /// Compute the physical hull and the analytic positive-semidefinite outer
    /// bound for this same record and query, in that order.
    pub fn bounds(self) -> (PhysicalBound, PsdBound) {
        let (physical, psd) =
            kernel::bound_numerators(self.fixture.scale.get(), self.fixture.noise_numerator);
        (
            PhysicalBound {
                query: self,
                upper_numerator: physical,
            },
            PsdBound {
                query: self,
                upper_numerator: psd,
            },
        )
    }

    /// Check all three meters and replay the forecast at the signed restart.
    pub fn replay_signed(self, mantissas: [i16; 3]) -> Result<PhysicalWitness, ReplayError> {
        let scale = self.fixture.scale.get();
        let noise_numerator = self.fixture.noise_numerator;
        for (coordinate, mantissa) in mantissas.into_iter().enumerate() {
            if !kernel::meter_contains(mantissa, scale, noise_numerator) {
                return Err(ReplayError::IncompatibleMeter {
                    coordinate,
                    mantissa,
                });
            }
        }
        let [z0, z1, z2] = mantissas;
        Ok(PhysicalWitness {
            query: self,
            mantissas,
            heat_numerator: kernel::owner_heat(z0, z1, z2),
        })
    }

    fn classify(self, lower: i64, upper: i64) -> Verdict {
        kernel::interval_verdict(
            lower,
            upper,
            self.candidate_numerator,
            self.tolerance_numerator,
        )
    }
}

/// The closed heat hull of the physical restarts compatible with the record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PhysicalBound {
    query: HeatQuery,
    upper_numerator: i64,
}

impl PhysicalBound {
    /// The query used by this bound.
    pub const fn query(self) -> HeatQuery {
        self.query
    }

    /// The inclusive lower and upper numerators in the query's heat units.
    pub const fn numerators(self) -> (i64, i64) {
        (0, self.upper_numerator)
    }

    /// Classify the hull against the query's closed tolerance band.
    pub fn verdict(self) -> Verdict {
        let (lower, upper) = self.numerators();
        self.query.classify(lower, upper)
    }
}

/// The closed analytic outer bound on heat in the positive-semidefinite lift.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PsdBound {
    query: HeatQuery,
    upper_numerator: i64,
}

impl PsdBound {
    /// The query used by this bound.
    pub const fn query(self) -> HeatQuery {
        self.query
    }

    /// The inclusive lower and upper numerators in the query's heat units.
    pub const fn numerators(self) -> (i64, i64) {
        (0, self.upper_numerator)
    }

    /// Classify the outer bound against the query's closed tolerance band.
    pub fn verdict(self) -> Verdict {
        let (lower, upper) = self.numerators();
        self.query.classify(lower, upper)
    }
}

/// A checked signed restart and its forecast for the full record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PhysicalWitness {
    query: HeatQuery,
    mantissas: [i16; 3],
    heat_numerator: i64,
}

impl PhysicalWitness {
    /// The query used by this witness.
    pub const fn query(self) -> HeatQuery {
        self.query
    }

    /// The three signed coordinate mantissas in the fixture's coordinate units.
    pub const fn mantissas(self) -> [i16; 3] {
        self.mantissas
    }

    /// The heat numerator in the query's units.
    pub const fn heat_numerator(self) -> i64 {
        self.heat_numerator
    }

    /// Whether this compatible physical restart refutes universal tolerance.
    /// A heat value at either closed tolerance edge passes.
    pub fn refutes(self) -> bool {
        self.query
            .classify(self.heat_numerator, self.heat_numerator)
            == Verdict::DefinitelyOutside
    }
}

/// Decide whether two worlds share a complete analog increment record.
///
/// Each pair gives two consecutive true increments. Both pairs and the
/// independent cumulative endpoint error radius are in the same caller-supplied
/// tick units. Equality at the overlap threshold gives a common record.
pub fn shared_record(p: [i32; 2], q: [i32; 2], radius: u32) -> bool {
    let [p0, p1] = p;
    let [q0, q1] = q;
    kernel::shared_record(p0, p1, q0, q1, radius)
}
