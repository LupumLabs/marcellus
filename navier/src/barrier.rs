//! Finite checks for moving-sphere cumulative barriers.
//!
//! The release enclosure is conditional on bounded startup and continuum comparison.
//! Physical use requires separate validation and authorization.

use std::{cmp::Ordering, num::NonZeroU64};

use num_bigint::BigInt;
use num_rational::BigRational;

mod arithmetic;
mod checker;
mod model;
mod polynomial;
mod startup;
mod terminal;
#[cfg(test)]
mod tests;

pub use model::{AmountBounds, Boundary, Observation, Parameters, Problem};
pub use startup::{StartupError, propose_startup};
pub use terminal::{CheckedHistory, ObservationError, ShellAmount, SignedExchange};

const MAX_PATCHES: usize = 32;
const MAX_SLABS: usize = 32;
const MAX_OPERATIONS: u64 = 4_000_000;
const MAX_BOXES: u32 = 4096;

/// A canonical bounded input coefficient; a zero denominator is unrepresentable.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Scalar {
    numerator: i64,
    denominator: NonZeroU64,
}

impl Scalar {
    pub const ZERO: Self = Self::integer(0);
    pub const ONE: Self = Self::integer(1);

    pub const fn integer(numerator: i64) -> Self {
        Self {
            numerator,
            denominator: NonZeroU64::MIN,
        }
    }

    pub const fn numerator(self) -> i64 {
        self.numerator
    }

    pub const fn denominator(self) -> u64 {
        self.denominator.get()
    }

    pub fn ratio(numerator: i64, denominator: u64) -> Result<Self, InputError> {
        if denominator == 0 {
            return Err(InputError::Denominator);
        }
        let (mut a, mut b) = (numerator.unsigned_abs(), denominator);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        Ok(Self {
            numerator: (i128::from(numerator) / i128::from(a)) as i64,
            denominator: NonZeroU64::new(denominator / a).ok_or(InputError::Denominator)?,
        })
    }

    fn exact(self) -> BigRational {
        BigRational::new(
            BigInt::from(self.numerator),
            BigInt::from(self.denominator.get()),
        )
    }
}

impl Ord for Scalar {
    fn cmp(&self, other: &Self) -> Ordering {
        (i128::from(self.numerator) * i128::from(other.denominator.get()))
            .cmp(&(i128::from(other.numerator) * i128::from(self.denominator.get())))
    }
}

impl PartialOrd for Scalar {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InputError {
    #[error("coefficient denominator must be positive")]
    Denominator,
    #[error("invalid normalized sphere parameters")]
    Parameters,
    #[error("shell observations must cover the annulus with feasible amounts")]
    Observations,
    #[error("amount bounds must be finite, nonnegative and ordered")]
    AmountBounds,
    #[error("mesh requires 1..=32 increasing patches covering [0,1]")]
    Mesh,
    #[error("history requires 1..=32 positive-duration slabs on its mesh, with positive radii")]
    History,
    #[error("barriers must have the same horizon")]
    HorizonMismatch,
    #[error("the speed bound does not establish the positive common radius margin")]
    CommonHorizon,
    #[error("rational admission exceeded its bounded arithmetic capacity")]
    Arithmetic,
    #[error("work exceeds four million operations or 4096 boxes")]
    Work,
}

/// Coefficient `[i][j]` multiplies local time^i * local space^j.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Graph {
    coefficients: [[Scalar; 4]; 4],
}

impl Graph {
    pub const fn new(coefficients: [[Scalar; 4]; 4]) -> Self {
        Self { coefficients }
    }

    pub fn coefficients(&self) -> &[[Scalar; 4]; 4] {
        &self.coefficients
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mesh {
    breaks: Vec<Scalar>,
}

impl Mesh {
    pub fn new(breaks: Vec<Scalar>) -> Result<Self, InputError> {
        if !(2..=MAX_PATCHES + 1).contains(&breaks.len())
            || breaks.first() != Some(&Scalar::ZERO)
            || breaks.last() != Some(&Scalar::ONE)
            || breaks.windows(2).any(|pair| pair[0] >= pair[1])
        {
            return Err(InputError::Mesh);
        }
        Ok(Self { breaks })
    }

    pub fn breaks(&self) -> &[Scalar] {
        &self.breaks
    }
}

/// Radius is affine from the previous endpoint.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Slab {
    duration: Scalar,
    end_radius: Scalar,
    patches: Vec<Graph>,
}

impl Slab {
    pub fn duration(&self) -> Scalar {
        self.duration
    }
    pub fn end_radius(&self) -> Scalar {
        self.end_radius
    }
    pub fn patches(&self) -> &[Graph] {
        &self.patches
    }

    pub fn new(
        duration: Scalar,
        end_radius: Scalar,
        patches: Vec<Graph>,
    ) -> Result<Self, InputError> {
        if duration <= Scalar::ZERO
            || end_radius <= Scalar::ZERO
            || !(1..=MAX_PATCHES).contains(&patches.len())
        {
            return Err(InputError::History);
        }
        Ok(Self {
            duration,
            end_radius,
            patches,
        })
    }
}

/// Mesh and time structure are admitted; differential inequalities remain proposals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Proposal {
    initial_radius: Scalar,
    mesh: Mesh,
    slabs: Vec<Slab>,
    horizon: BigRational,
}

impl Proposal {
    pub fn initial_radius(&self) -> Scalar {
        self.initial_radius
    }
    pub fn mesh(&self) -> &Mesh {
        &self.mesh
    }
    pub fn slabs(&self) -> &[Slab] {
        &self.slabs
    }
    pub fn horizon(&self) -> &BigRational {
        &self.horizon
    }

    /// The proposed zero may be shifted to cover initial reconstruction error.
    /// Evaluation checks its order against the physical initial radius one.
    pub fn new(initial_radius: Scalar, mesh: Mesh, slabs: Vec<Slab>) -> Result<Self, InputError> {
        if initial_radius <= Scalar::ZERO
            || !(1..=MAX_SLABS).contains(&slabs.len())
            || slabs
                .iter()
                .any(|slab| slab.patches.len() + 1 != mesh.breaks.len())
        {
            return Err(InputError::History);
        }
        let mut budget = Budget::admission();
        let mut arithmetic = arithmetic::Arithmetic(&mut budget);
        let mut horizon = arithmetic::integer(0);
        for slab in &slabs {
            horizon = arithmetic
                .add(&horizon, &slab.duration.exact())
                .map_err(|_| InputError::Arithmetic)?;
        }
        Ok(Self {
            initial_radius,
            mesh,
            slabs,
            horizon,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pair {
    pub upper_deficit: Proposal,
    pub lower_deficit: Proposal,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    UpperDeficit,
    LowerDeficit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stage {
    Initial,
    Slope,
    Bulk,
    Kinetic,
    OuterBoundary,
    SpatialJoin,
    TemporalJoin,
    Zero,
    Radius,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum CheckError {
    #[error("barrier arithmetic work exhausted")]
    Operations,
    #[error("barrier box work exhausted")]
    Boxes,
    #[error("barrier arithmetic capacity exceeded")]
    Arithmetic,
    /// An exact identity, domain check or sign enclosure disproved the constraint.
    #[error("violated {stage:?} for {role:?}, slab {slab}, patch {patch}")]
    Violated {
        role: Role,
        slab: usize,
        patch: usize,
        stage: Stage,
    },
    /// The depth limit left the sign unresolved; no violation was established.
    #[error("unresolved {stage:?} for {role:?}, slab {slab}, patch {patch}")]
    Unresolved {
        role: Role,
        slab: usize,
        patch: usize,
        stage: Stage,
    },
    #[error("checked endpoint intervals are inconsistent")]
    EndpointOrder,
}

/// Credits bound rational operations and visited boxes; started work is retained.
#[derive(Debug)]
pub struct Budget {
    operations: u64,
    boxes: u32,
}

impl Budget {
    pub fn new(operations: u64, boxes: u32) -> Result<Self, InputError> {
        if operations > MAX_OPERATIONS || boxes > MAX_BOXES {
            return Err(InputError::Work);
        }
        Ok(Self { operations, boxes })
    }

    fn admission() -> Self {
        Self {
            operations: 100_000,
            boxes: 0,
        }
    }

    pub fn remaining_operations(&self) -> u64 {
        self.operations
    }
    pub fn remaining_boxes(&self) -> u32 {
        self.boxes
    }

    fn operation(&mut self) -> Result<(), CheckError> {
        if self.operations == 0 {
            return Err(CheckError::Operations);
        }
        self.operations -= 1;
        Ok(())
    }

    fn visit(&mut self) -> Result<(), CheckError> {
        if self.boxes == 0 {
            return Err(CheckError::Boxes);
        }
        self.boxes -= 1;
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReleaseInterval {
    lower: BigRational,
    upper: BigRational,
}

impl ReleaseInterval {
    pub fn lower(&self) -> &BigRational {
        &self.lower
    }
    pub fn upper(&self) -> &BigRational {
        &self.upper
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refinement {
    /// Every finite barrier obligation passed; the continuum theorem remains assumed.
    InequalitiesVerified,
    Unverified(CheckError),
}

/// Retains the exact problem and proposals; an unresolved check keeps the fallback.
#[derive(Debug)]
pub struct Evaluation<'a> {
    problem: &'a Problem,
    proposals: &'a Pair,
    interval: ReleaseInterval,
    checked: Result<CheckedHistory<'a>, CheckError>,
    operations: u64,
    boxes: u32,
}

impl<'a> Evaluation<'a> {
    pub fn problem(&self) -> &Problem {
        self.problem
    }
    pub fn proposals(&self) -> &Pair {
        self.proposals
    }
    pub fn interval(&self) -> &ReleaseInterval {
        &self.interval
    }
    pub fn refinement(&self) -> Refinement {
        match self.checked {
            Ok(_) => Refinement::InequalitiesVerified,
            Err(error) => Refinement::Unverified(error),
        }
    }
    pub fn checked_history(&self) -> Option<CheckedHistory<'a>> {
        self.checked.ok()
    }
    pub fn operations(&self) -> u64 {
        self.operations
    }
    pub fn boxes(&self) -> u32 {
        self.boxes
    }
}

/// Checks both histories over their common horizon and intersects with the fallback.
///
/// Proposal construction and fallback arithmetic have separate fixed admission
/// limits. `budget` pays for refinement, including failed checks. Acceptance is
/// conditional on the bounded-mild solution class and the moving-sphere
/// comparison argument behind the release enclosure.
pub fn evaluate<'a>(
    problem: &'a Problem,
    proposals: &'a Pair,
    budget: &mut Budget,
) -> Result<Evaluation<'a>, InputError> {
    if proposals.upper_deficit.horizon != proposals.lower_deficit.horizon {
        return Err(InputError::HorizonMismatch);
    }
    let fallback = problem.fallback_at(&proposals.upper_deficit.horizon)?;
    let before = (budget.operations, budget.boxes);
    let checked = checker::check(problem, proposals, budget).and_then(|interval| {
        let interval = ReleaseInterval {
            lower: interval.lower.max(fallback.lower.clone()),
            upper: interval.upper.min(fallback.upper.clone()),
        };
        if interval.lower > interval.upper {
            Err(CheckError::EndpointOrder)
        } else {
            Ok(interval)
        }
    });
    let (interval, checked) = match checked {
        Ok(interval) => (interval, Ok(CheckedHistory::new(problem, proposals))),
        Err(error) => (fallback, Err(error)),
    };
    Ok(Evaluation {
        problem,
        proposals,
        interval,
        checked,
        operations: before.0 - budget.operations,
        boxes: before.1 - budget.boxes,
    })
}
