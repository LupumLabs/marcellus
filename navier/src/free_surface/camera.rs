//! Finite admission of a declared affine camera in exact dyadic turns.
//!
//! One constant matrix and offset are selected per branch from six independent
//! boxes and used over the whole unit square. Admission checks every such
//! selection. Relating this declared map to actual ray hits or visibility is a
//! separate interpretation premise. Times are Q32 second offsets relative to
//! the caller's selected observation origin. Missing mass is never normalized.

pub const MAX_AFFINE_BRANCHES: usize = 16;
pub const Q32_ONE: i64 = 4_294_967_296;
const DENSITY_NUMERATOR: u128 = 79_228_162_514_264_337_593_543_950_336;

/// A typed refusal of this finite contract, without a tolerance claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CameraAdmissionError {
    InvalidCoefficient,
    InvalidTimeWindow,
    WorkLimit,
    RetentionExceedsOriginal { branch_index: usize },
    TimeOutsideWindow { branch_index: usize },
    ZeroOriginalMass,
    DeterminantUncertified { branch_index: usize },
    ChartUncertified { branch_index: usize },
}

/// A closed signed Q32 interval contained in [-1, 1] turns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosedQ32 {
    lower: i64,
    upper: i64,
}

impl ClosedQ32 {
    pub const fn new(lower_q32: i64, upper_q32: i64) -> Result<Self, CameraAdmissionError> {
        let interval = Self {
            lower: lower_q32,
            upper: upper_q32,
        };
        if coefficient_valid(interval) {
            Ok(interval)
        } else {
            Err(CameraAdmissionError::InvalidCoefficient)
        }
    }

    pub const fn lower_q32(self) -> i64 {
        self.lower
    }
    pub const fn upper_q32(self) -> i64 {
        self.upper
    }
}

/// Inclusive Q32 second offsets relative to one caller-selected origin.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TimeWindow {
    first_q32: u64,
    last_q32: u64,
}

impl TimeWindow {
    pub const fn new(first_q32: u64, last_q32: u64) -> Result<Self, CameraAdmissionError> {
        if first_q32 <= last_q32 {
            Ok(Self {
                first_q32,
                last_q32,
            })
        } else {
            Err(CameraAdmissionError::InvalidTimeWindow)
        }
    }

    pub const fn first_q32(self) -> u64 {
        self.first_q32
    }
    pub const fn last_q32(self) -> u64 {
        self.last_q32
    }
}

/// Coefficients are [a00, a01, a10, a11, b0, b1], all in Q32 turns.
/// The input position is the branch tag; repeated times remain separate atoms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineBranch {
    coefficients: [ClosedQ32; 6],
    time_q32: u64,
    original_weight: u32,
    retained_weight: u32,
}

impl AffineBranch {
    pub const fn new(
        coefficients: [ClosedQ32; 6],
        time_q32: u64,
        original_weight: u32,
        retained_weight: u32,
    ) -> Self {
        Self {
            coefficients,
            time_q32,
            original_weight,
            retained_weight,
        }
    }

    pub const fn coefficients(self) -> [ClosedQ32; 6] {
        self.coefficients
    }
    pub const fn time_q32(self) -> u64 {
        self.time_q32
    }
    pub const fn original_weight(self) -> u32 {
        self.original_weight
    }
    pub const fn retained_weight(self) -> u32 {
        self.retained_weight
    }
}

/// An upward density bound in Q32 units. Only admission constructs one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DensityCapQ32 {
    raw: u128,
}

impl DensityCapQ32 {
    pub const fn raw_q32(self) -> u128 {
        self.raw
    }
}

/// An owned, bounded receipt preserving branch order and original mass.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedAffineCamera {
    branches: [AffineBranch; MAX_AFFINE_BRANCHES],
    count: usize,
    window: TimeWindow,
    original_mass: u64,
    retained_mass: u64,
    omitted_mass: u64,
    density_cap: DensityCapQ32,
}

impl AdmittedAffineCamera {
    pub const fn branch_count(&self) -> usize {
        self.count
    }

    pub fn branch(&self, index: usize) -> Option<AffineBranch> {
        if index < self.count && index < MAX_AFFINE_BRANCHES {
            Some(self.branches[index])
        } else {
            None
        }
    }

    pub const fn window(&self) -> TimeWindow {
        self.window
    }
    pub const fn original_mass(&self) -> u64 {
        self.original_mass
    }
    pub const fn retained_mass(&self) -> u64 {
        self.retained_mass
    }
    pub const fn omitted_mass(&self) -> u64 {
        self.omitted_mass
    }
    pub const fn density_cap(&self) -> DensityCapQ32 {
        self.density_cap
    }
}

const ZERO_INTERVAL: ClosedQ32 = ClosedQ32 { lower: 0, upper: 0 };
const ZERO_BRANCH: AffineBranch = AffineBranch {
    coefficients: [ZERO_INTERVAL; 6],
    time_q32: 0,
    original_weight: 0,
    retained_weight: 0,
};

const fn coefficient_valid(interval: ClosedQ32) -> bool {
    -Q32_ONE <= interval.lower && interval.lower <= interval.upper && interval.upper <= Q32_ONE
}

fn validate_branch(
    branch: AffineBranch,
    index: usize,
    window: TimeWindow,
) -> Result<(), CameraAdmissionError> {
    let c = branch.coefficients;
    if !coefficient_valid(c[0])
        || !coefficient_valid(c[1])
        || !coefficient_valid(c[2])
        || !coefficient_valid(c[3])
        || !coefficient_valid(c[4])
        || !coefficient_valid(c[5])
    {
        return Err(CameraAdmissionError::InvalidCoefficient);
    }
    if branch.retained_weight > branch.original_weight {
        return Err(CameraAdmissionError::RetentionExceedsOriginal {
            branch_index: index,
        });
    }
    if branch.time_q32 < window.first_q32 || branch.time_q32 > window.last_q32 {
        return Err(CameraAdmissionError::TimeOutsideWindow {
            branch_index: index,
        });
    }
    Ok(())
}

fn min_i128(first: i128, second: i128) -> i128 {
    if first < second { first } else { second }
}

fn max_i128(first: i128, second: i128) -> i128 {
    if first > second { first } else { second }
}

/// Exact extrema of a product of two independent closed intervals.
fn product_bounds(first: ClosedQ32, second: ClosedQ32) -> [i128; 2] {
    let ll = i128::from(first.lower) * i128::from(second.lower);
    let lu = i128::from(first.lower) * i128::from(second.upper);
    let ul = i128::from(first.upper) * i128::from(second.lower);
    let uu = i128::from(first.upper) * i128::from(second.upper);
    [
        min_i128(min_i128(ll, lu), min_i128(ul, uu)),
        max_i128(max_i128(ll, lu), max_i128(ul, uu)),
    ]
}

fn row_inside(first: ClosedQ32, second: ClosedQ32, offset: ClosedQ32) -> bool {
    let lower = i128::from(offset.lower)
        + min_i128(0, i128::from(first.lower))
        + min_i128(0, i128::from(second.lower));
    let upper = i128::from(offset.upper)
        + max_i128(0, i128::from(first.upper))
        + max_i128(0, i128::from(second.upper));
    lower >= 0 && upper <= i128::from(Q32_ONE)
}

/// Called only after all six coefficient intervals have been validated.
fn geometry_density(branch: AffineBranch, index: usize) -> Result<u128, CameraAdmissionError> {
    let c = branch.coefficients;
    let diagonal = product_bounds(c[0], c[3]);
    let off_diagonal = product_bounds(c[1], c[2]);
    let lower = diagonal[0] - off_diagonal[1];
    let upper = diagonal[1] - off_diagonal[0];
    let determinant_floor = if lower > 0 {
        lower as u128
    } else if upper < 0 {
        (-upper) as u128
    } else {
        return Err(CameraAdmissionError::DeterminantUncertified {
            branch_index: index,
        });
    };
    if !row_inside(c[0], c[1], c[4]) || !row_inside(c[2], c[3], c[5]) {
        return Err(CameraAdmissionError::ChartUncertified {
            branch_index: index,
        });
    }
    let quotient = DENSITY_NUMERATOR / determinant_floor;
    let remainder = DENSITY_NUMERATOR % determinant_floor;
    Ok(if remainder == 0 {
        quotient
    } else {
        quotient + 1
    })
}

fn branch_density(
    branch: AffineBranch,
    index: usize,
    window: TimeWindow,
) -> Result<u128, CameraAdmissionError> {
    validate_branch(branch, index, window)?;
    if branch.original_weight == 0 {
        Ok(0)
    } else {
        geometry_density(branch, index)
    }
}

/// Admit at most sixteen branches, with bounded storage and exact arithmetic.
/// All branches retain their input words and weights. A zero original weight
/// skips only geometry; representation, retention and time are still checked.
pub fn admit(
    window: TimeWindow,
    branches: &[AffineBranch],
) -> Result<AdmittedAffineCamera, CameraAdmissionError> {
    if window.first_q32 > window.last_q32 {
        return Err(CameraAdmissionError::InvalidTimeWindow);
    }
    let count = branches.len();
    if count > MAX_AFFINE_BRANCHES {
        return Err(CameraAdmissionError::WorkLimit);
    }
    let mut stored = [ZERO_BRANCH; MAX_AFFINE_BRANCHES];
    let mut original_mass = 0_u64;
    let mut retained_mass = 0_u64;
    let mut cap = 0_u128;
    let mut refusal = None;
    let mut index = 0;
    while index < count {
        if refusal.is_none() {
            let branch = branches[index];
            match branch_density(branch, index, window) {
                Ok(branch_cap) => {
                    cap = if branch_cap > cap { branch_cap } else { cap };
                    original_mass += u64::from(branch.original_weight);
                    retained_mass += u64::from(branch.retained_weight);
                    stored[index] = branch;
                }
                Err(error) => refusal = Some(error),
            }
        }
        index += 1;
    }
    if let Some(error) = refusal {
        return Err(error);
    }
    if original_mass == 0 {
        return Err(CameraAdmissionError::ZeroOriginalMass);
    }
    Ok(AdmittedAffineCamera {
        branches: stored,
        count,
        window,
        original_mass,
        retained_mass,
        omitted_mass: original_mass - retained_mass,
        density_cap: DensityCapQ32 { raw: cap },
    })
}
