//! Bounded certificates for a finite weighted grouping in two dimensions.
//!
//! Coordinates and radii are integer numerators with scale `S = 2^q`. A check
//! retains the original denominator `D`, including when retained mass is zero.
//! Success concerns only the supplied finite certificate. Support of actual
//! points, response regularity and correspondence to an observation are separate
//! premises; this API supplies no physical or runtime admission authority.

use super::{Register, free_surface::square};
use std::cmp::Ordering;

/// Reviewed work ceilings, including empty groups; these are not timing claims.
pub const SAMPLE_CEILING: usize = 65_536;
pub const GROUP_CEILING: usize = 65_536;

/// A nominal point, componentwise uncertainty radius and nonnegative mass.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Sample {
    pub mass: u64,
    pub nominal: [i64; 2],
    pub radius: [u64; 2],
}

/// A half-open sample range and its untrusted integer witnesses `v` and `e`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Group {
    pub start: usize,
    pub end: usize,
    pub center: [i64; 2],
    pub declared_mass: u64,
    /// Upper witness for the unnormalized central second moment, in squared
    /// integer-coordinate units.
    pub variance: u128,
    /// Upper witness for `||sum a*(X-c)||`, in integer-coordinate units.
    pub residual: u128,
}

/// A failure of the admitted certificate format, not a physical refutation.
///
/// In particular, `VarianceAboveDisplacement` rejects the canonical restriction
/// `v <= T`; a larger variance bound can be mathematically valid.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvalidInput {
    ZeroDenominator,
    /// `group == groups.len()` identifies an uncovered final sample suffix.
    RangePartition {
        group: usize,
    },
    DeclaredMassMismatch {
        group: usize,
    },
    MassExceedsDenominator {
        sample: usize,
    },
    NonzeroZeroMassWitness {
        group: usize,
    },
    VarianceAboveDisplacement {
        group: usize,
    },
    VarianceUnderestimate {
        group: usize,
    },
    ResidualUnderestimate {
        group: usize,
    },
}

/// The location whose componentwise support exceeded the coordinate cap.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Support {
    Sample { sample: usize },
    Center { group: usize },
}

/// The checked arithmetic stage that exceeded this implementation's capacity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArithmeticStage {
    ProfileDisplacement,
    ProfileResidual,
    ProfileUncertainty,
    ProfileCombinedError,
    ProfileSignedResidual,
    CoordinateMagnitude,
    Mass,
    SignedResidual,
    Displacement,
    Uncertainty,
    ResidualWitnessCap,
    VarianceProduct,
    ResidualSquare,
    ResidualNorm,
    WitnessSquare,
    TotalDisplacement,
    TotalVariance,
    TotalResidual,
    TotalUncertainty,
    TotalCombinedError,
    Traversal,
}

/// A representational or work limit, without a certificate-falsity claim.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProfileLimit {
    ScaleBits,
    CoordinateCap,
    /// Used both for a configured ceiling and an input length exceeding it.
    SampleCount {
        actual: usize,
        limit: usize,
    },
    GroupCount {
        actual: usize,
        limit: usize,
    },
    CoordinateSupport {
        location: Support,
        axis: usize,
    },
    /// This format additionally restricts each witness to `e <= 4*C*A`.
    ResidualWitnessCap {
        group: usize,
    },
    ArithmeticCapacity(ArithmeticStage),
}

/// Deterministic first refusal; other failures may coexist in the same input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    Invalid(InvalidInput),
    OutsideProfile(ProfileLimit),
}

/// An admitted integer encoding and bounded amount of traversal work.
///
/// Construction requires `D > 0`, `q <= 63`, `C <= i64::MAX`, and work limits
/// at most the reviewed ceilings. It also requires `8*C²*D`, `4*C*D`, `2*C*D`
/// and the sum of the latter two to fit `u128`, and `2*C*D <= i128::MAX`.
/// These are restrictions of this representation, not mathematical necessity.
#[derive(Debug)]
pub struct Profile {
    denominator: u64,
    scale_bits: u32,
    scale: u64,
    coordinate_cap: u64,
    max_samples: usize,
    max_groups: usize,
    displacement_cap: u128,
    residual_cap: u128,
    uncertainty_cap: u128,
}

/// Exact retained and missing mass and the sums `V = sum v`, `E = sum e`,
/// `U = sum a*(u_0+u_1)`. No denominator is replaced by retained mass.
#[derive(Debug, PartialEq, Eq)]
pub struct Totals {
    mass: u64,
    missing_mass: u64,
    variance: u128,
    residual: u128,
    uncertainty: u128,
}

/// Success tied to the exact profile and immutable input slices checked.
///
/// Each positive-mass group satisfies `A*(T-v) <= r_0²+r_1² <= e²`, where
/// `T = sum a*||X-c||²` and `r = sum a*(X-c)`. Zero-mass groups have `v=e=0`.
/// Safe shared borrows keep the checked objects immutable during this lifetime.
#[derive(Debug)]
pub struct Checked<'a> {
    profile: &'a Profile,
    samples: &'a [Sample],
    groups: &'a [Group],
    totals: Totals,
}

fn capacity(stage: ArithmeticStage) -> Refusal {
    Refusal::OutsideProfile(ProfileLimit::ArithmeticCapacity(stage))
}

impl Profile {
    /// Validates scalars in fixed work, before any input traversal.
    ///
    /// First failure order: denominator, scale, coordinate encoding, sample and
    /// group ceilings, then displacement, residual, uncertainty, combined and
    /// signed-residual arithmetic caps.
    pub fn new(
        denominator: u64,
        scale_bits: u32,
        coordinate_cap: u64,
        max_samples: usize,
        max_groups: usize,
    ) -> Result<Self, Refusal> {
        if denominator == 0 {
            return Err(Refusal::Invalid(InvalidInput::ZeroDenominator));
        }
        if scale_bits > 63 {
            return Err(Refusal::OutsideProfile(ProfileLimit::ScaleBits));
        }
        // The preceding guard admits exactly the shift range of a u64.
        let scale = 1_u64 << scale_bits;
        if coordinate_cap > i64::MAX as u64 {
            return Err(Refusal::OutsideProfile(ProfileLimit::CoordinateCap));
        }
        if max_samples > SAMPLE_CEILING {
            return Err(Refusal::OutsideProfile(ProfileLimit::SampleCount {
                actual: max_samples,
                limit: SAMPLE_CEILING,
            }));
        }
        if max_groups > GROUP_CEILING {
            return Err(Refusal::OutsideProfile(ProfileLimit::GroupCount {
                actual: max_groups,
                limit: GROUP_CEILING,
            }));
        }
        let cap = u128::from(coordinate_cap);
        let mass = u128::from(denominator);
        let displacement_cap = match cap.checked_mul(cap) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::ProfileDisplacement)),
        };
        let displacement_cap = match displacement_cap.checked_mul(8) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::ProfileDisplacement)),
        };
        let displacement_cap = match displacement_cap.checked_mul(mass) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::ProfileDisplacement)),
        };
        let residual_cap = match cap.checked_mul(4) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::ProfileResidual)),
        };
        let residual_cap = match residual_cap.checked_mul(mass) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::ProfileResidual)),
        };
        let uncertainty_cap = match cap.checked_mul(2) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::ProfileUncertainty)),
        };
        let uncertainty_cap = match uncertainty_cap.checked_mul(mass) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::ProfileUncertainty)),
        };
        match residual_cap.checked_add(uncertainty_cap) {
            Some(_) => (),
            None => return Err(capacity(ArithmeticStage::ProfileCombinedError)),
        }
        // Rmax and Umax are the same integer, but the signed bound is explicit.
        if uncertainty_cap > i128::MAX as u128 {
            return Err(capacity(ArithmeticStage::ProfileSignedResidual));
        }
        Ok(Self {
            denominator,
            scale_bits,
            scale,
            coordinate_cap,
            max_samples,
            max_groups,
            displacement_cap,
            residual_cap,
            uncertainty_cap,
        })
    }

    pub fn denominator(&self) -> u64 {
        self.denominator
    }

    pub fn scale_bits(&self) -> u32 {
        self.scale_bits
    }

    pub fn scale(&self) -> u64 {
        self.scale
    }

    pub fn coordinate_cap(&self) -> u64 {
        self.coordinate_cap
    }

    pub fn max_samples(&self) -> usize {
        self.max_samples
    }

    pub fn max_groups(&self) -> usize {
        self.max_groups
    }

    /// Checks the ordered complete partition without allocation or callbacks.
    ///
    /// First admit sample count, then group count, before reading any element.
    /// In group order check the range, center axes, then each sample's support
    /// axes, remaining mass and exact accumulators. Next check declared mass,
    /// zero-mass witnesses, `v <= T`, the profile's `e` cap, variance and residual
    /// inequalities, and totals. Finally check complete coverage and total caps.
    /// Arithmetic capacity checks occur at the operation they protect.
    pub fn check<'a>(
        &'a self,
        samples: &'a [Sample],
        groups: &'a [Group],
    ) -> Result<Checked<'a>, Refusal> {
        let totals = check_totals(self, samples, groups)?;
        Ok(Checked {
            profile: self,
            samples,
            groups,
            totals,
        })
    }
}

/// Compute owned totals before the public wrapper attaches the original borrows.
fn check_totals(
    profile: &Profile,
    samples: &[Sample],
    groups: &[Group],
) -> Result<Totals, Refusal> {
    if samples.len() > profile.max_samples {
        return Err(Refusal::OutsideProfile(ProfileLimit::SampleCount {
            actual: samples.len(),
            limit: profile.max_samples,
        }));
    }
    if groups.len() > profile.max_groups {
        return Err(Refusal::OutsideProfile(ProfileLimit::GroupCount {
            actual: groups.len(),
            limit: profile.max_groups,
        }));
    }
    let mut totals = Totals {
        mass: 0,
        missing_mass: profile.denominator,
        variance: 0,
        residual: 0,
        uncertainty: 0,
    };
    let mut total_displacement = 0_u128;
    let mut cursor = 0;
    let mut group_index = 0;
    while group_index < groups.len() {
        let group = &groups[group_index];
        if group.start != cursor || group.start > group.end || group.end > samples.len() {
            return Err(Refusal::Invalid(InvalidInput::RangePartition {
                group: group_index,
            }));
        }
        support(
            group.center,
            [0, 0],
            profile.coordinate_cap,
            Support::Center { group: group_index },
        )?;
        let (accumulated, retained_mass) = accumulate_group(profile, samples, group, totals.mass)?;
        totals.mass = retained_mass;
        if accumulated.mass != group.declared_mass {
            return Err(Refusal::Invalid(InvalidInput::DeclaredMassMismatch {
                group: group_index,
            }));
        }
        check_witness(profile.coordinate_cap, group, group_index, &accumulated)?;
        total_displacement = match total_displacement.checked_add(accumulated.displacement) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::TotalDisplacement)),
        };
        totals.variance = match totals.variance.checked_add(group.variance) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::TotalVariance)),
        };
        totals.residual = match totals.residual.checked_add(group.residual) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::TotalResidual)),
        };
        totals.uncertainty = match totals.uncertainty.checked_add(accumulated.uncertainty) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::TotalUncertainty)),
        };
        cursor = group.end;
        group_index = match group_index.checked_add(1) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::Traversal)),
        };
    }
    if cursor != samples.len() {
        return Err(Refusal::Invalid(InvalidInput::RangePartition {
            group: groups.len(),
        }));
    }
    if total_displacement > profile.displacement_cap {
        return Err(capacity(ArithmeticStage::TotalDisplacement));
    }
    if totals.variance > profile.displacement_cap {
        return Err(capacity(ArithmeticStage::TotalVariance));
    }
    if totals.residual > profile.residual_cap {
        return Err(capacity(ArithmeticStage::TotalResidual));
    }
    if totals.uncertainty > profile.uncertainty_cap {
        return Err(capacity(ArithmeticStage::TotalUncertainty));
    }
    match totals.residual.checked_add(totals.uncertainty) {
        Some(_) => (),
        None => return Err(capacity(ArithmeticStage::TotalCombinedError)),
    }
    totals.missing_mass = match profile.denominator.checked_sub(totals.mass) {
        Some(value) => value,
        None => return Err(capacity(ArithmeticStage::Mass)),
    };
    Ok(totals)
}

impl Totals {
    pub fn mass(&self) -> u64 {
        self.mass
    }

    pub fn missing_mass(&self) -> u64 {
        self.missing_mass
    }

    pub fn variance(&self) -> u128 {
        self.variance
    }

    pub fn residual(&self) -> u128 {
        self.residual
    }

    pub fn uncertainty(&self) -> u128 {
        self.uncertainty
    }
}

impl<'a> Checked<'a> {
    pub fn profile(&self) -> &'a Profile {
        self.profile
    }

    pub fn samples(&self) -> &'a [Sample] {
        self.samples
    }

    pub fn groups(&self) -> &'a [Group] {
        self.groups
    }

    pub fn totals(&self) -> &Totals {
        &self.totals
    }
}

fn magnitude(value: i128) -> Result<u128, Refusal> {
    if value < 0 {
        match 0_i128.checked_sub(value) {
            // The checked negation is nonnegative, so this cast is exact.
            Some(nonnegative) => Ok(nonnegative as u128),
            None => Err(capacity(ArithmeticStage::CoordinateMagnitude)),
        }
    } else {
        Ok(value as u128)
    }
}

fn support(
    nominal: [i64; 2],
    radius: [u64; 2],
    coordinate_cap: u64,
    location: Support,
) -> Result<(), Refusal> {
    let mut axis: usize = 0;
    while axis < 2 {
        let absolute = magnitude(i128::from(nominal[axis]))?;
        let extent = match absolute.checked_add(u128::from(radius[axis])) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::CoordinateMagnitude)),
        };
        if extent > u128::from(coordinate_cap) {
            return Err(Refusal::OutsideProfile(ProfileLimit::CoordinateSupport {
                location,
                axis,
            }));
        }
        axis = match axis.checked_add(1) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::Traversal)),
        };
    }
    Ok(())
}

struct Accumulated {
    mass: u64,
    residual: [i128; 2],
    displacement: u128,
    uncertainty: u128,
}

/// The caller has admitted this group's range and center. Keep sample traversal
/// in its own concrete loop for extraction, returning private state only on success.
fn accumulate_group(
    profile: &Profile,
    samples: &[Sample],
    group: &Group,
    mut retained_mass: u64,
) -> Result<(Accumulated, u64), Refusal> {
    let mut accumulated = Accumulated {
        mass: 0,
        residual: [0, 0],
        displacement: 0,
        uncertainty: 0,
    };
    let mut sample_index = group.start;
    while sample_index < group.end {
        let sample = &samples[sample_index];
        support(
            sample.nominal,
            sample.radius,
            profile.coordinate_cap,
            Support::Sample {
                sample: sample_index,
            },
        )?;
        let remaining = match profile.denominator.checked_sub(retained_mass) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::Mass)),
        };
        if sample.mass > remaining {
            return Err(Refusal::Invalid(InvalidInput::MassExceedsDenominator {
                sample: sample_index,
            }));
        }
        retained_mass = match retained_mass.checked_add(sample.mass) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::Mass)),
        };
        accumulated = accumulate(sample, group.center, accumulated)?;
        sample_index = match sample_index.checked_add(1) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::Traversal)),
        };
    }
    Ok((accumulated, retained_mass))
}

fn accumulate(
    sample: &Sample,
    center: [i64; 2],
    mut accumulated: Accumulated,
) -> Result<Accumulated, Refusal> {
    accumulated.mass = match accumulated.mass.checked_add(sample.mass) {
        Some(value) => value,
        None => return Err(capacity(ArithmeticStage::Mass)),
    };
    let mut squared_distance = 0_u128;
    let mut radius_sum = 0_u128;
    let mut axis: usize = 0;
    while axis < 2 {
        // Widen both operands before subtraction; i64::MIN is never negated.
        let difference =
            match i128::from(sample.nominal[axis]).checked_sub(i128::from(center[axis])) {
                Some(value) => value,
                None => return Err(capacity(ArithmeticStage::SignedResidual)),
            };
        // Every u64 fits i128; a cast keeps this widening concrete for extraction.
        let weighted = match difference.checked_mul(sample.mass as i128) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::SignedResidual)),
        };
        accumulated.residual[axis] = match accumulated.residual[axis].checked_add(weighted) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::SignedResidual)),
        };
        let absolute = magnitude(difference)?;
        let squared = match absolute.checked_mul(absolute) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::Displacement)),
        };
        squared_distance = match squared_distance.checked_add(squared) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::Displacement)),
        };
        radius_sum = match radius_sum.checked_add(u128::from(sample.radius[axis])) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::Uncertainty)),
        };
        axis = match axis.checked_add(1) {
            Some(value) => value,
            None => return Err(capacity(ArithmeticStage::Traversal)),
        };
    }
    let displacement = match squared_distance.checked_mul(u128::from(sample.mass)) {
        Some(value) => value,
        None => return Err(capacity(ArithmeticStage::Displacement)),
    };
    accumulated.displacement = match accumulated.displacement.checked_add(displacement) {
        Some(value) => value,
        None => return Err(capacity(ArithmeticStage::Displacement)),
    };
    let uncertainty = match radius_sum.checked_mul(u128::from(sample.mass)) {
        Some(value) => value,
        None => return Err(capacity(ArithmeticStage::Uncertainty)),
    };
    accumulated.uncertainty = match accumulated.uncertainty.checked_add(uncertainty) {
        Some(value) => value,
        None => return Err(capacity(ArithmeticStage::Uncertainty)),
    };
    Ok(accumulated)
}

fn wide(value: u128) -> Register<4> {
    // These two low-word casts decompose the integer, without losing any bits.
    Register::from_limbs([value as u64, (value >> 64) as u64, 0, 0])
}

fn residual_squared(residual: [i128; 2]) -> Result<Register<4>, Refusal> {
    let first = magnitude(residual[0])?;
    let second = magnitude(residual[1])?;
    let mut squared = match square(first) {
        Ok(value) => value,
        Err(_) => return Err(capacity(ArithmeticStage::ResidualSquare)),
    };
    let second = match square(second) {
        Ok(value) => value,
        Err(_) => return Err(capacity(ArithmeticStage::ResidualSquare)),
    };
    if squared.overflowing_add(&second) {
        return Err(capacity(ArithmeticStage::ResidualNorm));
    }
    Ok(squared)
}

fn check_witness(
    coordinate_cap: u64,
    group: &Group,
    group_index: usize,
    accumulated: &Accumulated,
) -> Result<(), Refusal> {
    if accumulated.mass == 0 {
        if group.variance != 0 || group.residual != 0 {
            return Err(Refusal::Invalid(InvalidInput::NonzeroZeroMassWitness {
                group: group_index,
            }));
        }
        return Ok(());
    }
    if group.variance > accumulated.displacement {
        return Err(Refusal::Invalid(InvalidInput::VarianceAboveDisplacement {
            group: group_index,
        }));
    }
    let residual_cap = match u128::from(coordinate_cap).checked_mul(4) {
        Some(value) => value,
        None => return Err(capacity(ArithmeticStage::ResidualWitnessCap)),
    };
    let residual_cap = match residual_cap.checked_mul(u128::from(accumulated.mass)) {
        Some(value) => value,
        None => return Err(capacity(ArithmeticStage::ResidualWitnessCap)),
    };
    if group.residual > residual_cap {
        return Err(Refusal::OutsideProfile(ProfileLimit::ResidualWitnessCap {
            group: group_index,
        }));
    }
    let difference = match accumulated.displacement.checked_sub(group.variance) {
        Some(value) => value,
        None => return Err(capacity(ArithmeticStage::VarianceProduct)),
    };
    let (lower, carry) = wide(difference).mul_word(accumulated.mass);
    if carry != 0 {
        return Err(capacity(ArithmeticStage::VarianceProduct));
    }
    let squared = residual_squared(accumulated.residual)?;
    if matches!(lower.compare(&squared), Ordering::Greater) {
        return Err(Refusal::Invalid(InvalidInput::VarianceUnderestimate {
            group: group_index,
        }));
    }
    let upper = match square(group.residual) {
        Ok(value) => value,
        Err(_) => return Err(capacity(ArithmeticStage::WitnessSquare)),
    };
    if matches!(squared.compare(&upper), Ordering::Greater) {
        return Err(Refusal::Invalid(InvalidInput::ResidualUnderestimate {
            group: group_index,
        }));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
