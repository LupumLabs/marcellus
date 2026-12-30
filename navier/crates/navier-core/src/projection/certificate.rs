use alloc::vec::Vec;

use num_bigint::Sign;
use num_rational::BigRational;

use super::FaceGradient;
use crate::{Axis, Face, Grid2};

const MAX_RATIONAL_BITS: u64 = 4096;

/// One traversal of a face indexed in `Grid2::faces` order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GradientWalkStep {
    Forward(usize),
    Reverse(usize),
}

impl GradientWalkStep {
    fn parts(self) -> (usize, bool) {
        match self {
            Self::Forward(index) => (index, true),
            Self::Reverse(index) => (index, false),
        }
    }
}

/// Evidence for a bound in pressure coordinates.
#[derive(Debug, Clone, Copy)]
pub enum GradientDefectWitness<'a> {
    /// One rational pressure per cell, in grid storage order. The gauge is free.
    Potential(&'a [BigRational]),
    /// A nonempty oriented closed walk with at most as many steps as grid faces.
    /// A face may occur more than once.
    Circulation(&'a [GradientWalkStep]),
}

/// The weighted distance from the normalized stored field to exact gradients.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GradientDefectClaim {
    /// The distance is at most the stated tolerance.
    Within,
    /// The distance is strictly greater than the stated tolerance.
    Outside,
}

/// A checked bound scoped to the sampled gradient and the comparison parameters.
#[derive(Debug)]
pub struct CertifiedGradientDefect<'a, 'grid> {
    gradient: &'a FaceGradient<'grid>,
    tolerance: &'a BigRational,
    weights: &'a [f64],
    claim: GradientDefectClaim,
}

impl<'a, 'grid> CertifiedGradientDefect<'a, 'grid> {
    pub fn gradient(&self) -> &'a FaceGradient<'grid> {
        self.gradient
    }

    pub fn tolerance(&self) -> &'a BigRational {
        self.tolerance
    }

    pub fn weights(&self) -> &'a [f64] {
        self.weights
    }

    pub fn claim(&self) -> GradientDefectClaim {
        self.claim
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum GradientDefectError {
    #[error("gradient certificate tolerance must be a nonnegative rational with bounded operands")]
    Tolerance,
    #[error("gradient certificate requires {expected} weights, received {actual}")]
    WeightCount { expected: usize, actual: usize },
    #[error("gradient certificate weight at face {face} must be finite and positive")]
    Weight { face: usize },
    #[error("gradient certificate requires {expected} pressures, received {actual}")]
    PressureCount { expected: usize, actual: usize },
    #[error(
        "gradient certificate pressure at cell {cell} requires a positive denominator and bounded operands"
    )]
    Pressure { cell: usize },
    #[error("pressure witness exceeds the tolerance at face {face}")]
    PressureResidual { face: usize },
    #[error("gradient witness walk requires 1..={maximum} steps, received {actual}")]
    WalkLength { maximum: usize, actual: usize },
    #[error("gradient witness step {step} refers to absent face {face}")]
    WalkFace { step: usize, face: usize },
    #[error("gradient witness step {step} does not start at the previous endpoint")]
    WalkDiscontinuity { step: usize },
    #[error("gradient witness walk does not return to its start")]
    OpenWalk,
    #[error("gradient witness circulation does not prove a strict violation")]
    InsufficientCirculation,
    #[error("gradient witness topology allocation failed")]
    Allocation,
}

impl<'grid> FaceGradient<'grid> {
    /// Check a bound on the minimum, over cell pressures, of the maximum
    /// absolute normalized face residual divided by its weight. An empty face
    /// field has distance zero.
    ///
    /// Each stored face value is divided exactly by the stored inverse spacing of its axis.
    /// Supply one positive finite weight per face in [`Grid2::faces`] order and a
    /// nonnegative rational tolerance. A rejected witness leaves the bound undecided.
    /// Submitted rational numerator and denominator lengths are capped at 4,096 bits.
    /// This certifies the stored gradient prior to velocity subtraction.
    pub fn certify_defect<'a>(
        &'a self,
        tolerance: &'a BigRational,
        weights: &'a [f64],
        witness: GradientDefectWitness<'_>,
    ) -> Result<CertifiedGradientDefect<'a, 'grid>, GradientDefectError> {
        if !bounded(tolerance) || tolerance.numer().sign() == Sign::Minus {
            return Err(GradientDefectError::Tolerance);
        }
        if weights.len() != self.values.len() {
            return Err(GradientDefectError::WeightCount {
                expected: self.values.len(),
                actual: weights.len(),
            });
        }
        for (face, &weight) in weights.iter().enumerate() {
            if !weight.is_finite() || weight <= 0.0 {
                return Err(GradientDefectError::Weight { face });
            }
        }

        let check = Check {
            gradient: self,
            tolerance,
            weights,
            inverse_spacing: self.operator.inverse_spacing.map(|value| value.map(exact)),
        };
        let claim = match witness {
            GradientDefectWitness::Potential(pressure) => {
                check.potential(pressure)?;
                GradientDefectClaim::Within
            }
            GradientDefectWitness::Circulation(walk) => {
                check.circulation(walk)?;
                GradientDefectClaim::Outside
            }
        };
        Ok(CertifiedGradientDefect {
            gradient: self,
            tolerance,
            weights,
            claim,
        })
    }
}

struct Check<'a, 'grid> {
    gradient: &'a FaceGradient<'grid>,
    tolerance: &'a BigRational,
    weights: &'a [f64],
    inverse_spacing: [Option<BigRational>; 2],
}

impl Check<'_, '_> {
    fn normalized(&self, index: usize, axis: Axis) -> BigRational {
        let inverse = self.inverse_spacing[axis.index()]
            .as_ref()
            .expect("a stored face has positive active-axis inverse spacing");
        exact(self.gradient.values[index]) / inverse
    }

    fn potential(&self, pressure: &[BigRational]) -> Result<(), GradientDefectError> {
        let grid = self.gradient.operator.grid();
        if pressure.len() != grid.cells() {
            return Err(GradientDefectError::PressureCount {
                expected: grid.cells(),
                actual: pressure.len(),
            });
        }
        if let Some(cell) = pressure.iter().position(|value| !bounded(value)) {
            return Err(GradientDefectError::Pressure { cell });
        }
        for (index, face) in grid.faces().enumerate() {
            let difference = &pressure[face.head()] - &pressure[face.tail()];
            let residual = self.normalized(index, face.axis()) - difference;
            let allowance = self.tolerance * exact(self.weights[index]);
            if !within(&residual, &allowance) {
                return Err(GradientDefectError::PressureResidual { face: index });
            }
        }
        Ok(())
    }

    fn circulation(&self, walk: &[GradientWalkStep]) -> Result<(), GradientDefectError> {
        let grid = self.gradient.operator.grid();
        let maximum = grid.face_count();
        if !(1..=maximum).contains(&walk.len()) {
            return Err(GradientDefectError::WalkLength {
                maximum,
                actual: walk.len(),
            });
        }
        let faces = resolve_walk(grid, walk)?;

        let mut endpoints = None;
        let mut circulation = BigRational::default();
        let mut total_weight = BigRational::default();
        // The common denominator divides a power of two times the two inverse-spacing
        // significands. The numerator at that denominator grows by at most log2(step count) bits.
        for ((step, face), &traversal) in faces.into_iter().zip(walk) {
            let (index, forward) = traversal.parts();
            let (tail, head) = oriented_endpoints(face, forward);
            let first = match endpoints {
                Some((first, previous)) if previous == tail => first,
                Some(_) => return Err(GradientDefectError::WalkDiscontinuity { step }),
                None => tail,
            };
            endpoints = Some((first, head));
            let value = self.normalized(index, face.axis());
            circulation += if forward { value } else { -value };
            total_weight += exact(self.weights[index]);
        }
        if endpoints.is_some_and(|(first, last)| first != last) {
            return Err(GradientDefectError::OpenWalk);
        }
        let allowance = self.tolerance * total_weight;
        if within(&circulation, &allowance) {
            return Err(GradientDefectError::InsufficientCirculation);
        }
        Ok(())
    }
}

fn resolve_walk(
    grid: &Grid2,
    walk: &[GradientWalkStep],
) -> Result<Vec<(usize, Face)>, GradientDefectError> {
    let mut requests = Vec::new();
    requests
        .try_reserve_exact(walk.len())
        .map_err(|_| GradientDefectError::Allocation)?;
    for (step, &traversal) in walk.iter().enumerate() {
        let (face, _) = traversal.parts();
        if face >= grid.face_count() {
            return Err(GradientDefectError::WalkFace { step, face });
        }
        requests.push((face, step));
    }
    requests.sort_unstable();

    // Resolve repeated indices against one topology traversal, then restore walk order.
    let mut resolved = Vec::new();
    resolved
        .try_reserve_exact(walk.len())
        .map_err(|_| GradientDefectError::Allocation)?;
    let mut topology = grid.faces().enumerate().peekable();
    for (face, step) in requests {
        while topology.next_if(|&(index, _)| index < face).is_some() {}
        let record = topology
            .peek()
            .and_then(|&(index, record)| (index == face).then_some(record))
            .ok_or(GradientDefectError::WalkFace { step, face })?;
        resolved.push((step, record));
    }
    resolved.sort_unstable_by_key(|&(step, _)| step);
    Ok(resolved)
}

fn oriented_endpoints(face: Face, forward: bool) -> (usize, usize) {
    if forward {
        (face.tail(), face.head())
    } else {
        (face.head(), face.tail())
    }
}

fn exact(word: f64) -> BigRational {
    BigRational::from_float(word).expect("admitted finite binary64 word")
}

fn bounded(value: &BigRational) -> bool {
    value.denom().sign() == Sign::Plus
        && value.numer().bits() <= MAX_RATIONAL_BITS
        && value.denom().bits() <= MAX_RATIONAL_BITS
}

fn within(value: &BigRational, allowance: &BigRational) -> bool {
    // The denominators are positive and the allowance is nonnegative. Cross-products
    // avoid comparison by a continued fraction whose depth depends on the operands.
    value.numer().magnitude() * allowance.denom().magnitude()
        <= allowance.numer().magnitude() * value.denom().magnitude()
}
