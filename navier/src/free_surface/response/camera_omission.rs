//! A common affine acquisition of a committed full and masked catalogue.

use super::residual::{arithmetic, parts};
use super::{CatalogueObservation, CatalogueSlopeEnergy};
use crate::free_surface::camera::{AdmittedAffineCamera, DensityCapQ32};
use crate::reference::Register;
use std::cmp::Ordering;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CameraMeanNzOmissionDecision {
    Certified,
    /// The bound does not establish the requested tolerance.
    Unresolved,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CameraMeanNzOmissionRefusal {
    IncompleteCoverage,
    UnrepresentableInstant,
    CameraTime { branch_index: usize },
    ArithmeticCapacity,
}

/// Exact inputs and result for the scalar vertical-normal mean difference bound.
#[derive(Debug)]
#[must_use]
pub struct CameraMeanNzOmission<'a, 'r, 'o> {
    observation: &'a CatalogueObservation<'r, 'o>,
    camera: &'a AdmittedAffineCamera,
    elapsed_q32: u64,
    tolerance_q32: u64,
    decision: CameraMeanNzOmissionDecision,
}

impl<'a, 'r, 'o> CameraMeanNzOmission<'a, 'r, 'o> {
    pub const fn observation(&self) -> &'a CatalogueObservation<'r, 'o> {
        self.observation
    }
    pub const fn camera(&self) -> &'a AdmittedAffineCamera {
        self.camera
    }
    pub const fn elapsed_q32(&self) -> u64 {
        self.elapsed_q32
    }
    pub const fn tolerance_q32(&self) -> u64 {
        self.tolerance_q32
    }
    pub const fn density_cap(&self) -> DensityCapQ32 {
        self.camera.density_cap()
    }
    pub fn omitted_slope_energy(&self) -> CatalogueSlopeEnergy<'_> {
        self.observation.omitted_slope_energy()
    }
    pub const fn decision(&self) -> CameraMeanNzOmissionDecision {
        self.decision
    }
}

impl<'r, 'o> CatalogueObservation<'r, 'o> {
    /// Compare the squared omission bound with a nonnegative Q32 tolerance.
    ///
    /// Both fields use the same committed cell, local instant and affine camera.
    /// Camera times must be measured from this cell's start. The exact binary64
    /// duration times the exact local coordinate must be representable in Q32,
    /// and every positive-weight branch must sample at that offset. Camera
    /// coordinates are turns in the observation's original horizontal period.
    /// Full retention of the declared camera mass is required. The bound uses
    /// the camera's upward density cap and this observation's exact omitted
    /// whole-torus slope energy. It applies to the declared affine hit maps.
    pub fn camera_mean_nz_omission<'a>(
        &'a self,
        camera: &'a AdmittedAffineCamera,
        tolerance_q32: u64,
    ) -> Result<CameraMeanNzOmission<'a, 'r, 'o>, CameraMeanNzOmissionRefusal> {
        decide_omission(self, camera, tolerance_q32)
    }
}

fn decide_omission<'a, 'r, 'o>(
    observation: &'a CatalogueObservation<'r, 'o>,
    camera: &'a AdmittedAffineCamera,
    tolerance_q32: u64,
) -> Result<CameraMeanNzOmission<'a, 'r, 'o>, CameraMeanNzOmissionRefusal> {
    let words = observation.words();
    let elapsed_q32 = camera_instant(camera, words.rows[0][0].duration, words.time.bits())?;
    let energy = observation.omitted_slope_energy();
    let Ok(within_tolerance) = compare_bound(
        camera.density_cap().raw_q32(),
        energy.numerator(),
        energy.denominator().register(),
        tolerance_q32,
    ) else {
        return Err(CameraMeanNzOmissionRefusal::ArithmeticCapacity);
    };
    let decision = if within_tolerance {
        CameraMeanNzOmissionDecision::Certified
    } else {
        CameraMeanNzOmissionDecision::Unresolved
    };
    Ok(CameraMeanNzOmission {
        observation,
        camera,
        elapsed_q32,
        tolerance_q32,
        decision,
    })
}

fn elapsed_q32(duration_bits: u64, theta_bits: u64) -> Option<u64> {
    let duration = parts(duration_bits)?;
    let theta = parts(theta_bits)?;
    if theta.mantissa == 0 {
        return Some(0);
    }
    if duration.negative || theta.negative || duration.mantissa == 0 {
        return None;
    }
    // Each nonzero mantissa is odd. A negative shift necessarily loses bits.
    let shift = duration.exponent + theta.exponent + 32;
    if shift < 0 {
        return None;
    }
    if shift >= 64 {
        return None;
    }
    let mantissa = u128::from(duration.mantissa) * u128::from(theta.mantissa);
    if mantissa > u128::from(u64::MAX >> shift) {
        return None;
    }
    Some((mantissa as u64) << shift)
}

fn camera_instant(
    camera: &AdmittedAffineCamera,
    duration_bits: u64,
    theta_bits: u64,
) -> Result<u64, CameraMeanNzOmissionRefusal> {
    if camera.omitted_mass() != 0 {
        return Err(CameraMeanNzOmissionRefusal::IncompleteCoverage);
    }
    let Some(elapsed) = elapsed_q32(duration_bits, theta_bits) else {
        return Err(CameraMeanNzOmissionRefusal::UnrepresentableInstant);
    };
    let count = camera.branch_count();
    let mut branch_index = 0;
    while branch_index < count {
        let Some(branch) = camera.branch(branch_index) else {
            return Err(CameraMeanNzOmissionRefusal::CameraTime { branch_index });
        };
        if branch.original_weight() != 0 && branch.time_q32() != elapsed {
            return Err(CameraMeanNzOmissionRefusal::CameraTime { branch_index });
        }
        branch_index += 1;
    }
    Ok(elapsed)
}

fn word128(value: u128) -> Register<3> {
    Register::from_limbs([value as u64, (value >> 64) as u64, 0])
}

fn compare_bound(
    density_q32: u128,
    numerator: &Register<96>,
    denominator: &Register<96>,
    tolerance_q32: u64,
) -> Result<bool, arithmetic::Capacity> {
    let tolerance = u128::from(tolerance_q32);
    let square = word128(tolerance * tolerance);
    let density = word128(density_q32);
    // D_raw * N * 2^32 <= tolerance_raw^2 * M. Both sides fit 99 limbs.
    let left: Register<99> = arithmetic::multiply(numerator, &density)?;
    let left = arithmetic::mul_word(&left, 1_u64 << 32)?;
    let right = arithmetic::multiply(denominator, &square)?;
    Ok(!matches!(
        arithmetic::compare(&left, &right),
        Ordering::Greater
    ))
}
