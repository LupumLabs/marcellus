//! Quantized bridge from [`CoupledHallState`] to the verified integer
//! [`crate::cert::ct_induction::tangent`] replay kernel (`NativeCtReplay.lean`).

use thiserror::Error;

use super::{CoupledHallState, pairing};
use crate::{
    binary64,
    cert::ct_induction::tangent::{NativeCtError, NativeCtTangent, Shape, WorkLedger, evaluate},
    hall_ct::arith::ScaledPairErr,
};

/// Default relative tolerance when verifying that continuous grid spacings match integer
/// `axis_lengths` ratios (`spacing[a] / axis_lengths[a]`).
const DEFAULT_SPACING_RATIO_TOLERANCE: f64 = 1e-12;

/// Validation or quantization failure when binding a [`CoupledHallState`] to `native_ct::evaluate`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[non_exhaustive]
pub enum NativeCtBindError {
    /// A declared integer axis length was zero.
    #[error("native CT axis length on axis {axis} must be nonzero")]
    ZeroAxisLength {
        /// Zero-based axis index (`0 = x`, `1 = y`, `2 = z`).
        axis: usize,
    },
    /// A quantization unit was non-finite or non-positive.
    #[error("native CT quantization unit for {field} must be finite and strictly positive")]
    InvalidUnit {
        /// Name of the invalid quantization unit.
        field: &'static str,
    },
    /// The spacing-ratio tolerance was non-finite or negative.
    #[error("spacing ratio tolerance must be finite and nonnegative")]
    InvalidTolerance,
    /// Auto-quantization target amplitude was non-positive.
    #[error("auto-quantization max amplitude {value} must be strictly positive")]
    InvalidMaxAmplitude {
        /// Invalid requested amplitude.
        value: i16,
    },
    /// Model grid spacing on `axis` did not match the declared `axis_lengths` ratio.
    #[error("model spacing on axis {axis} does not match declared integer axis_lengths ratio")]
    SpacingRatioMismatch {
        /// Axis whose `spacing[axis] / axis_lengths[axis]` diverged from axis 0.
        axis: usize,
    },
    /// A quantized field entry overflowed `i16` or produced a non-finite reconstruction.
    #[error("{field} value at site {site} component {component} exceeds quantized i16 range")]
    ValueOutOfRange {
        /// Name of the out-of-range field.
        field: &'static str,
        /// Site index (`0` for the uniform guide field).
        site: usize,
        /// Component index (`0..3`, or `0` for scalar pressure).
        component: usize,
    },
    /// Underlying Tier-1 `native_ct` shape or evaluation error.
    #[error(transparent)]
    NativeCt(#[from] NativeCtError),
    /// Could not reserve quantized field buffers.
    #[error("failed to allocate quantized native CT buffers")]
    Allocation,
}

/// Validated physical-to-integer quantization parameters for binding a [`CoupledHallState`]
/// to [`crate::cert::ct_induction::tangent::evaluate`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct NativeCtQuantization {
    axis_lengths: [u8; 3],
    velocity_unit: f64,
    flux_unit: f64,
    pressure_unit: f64,
    guide_unit: f64,
    max_relative_spacing_error: f64,
}

impl NativeCtQuantization {
    /// Validate explicit integer `axis_lengths` and strictly positive physical units per integer
    /// count for velocity (m/s), magnetic flux (Wb), pressure (Pa), and guide field (T).
    /// The relative spacing tolerance defaults to `1e-12`.
    pub fn new(
        axis_lengths: [u8; 3],
        velocity_unit: f64,
        flux_unit: f64,
        pressure_unit: f64,
        guide_unit: f64,
    ) -> Result<Self, NativeCtBindError> {
        validate_axis_lengths(axis_lengths)?;
        validate_unit(velocity_unit, "velocity")?;
        validate_unit(flux_unit, "flux")?;
        validate_unit(pressure_unit, "pressure")?;
        validate_unit(guide_unit, "guide")?;
        Ok(Self {
            axis_lengths,
            velocity_unit,
            flux_unit,
            pressure_unit,
            guide_unit,
            max_relative_spacing_error: DEFAULT_SPACING_RATIO_TOLERANCE,
        })
    }

    /// Override the relative tolerance used to check `spacing[a] / axis_lengths[a]` consistency.
    pub fn with_max_relative_spacing_error(
        mut self,
        tolerance: f64,
    ) -> Result<Self, NativeCtBindError> {
        if !(tolerance.is_finite() && tolerance >= 0.0) {
            return Err(NativeCtBindError::InvalidTolerance);
        }
        self.max_relative_spacing_error = tolerance;
        Ok(self)
    }

    /// Derive field quantization units from `state` so every component rounds into
    /// `[-max_amplitude, max_amplitude]`, verifying that `state.model().spacing()` matches
    /// `axis_lengths` within a relative tolerance of `1e-12`.
    pub fn from_state_with_axis_lengths(
        state: &CoupledHallState,
        axis_lengths: [u8; 3],
        max_amplitude: i16,
    ) -> Result<Self, NativeCtBindError> {
        validate_axis_lengths(axis_lengths)?;
        if max_amplitude <= 0 {
            return Err(NativeCtBindError::InvalidMaxAmplitude {
                value: max_amplitude,
            });
        }
        verify_spacing_ratio(
            state.model().spacing(),
            axis_lengths,
            DEFAULT_SPACING_RATIO_TOLERANCE,
        )?;
        let u_max = max_abs_vec3(state.velocity());
        let b_max = max_abs_vec3(state.flux());
        let p_max = max_abs_slice(state.pressure());
        let g_max = max_abs_slice(&state.model().guide());
        let velocity_unit = auto_unit(u_max, max_amplitude, "velocity")?;
        let flux_unit = auto_unit(b_max, max_amplitude, "flux")?;
        let pressure_unit = auto_unit(p_max, max_amplitude, "pressure")?;
        let guide_unit = auto_unit(g_max, max_amplitude, "guide")?;
        Self::new(
            axis_lengths,
            velocity_unit,
            flux_unit,
            pressure_unit,
            guide_unit,
        )
    }

    /// Integer cell axis lengths `[hx, hy, hz]` passed to `native_ct::evaluate`.
    pub const fn axis_lengths(self) -> [u8; 3] {
        self.axis_lengths
    }

    /// Velocity quantization step in m/s per integer count.
    pub const fn velocity_unit(self) -> f64 {
        self.velocity_unit
    }

    /// Magnetic flux quantization step in Wb per integer count.
    pub const fn flux_unit(self) -> f64 {
        self.flux_unit
    }

    /// Cell pressure quantization step in Pa per integer count.
    pub const fn pressure_unit(self) -> f64 {
        self.pressure_unit
    }

    /// Guide magnetic flux density quantization step in T per integer count.
    pub const fn guide_unit(self) -> f64 {
        self.guide_unit
    }

    /// Maximum allowed relative discrepancy in `spacing[a] / axis_lengths[a]`.
    pub const fn max_relative_spacing_error(self) -> f64 {
        self.max_relative_spacing_error
    }
}

/// Result of binding a [`CoupledHallState`] snapshot into the exact integer
/// [`crate::cert::ct_induction::tangent`] checker.
#[derive(Debug)]
pub struct NativeCtTangentBinding {
    shape: Shape,
    quantization: NativeCtQuantization,
    length_unit: f64,
    guide: [i16; 3],
    velocity: Vec<[i16; 3]>,
    flux: Vec<[i16; 3]>,
    pressure: Vec<i16>,
    tangent: NativeCtTangent,
    max_velocity_quant_error: f64,
    max_flux_quant_error: f64,
    max_pressure_quant_error: f64,
    max_guide_quant_error: f64,
}

impl NativeCtTangentBinding {
    /// Checked periodic grid shape passed to `native_ct::evaluate`.
    pub const fn shape(&self) -> Shape {
        self.shape
    }

    /// Quantization units and integer axis lengths used for this binding.
    pub const fn quantization(&self) -> NativeCtQuantization {
        self.quantization
    }

    /// Common physical length scale `spacing[0] / axis_lengths[0]` in m.
    pub const fn length_unit(&self) -> f64 {
        self.length_unit
    }

    /// Quantized uniform guide field `[gx, gy, gz]` in `guide_unit` counts.
    pub const fn guide(&self) -> [i16; 3] {
        self.guide
    }

    /// Quantized face-normal velocities in `velocity_unit` counts (x-fastest).
    pub fn velocity(&self) -> &[[i16; 3]] {
        &self.velocity
    }

    /// Quantized face magnetic fluxes in `flux_unit` counts (x-fastest).
    pub fn flux(&self) -> &[[i16; 3]] {
        &self.flux
    }

    /// Quantized cell pressures in `pressure_unit` counts (x-fastest).
    pub fn pressure(&self) -> &[i16] {
        &self.pressure
    }

    /// Exact integer tangent fields and signed `i128` work ledger from `native_ct::evaluate`.
    pub fn tangent(&self) -> &NativeCtTangent {
        &self.tangent
    }

    /// Exact `i128` work-pairing ledger from `native_ct::evaluate`.
    pub const fn work(&self) -> WorkLedger {
        self.tangent.work
    }

    /// Maximum absolute velocity quantization error `|u - q * velocity_unit|` in m/s.
    pub const fn max_velocity_quant_error(&self) -> f64 {
        self.max_velocity_quant_error
    }

    /// Maximum absolute magnetic flux quantization error `|b - q * flux_unit|` in Wb.
    pub const fn max_flux_quant_error(&self) -> f64 {
        self.max_flux_quant_error
    }

    /// Maximum absolute pressure quantization error `|p - q * pressure_unit|` in Pa.
    pub const fn max_pressure_quant_error(&self) -> f64 {
        self.max_pressure_quant_error
    }

    /// Maximum absolute guide quantization error `|g - q * guide_unit|` in T.
    pub const fn max_guide_quant_error(&self) -> f64 {
        self.max_guide_quant_error
    }

    /// Return `true` iff all five exact `i128` discrete adjoint and dissipation identities
    /// verified in `NativeCtReplay.lean` hold simultaneously on [`Self::work`].
    pub fn is_exact_work_paired(&self) -> bool {
        let w = self.tangent.work;
        pairing::paired(
            (
                w.ideal_edge_work_numerator,
                w.ideal_magnetic_work_numerator,
                w.lorentz_work_numerator,
            ),
            (w.joule_loss_numerator, w.resistive_magnetic_work_numerator),
            (
                w.pressure_divergence_work_numerator,
                w.pressure_force_work_numerator,
            ),
            (w.viscous_loss_numerator, w.viscous_force_work_numerator),
        )
    }
}

impl CoupledHallState {
    /// Quantize `(velocity, flux, pressure, guide)` according to `quantization` and evaluate the
    /// exact integer tangent and `i128` work-pairing ledger via
    /// [`crate::cert::ct_induction::tangent::evaluate`].
    ///
    /// Fails closed if `extents` exceeds `site_limit`, `spacing` does not match
    /// `quantization.axis_lengths()` within tolerance, or any field entry overflows `i16`.
    pub fn bind_native_ct_tangent(
        &self,
        quantization: NativeCtQuantization,
        site_limit: u32,
    ) -> Result<NativeCtTangentBinding, NativeCtBindError> {
        let model = self.model();
        let shape = Shape::new(model.extents(), site_limit)?;
        let length_unit = verify_spacing_ratio(
            model.spacing(),
            quantization.axis_lengths,
            quantization.max_relative_spacing_error,
        )?;
        let sites = shape.site_count();

        let mut guide = [0_i16; 3];
        let mut max_guide_quant_error = 0.0_f64;
        for (a, (&val, slot)) in model.guide().iter().zip(guide.iter_mut()).enumerate() {
            let (q, err) = quantize_i16(val, quantization.guide_unit, "guide", 0, a)?;
            *slot = q;
            max_guide_quant_error = max_guide_quant_error.max(err);
        }

        let mut velocity = Vec::new();
        velocity
            .try_reserve_exact(sites)
            .map_err(|_| NativeCtBindError::Allocation)?;
        let mut max_velocity_quant_error = 0.0_f64;
        for (site, row) in self.velocity().iter().enumerate() {
            let mut q_row = [0_i16; 3];
            for a in 0..3 {
                let (q, err) =
                    quantize_i16(row[a], quantization.velocity_unit, "velocity", site, a)?;
                q_row[a] = q;
                max_velocity_quant_error = max_velocity_quant_error.max(err);
            }
            velocity.push(q_row);
        }

        let mut flux = Vec::new();
        flux.try_reserve_exact(sites)
            .map_err(|_| NativeCtBindError::Allocation)?;
        let mut max_flux_quant_error = 0.0_f64;
        for (site, row) in self.flux().iter().enumerate() {
            let mut q_row = [0_i16; 3];
            for a in 0..3 {
                let (q, err) = quantize_i16(row[a], quantization.flux_unit, "flux", site, a)?;
                q_row[a] = q;
                max_flux_quant_error = max_flux_quant_error.max(err);
            }
            flux.push(q_row);
        }

        let mut pressure = Vec::new();
        pressure
            .try_reserve_exact(sites)
            .map_err(|_| NativeCtBindError::Allocation)?;
        let mut max_pressure_quant_error = 0.0_f64;
        for (site, &val) in self.pressure().iter().enumerate() {
            let (q, err) = quantize_i16(val, quantization.pressure_unit, "pressure", site, 0)?;
            pressure.push(q);
            max_pressure_quant_error = max_pressure_quant_error.max(err);
        }

        let tangent = evaluate(
            shape,
            quantization.axis_lengths,
            &velocity,
            &flux,
            &pressure,
            guide,
        )?;
        Ok(NativeCtTangentBinding {
            shape,
            quantization,
            length_unit,
            guide,
            velocity,
            flux,
            pressure,
            tangent,
            max_velocity_quant_error,
            max_flux_quant_error,
            max_pressure_quant_error,
            max_guide_quant_error,
        })
    }
}

fn validate_axis_lengths(axis_lengths: [u8; 3]) -> Result<(), NativeCtBindError> {
    if let Some(axis) = axis_lengths.iter().position(|&h| h == 0) {
        return Err(NativeCtBindError::ZeroAxisLength { axis });
    }
    Ok(())
}

fn validate_unit(unit: f64, field: &'static str) -> Result<(), NativeCtBindError> {
    if !(unit.is_finite() && unit > 0.0) {
        return Err(NativeCtBindError::InvalidUnit { field });
    }
    Ok(())
}

fn verify_spacing_ratio(
    spacing: [f64; 3],
    axis_lengths: [u8; 3],
    max_rel_err: f64,
) -> Result<f64, NativeCtBindError> {
    let base = spacing[0] / f64::from(axis_lengths[0]);
    if !(base.is_finite() && base > 0.0) {
        return Err(NativeCtBindError::SpacingRatioMismatch { axis: 0 });
    }
    let s0 = ScaledPairErr::from_f64(spacing[0]);
    let h0 = ScaledPairErr::from_f64(f64::from(axis_lengths[0]));
    let tol = ScaledPairErr::from_f64(max_rel_err);
    let one = ScaledPairErr::from_f64(1.0);
    for axis in 1..3 {
        let ratio = spacing[axis] / f64::from(axis_lengths[axis]);
        if !(ratio.is_finite() && ratio > 0.0) {
            return Err(NativeCtBindError::SpacingRatioMismatch { axis });
        }
        // Exact cleared-denominator cross-products `p0 = s0 * h_a`, `pa = s_a * h0` (each <= 61
        // bits, zero error) so distinct spacings whose binary64 quotients round identically are
        // still distinguished at `max_rel_err == 0`.
        let ha = ScaledPairErr::from_f64(f64::from(axis_lengths[axis]));
        let sa = ScaledPairErr::from_f64(spacing[axis]);
        let p0 = s0.mul_exact(ha);
        let pa = sa.mul_exact(h0);
        let diff = ScaledPairErr::sum_slice(&[pa, p0.neg()]);
        if diff.hi.m == 0.0 && diff.lo.m == 0.0 {
            continue;
        }
        if max_rel_err == 0.0 {
            return Err(NativeCtBindError::SpacingRatioMismatch { axis });
        }
        let (p_max, p_min) = if diff.hi.m < 0.0 { (p0, pa) } else { (pa, p0) };
        // Exact sign of `p_max * tol + p_min - p_max` directly from uncompressed cross-products.
        let margin = ScaledPairErr::dot_exact(&[(p_max, tol), (p_min, one), (p_max.neg(), one)]);
        if margin.hi.m < 0.0 {
            return Err(NativeCtBindError::SpacingRatioMismatch { axis });
        }
    }
    Ok(base)
}

fn max_abs_vec3(rows: &[[f64; 3]]) -> f64 {
    rows.iter()
        .flat_map(|row| row.iter())
        .fold(
            0.0_f64,
            |acc, &v| if v.is_nan() { v } else { acc.max(v.abs()) },
        )
}

fn max_abs_slice(vals: &[f64]) -> f64 {
    vals.iter().fold(
        0.0_f64,
        |acc, &v| if v.is_nan() { v } else { acc.max(v.abs()) },
    )
}

fn auto_unit(
    max_abs: f64,
    max_amplitude: i16,
    field: &'static str,
) -> Result<f64, NativeCtBindError> {
    if !max_abs.is_finite() {
        return Err(NativeCtBindError::InvalidUnit { field });
    }
    if max_abs == 0.0 {
        return Ok(1.0);
    }
    let limit = f64::from(max_amplitude);
    let mut unit = max_abs / limit;
    if !unit.is_finite() || unit == 0.0 {
        unit = f64::from_bits(1);
    }
    // Step down if `max_amplitude * unit` rounded above `f64::MAX`, ensuring finite
    // reconstruction for every quantized count up to `max_amplitude`.
    while !(limit * unit).is_finite() {
        let prev = unit.next_down();
        if !(prev.is_finite() && prev > 0.0) {
            return Err(NativeCtBindError::InvalidUnit { field });
        }
        unit = prev;
    }
    // Verify that `max_abs` itself rounds into `[-max_amplitude, max_amplitude]` with finite
    // reconstruction; if `unit` was slightly too small, step up while keeping `limit * unit` finite.
    for _ in 0..8 {
        if let Ok((q, _)) = quantize_i16(max_abs, unit, field, 0, 0)
            && q <= max_amplitude
            && (limit * unit).is_finite()
        {
            return Ok(unit);
        }
        let next = unit.next_up();
        if !(next.is_finite() && (limit * next).is_finite()) {
            break;
        }
        unit = next;
    }
    Err(NativeCtBindError::InvalidUnit { field })
}

fn quantize_i16(
    value: f64,
    unit: f64,
    field: &'static str,
    site: usize,
    component: usize,
) -> Result<(i16, f64), NativeCtBindError> {
    let error = NativeCtBindError::ValueOutOfRange {
        field,
        site,
        component,
    };
    if !value.is_finite() {
        return Err(error);
    }
    let (m, s) = binary64::split(value);
    let (u, scale) = binary64::split(unit);
    let (q, bits) = pairing::quantize_bits(m, s, u, scale).ok_or(error)?;
    if !(f64::from(q) * unit).is_finite() {
        return Err(error);
    }
    Ok((q, f64::from_bits(bits)))
}

#[cfg(test)]
#[allow(clippy::disallowed_methods)]
mod tests {
    use std::{f64::consts::PI, sync::Arc};

    use super::*;
    use crate::{
        hall_ct::{
            HallCtBudget, HallCtGridLimits, HallCtStage,
            arith::ScaledPairErr,
            coupled::{
                CoupledHallLimits, CoupledHallModel, CoupledHallSpec, CoupledHallWorkspace,
                operators::{lorentz_load_doubled_scaled, motional_voltage_doubled_scaled},
            },
            operator::{backward_curl_weighted_scaled, forward_curl_exact},
        },
        portable::sin_cos_turns,
    };

    #[allow(clippy::too_many_arguments)]
    fn uniform_model(
        extents: [usize; 3],
        spacing: [f64; 3],
        guide: [f64; 3],
        density: f64,
        permeability: f64,
        kinematic_viscosity: f64,
        hall_coefficient: f64,
        resistivity: f64,
    ) -> Arc<CoupledHallModel> {
        let limits = HallCtGridLimits { max_sites: 65_536 };
        CoupledHallSpec::uniform(
            extents,
            spacing,
            guide,
            density,
            permeability,
            kinematic_viscosity,
            hall_coefficient,
            resistivity,
            limits,
        )
        .unwrap()
        .build(limits)
        .unwrap()
    }

    fn default_limits() -> CoupledHallLimits {
        CoupledHallLimits {
            max_iterations: std::num::NonZeroU32::new(64).unwrap(),
            velocity_residual: 1e-12,
            magnetic_residual: 1e-12,
            velocity_divergence: 1e-12,
            magnetic_divergence: 1e-12,
            energy_balance: 1e-12,
            relaxation: 1.0,
        }
    }

    #[test]
    fn interior_double_rounding_uses_the_original_binary64_operands() {
        assert_eq!((0.75 / 0.1_f64).round_ties_even(), 8.0);
        for (value, expected) in [(0.75, 7), (-0.75, -7)] {
            let (q, error) = quantize_i16(value, 0.1, "velocity", 0, 0).unwrap();
            assert_eq!(q, expected);
            assert!(error > 0.049 && error < 0.05);
        }
    }

    #[test]
    fn nearest_count_must_reconstruct_to_a_finite_value() {
        let unit = f64::from_bits(2046_u64 << 52);
        for (value, count) in [(f64::MAX, 2), (-f64::MAX, -2)] {
            assert_eq!(
                quantize_i16(value, unit.next_down(), "flux", 7, 1),
                Ok((count, 0.0))
            );
            assert_eq!(
                quantize_i16(value, unit, "flux", 7, 1),
                Err(NativeCtBindError::ValueOutOfRange {
                    field: "flux",
                    site: 7,
                    component: 1,
                })
            );
        }
    }

    fn check_exact(value: f64, unit: f64) {
        use num_rational::BigRational as Q;

        let x = Q::from_float(value).unwrap();
        let u = Q::from_float(unit).unwrap();
        let ratio = &x / &u;
        let rounded = ratio.round();
        let twice = (&ratio - &rounded) * Q::from_float(2.0).unwrap();
        // BigRational rounds a tie away from zero. Move an odd tie back to even.
        let nearest = if twice.is_integer() && rounded.to_integer().bit(0) {
            (&rounded + twice).to_integer()
        } else {
            rounded.to_integer()
        };
        let expected = i16::try_from(nearest)
            .ok()
            .filter(|&q| (f64::from(q) * unit).is_finite());
        let actual = quantize_i16(value, unit, "flux", 7, 1);
        if let Some(q) = expected {
            let (count, error) = actual.unwrap();
            assert_eq!(count, q);
            let delta = x - u * Q::from_integer(q.into());
            assert_eq!(Q::from_float(error).unwrap(), delta.clone().max(-delta));
            assert!(!error.is_sign_negative());
        } else {
            assert_eq!(
                actual,
                Err(NativeCtBindError::ValueOutOfRange {
                    field: "flux",
                    site: 7,
                    component: 1
                })
            );
        }
    }

    #[test]
    fn exponent_gaps_cover_the_negative_only_last_count_and_exact_tiny_residuals() {
        for shift in [0, 1, 1006, 2029] {
            let unit = f64::from_bits(((shift + 2) << 52) - 1);
            let value = f64::from_bits((shift + 17) << 52);
            assert_eq!(
                quantize_i16(-value, unit, "flux", 7, 1).unwrap().0,
                i16::MIN
            );
            assert!(quantize_i16(value, unit, "flux", 7, 1).is_err());
            for x in [value, -value, value.next_up(), -value.next_down()] {
                check_exact(x, unit);
            }
        }
        for value in [
            -0.0,
            f64::from_bits(1),
            f64::MIN_POSITIVE.next_down(),
            f64::MAX,
        ] {
            for unit in [f64::from_bits(1), f64::MIN_POSITIVE, 1.0, f64::MAX] {
                check_exact(value, unit);
                check_exact(-value, unit);
            }
        }
    }

    proptest::proptest! {
        #[test]
        fn signed_word_pairs_match_exact_rational_rounding(
            x in 0..=f64::MAX.to_bits(),
            u in 1..=f64::MAX.to_bits(),
            gap in -2_i64..=17,
            negative in proptest::bool::ANY,
        ) {
            let unit = f64::from_bits(u);
            let near_exp = ((u >> 52) as i64 + gap).clamp(0, 2046) as u64;
            let near = (near_exp << 52) | (x & ((1 << 52) - 1));
            for bits in [x, near] {
                check_exact(f64::from_bits(bits | (u64::from(negative) << 63)), unit);
            }
        }

        #[test]
        fn rounding_near_interior_ties_matches_fused_residual(
            lower in i16::MIN..i16::MAX,
            bits in (223_u64 << 52)..(1823_u64 << 52),
        ) {
            // The exponent range keeps even the product's low bits normal.
            let unit = f64::from_bits(bits);
            let half = f64::from(lower) + 0.5;
            let center = half * unit;
            for value in [center.next_down(), center, center.next_up()] {
                let side = (-half).mul_add(unit, value);
                let up = side > 0.0 || (side == 0.0 && lower & 1 != 0);
                let expected = lower + i16::from(up);
                let (q, error) = quantize_i16(value, unit, "velocity", 0, 0).unwrap();
                proptest::prop_assert_eq!(q, expected);
                proptest::prop_assert_eq!(error, (-f64::from(q)).mul_add(unit, value).abs());
            }
        }
    }

    #[test]
    fn quantized_coupled_state_matches_native_ct_tangent_and_work_pairing() {
        // Anisotropic [4, 3, 2] grid with exact integer spacing ratios [2, 3, 5] * 0.25.
        let l = 0.25;
        let axis_lengths = [2u8, 3, 5];
        let spacing = [2.0 * l, 3.0 * l, 5.0 * l];
        let guide = [0.5, -0.75, 1.0];
        let model = uniform_model([4, 3, 2], spacing, guide, 1.0, 1.0, 0.02, 0.0, 0.01);
        let sites = model.site_count();

        // Construct exact dyadic solenoidal velocity and flux fields (constant along their own
        // axis so discrete div(A u) == 0 and div(b) == 0 identically).
        let u_unit = 0.125;
        let b_unit = 0.25;
        let g_unit = 0.25;
        let mut u = vec![[0.0; 3]; sites];
        let mut b = vec![[0.0; 3]; sites];
        for site in 0..sites {
            let [x, y, z] = model.induction().coordinates(site).unwrap();
            let ux = ((y as i32) - 1 + 2 * (z as i32)) as f64 * u_unit;
            let uy = ((x as i32) - 2 - (z as i32)) as f64 * u_unit;
            let uz = ((x as i32) - (y as i32)) as f64 * u_unit;
            u[site] = [ux, uy, uz];
            let bx = (2 * (y as i32) - (z as i32)) as f64 * b_unit;
            let by = ((x as i32) + (z as i32) - 1) as f64 * b_unit;
            let bz = ((y as i32) - (x as i32)) as f64 * b_unit;
            b[site] = [bx, by, bz];
        }

        let mut state = CoupledHallState::new(Arc::clone(&model), u, b, 0.0, 1e-12, 1e-12).unwrap();
        let exact_q = NativeCtQuantization::new(axis_lengths, u_unit, b_unit, 1.0, g_unit).unwrap();
        let binding = state.bind_native_ct_tangent(exact_q, sites as u32).unwrap();
        assert!(binding.is_exact_work_paired());
        assert_eq!(binding.length_unit(), l);
        assert_eq!(binding.max_velocity_quant_error(), 0.0);
        assert_eq!(binding.max_flux_quant_error(), 0.0);
        assert_eq!(binding.max_pressure_quant_error(), 0.0);
        assert_eq!(binding.max_guide_quant_error(), 0.0);

        // Verify exact operator parity against continuous `coupled::operators` on every site.
        let u_scaled: Vec<[ScaledPairErr; 3]> = state
            .velocity()
            .iter()
            .map(|r| r.map(ScaledPairErr::from_f64))
            .collect();
        let b_scaled: Vec<[ScaledPairErr; 3]> = state
            .flux()
            .iter()
            .map(|r| r.map(ScaledPairErr::from_f64))
            .collect();
        let mut cur = vec![[ScaledPairErr::ZERO; 3]; sites];
        let mut mot = vec![[ScaledPairErr::ZERO; 3]; sites];
        let mut ideal = vec![[ScaledPairErr::ZERO; 3]; sites];
        let mut lor = vec![[ScaledPairErr::ZERO; 3]; sites];
        let mut op_budget = HallCtBudget::new(100_000);
        backward_curl_weighted_scaled(model.induction(), &b_scaled, &mut cur);
        motional_voltage_doubled_scaled(&model, &u_scaled, &mut mot);
        forward_curl_exact(model.induction(), &mot, &mut ideal);
        lorentz_load_doubled_scaled(&model, &cur, &b_scaled, &mut lor, &mut op_budget).unwrap();

        let cur_scale = l * l * b_unit;
        let ideal_scale = l * g_unit * u_unit;
        let lor_scale = l * l * l * g_unit * b_unit;
        for site in 0..sites {
            for a in 0..3 {
                let c_cont = cur[site][a].to_f64_checked(HallCtStage::Operator).unwrap();
                let c_int = (binding.tangent().current_numerators[site][a] as f64) * cur_scale;
                assert!(
                    (c_cont - c_int).abs() <= 1e-12 * c_int.abs().max(1.0),
                    "current mismatch at site {site} comp {a}: {c_cont} vs {c_int}"
                );
                let i_cont = ideal[site][a]
                    .to_f64_checked(HallCtStage::Operator)
                    .unwrap();
                let i_int = (binding.tangent().ideal_rate_numerators[site][a] as f64) * ideal_scale;
                assert!(
                    (i_cont - i_int).abs() <= 1e-12 * i_int.abs().max(1.0),
                    "ideal rate mismatch at site {site} comp {a}: {i_cont} vs {i_int}"
                );
                let l_cont = lor[site][a].to_f64_checked(HallCtStage::Operator).unwrap();
                let l_int = (binding.tangent().lorentz_numerators[site][a] as f64) * lor_scale;
                assert!(
                    (l_cont - l_int).abs() <= 1e-12 * l_int.abs().max(1.0),
                    "lorentz mismatch at site {site} comp {a}: {l_cont} vs {l_int}"
                );
            }
        }

        // Advance one coupled step so pressure becomes nonzero, then bind via auto-quantization.
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(2_000_000);
        state
            .advance(0.05, default_limits(), &mut ws, &mut budget)
            .unwrap();
        let auto_q =
            NativeCtQuantization::from_state_with_axis_lengths(&state, axis_lengths, 2048).unwrap();
        let auto_bind = state.bind_native_ct_tangent(auto_q, sites as u32).unwrap();
        assert!(auto_bind.is_exact_work_paired());
        assert!(
            auto_bind.pressure().iter().any(|&p| p != 0),
            "post-step quantized pressure must retain nonzero cells"
        );
        assert_ne!(auto_bind.work().ideal_edge_work_numerator, 0);
        assert!(auto_bind.work().joule_loss_numerator > 0);
        assert!(auto_bind.work().viscous_loss_numerator > 0);
        assert!(auto_bind.max_velocity_quant_error() <= 0.5 * auto_q.velocity_unit() + 1e-15);
        assert!(auto_bind.max_flux_quant_error() <= 0.5 * auto_q.flux_unit() + 1e-15);
        assert!(auto_bind.max_pressure_quant_error() <= 0.5 * auto_q.pressure_unit() + 1e-15);
        assert!(auto_bind.max_guide_quant_error() <= 0.5 * auto_q.guide_unit() + 1e-15);
    }

    #[test]
    fn binder_rejects_invalid_units_spacing_mismatch_overflow_and_site_limit() {
        assert_eq!(
            NativeCtQuantization::new([0, 1, 1], 1.0, 1.0, 1.0, 1.0),
            Err(NativeCtBindError::ZeroAxisLength { axis: 0 })
        );
        assert_eq!(
            NativeCtQuantization::new([1, 1, 1], 0.0, 1.0, 1.0, 1.0),
            Err(NativeCtBindError::InvalidUnit { field: "velocity" })
        );
        assert_eq!(
            NativeCtQuantization::new([1, 1, 1], 1.0, f64::NAN, 1.0, 1.0),
            Err(NativeCtBindError::InvalidUnit { field: "flux" })
        );
        assert_eq!(
            NativeCtQuantization::new([1, 1, 1], 1.0, 1.0, -1.0, 1.0),
            Err(NativeCtBindError::InvalidUnit { field: "pressure" })
        );
        assert_eq!(
            NativeCtQuantization::new([1, 1, 1], 1.0, 1.0, 1.0, f64::INFINITY),
            Err(NativeCtBindError::InvalidUnit { field: "guide" })
        );
        let q_ok = NativeCtQuantization::new([1, 1, 1], 1.0, 1.0, 1.0, 1.0).unwrap();
        assert_eq!(
            q_ok.with_max_relative_spacing_error(-1e-6),
            Err(NativeCtBindError::InvalidTolerance)
        );
        assert_eq!(
            q_ok.with_max_relative_spacing_error(f64::NAN),
            Err(NativeCtBindError::InvalidTolerance)
        );

        let model = uniform_model(
            [2, 2, 1],
            [1.0, 2.0, 1.0],
            [0.0, 0.0, 1.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let state = CoupledHallState::new(
            Arc::clone(&model),
            vec![[0.0, 0.0, 1.0]; 4],
            vec![[0.0; 3]; 4],
            0.0,
            1e-12,
            1e-12,
        )
        .unwrap();

        assert_eq!(
            NativeCtQuantization::from_state_with_axis_lengths(&state, [1, 2, 1], 0),
            Err(NativeCtBindError::InvalidMaxAmplitude { value: 0 })
        );
        assert_eq!(
            state.bind_native_ct_tangent(q_ok, 4).unwrap_err(),
            NativeCtBindError::SpacingRatioMismatch { axis: 1 }
        );
        let q_ratio = NativeCtQuantization::new([1, 2, 1], 1.0, 1.0, 1.0, 1.0).unwrap();
        assert!(matches!(
            state.bind_native_ct_tangent(q_ratio, 3),
            Err(NativeCtBindError::NativeCt(NativeCtError::SiteLimit {
                count: 4,
                limit: 3
            }))
        ));
        let q_tiny = NativeCtQuantization::new([1, 2, 1], 1e-6, 1.0, 1.0, 1.0).unwrap();
        assert_eq!(
            state.bind_native_ct_tangent(q_tiny, 4).unwrap_err(),
            NativeCtBindError::ValueOutOfRange {
                field: "velocity",
                site: 0,
                component: 2,
            }
        );

        // 1. Zero-tolerance spacing check rejects distinct binary64 spacings whose quotients
        //    by `axis_lengths = [3, 3, 3]` round identically to 0.5000000000000001.
        let m_sp = uniform_model(
            [1, 1, 1],
            [1.5000000000000002, 1.5000000000000004, 1.5000000000000002],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let s_sp = CoupledHallState::new(
            Arc::clone(&m_sp),
            vec![[0.0; 3]],
            vec![[0.0; 3]],
            0.0,
            1e-12,
            1e-12,
        )
        .unwrap();
        let q_exact_sp = NativeCtQuantization::new([3, 3, 3], 1.0, 1.0, 1.0, 1.0)
            .unwrap()
            .with_max_relative_spacing_error(0.0)
            .unwrap();
        assert_eq!(
            s_sp.bind_native_ct_tangent(q_exact_sp, 1).unwrap_err(),
            NativeCtBindError::SpacingRatioMismatch { axis: 1 }
        );

        // 2. Exact half-integer boundaries on both signed ends of `i16`:
        //    `-3276.8500000000004 / 0.1_f64` is strictly below `-32768.5` even though binary64
        //    division rounds to `-32768.5`, so it must be rejected; exact ties at `-32768.5`
        //    (even) admit `-32768`, while `32767.5` (odd, ties to `32768`) is rejected.
        assert_eq!(
            quantize_i16(-3276.8500000000004, 0.1, "velocity", 0, 0),
            Err(NativeCtBindError::ValueOutOfRange {
                field: "velocity",
                site: 0,
                component: 0,
            })
        );
        assert_eq!(
            quantize_i16(-32768.5 * 0.125, 0.125, "velocity", 0, 0),
            Ok((i16::MIN, 0.0625))
        );
        assert_eq!(
            quantize_i16(32767.5 * 0.125, 0.125, "velocity", 0, 0),
            Err(NativeCtBindError::ValueOutOfRange {
                field: "velocity",
                site: 0,
                component: 0,
            })
        );
        assert_eq!(
            quantize_i16(32767.25 * 0.125, 0.125, "velocity", 0, 0),
            Ok((i16::MAX, 0.03125))
        );

        // 3. Exact quantization error reporting: `1.0` with `unit = 0.1_f64` has exact residual
        //    `|1.0 - 10 * 0.1_f64| = 2^-54 > 0` instead of falsely reporting `0.0`.
        let (q_ten, err_ten) = quantize_i16(1.0, 0.1, "velocity", 0, 0).unwrap();
        assert_eq!(q_ten, 10);
        assert_eq!(err_ten, 2.0_f64.powi(-54));

        // 4. Extreme finite value `f64::MAX` with `max_amplitude = 3` derives a unit whose
        //    reconstruction `3 * unit` stays finite and binds cleanly without `ValueOutOfRange`.
        let m_max = uniform_model([1, 1, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let s_max = CoupledHallState::new(
            Arc::clone(&m_max),
            vec![[f64::MAX, 0.0, 0.0]],
            vec![[0.0; 3]],
            0.0,
            1e-12,
            1e-12,
        )
        .unwrap();
        let q_max =
            NativeCtQuantization::from_state_with_axis_lengths(&s_max, [1, 1, 1], 3).unwrap();
        let bind_max = s_max.bind_native_ct_tangent(q_max, 1).unwrap();
        assert_eq!(bind_max.velocity()[0][0], 3);
        assert!(bind_max.is_exact_work_paired());

        // 5. Uncompressed spacing margin boundary: with spacing [1.0625, 2.3592239273284576e-17,
        //    1.0625], axis_lengths [5, 1, 5], and tol = 1.0_f64.next_down(), exact margin is
        //    -2^-108 < 0 and must be rejected rather than dropped by difference compression.
        let m_tol = uniform_model(
            [1, 1, 1],
            [1.0625, 2.359_223_927_328_457_6e-17, 1.0625],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let s_tol = CoupledHallState::new(
            Arc::clone(&m_tol),
            vec![[0.0; 3]],
            vec![[0.0; 3]],
            0.0,
            1e-12,
            1e-12,
        )
        .unwrap();
        let q_tol = NativeCtQuantization::new([5, 1, 5], 1.0, 1.0, 1.0, 1.0)
            .unwrap()
            .with_max_relative_spacing_error(1.0_f64.next_down())
            .unwrap();
        assert_eq!(
            s_tol.bind_native_ct_tangent(q_tol, 1).unwrap_err(),
            NativeCtBindError::SpacingRatioMismatch { axis: 1 }
        );

        // 6. Subnormal auto-quantization preserves representable subnormal values instead of
        //    clamping the unit up to `f64::MIN_POSITIVE` and erasing the field.
        let s_sub = CoupledHallState::new(
            Arc::clone(&m_max),
            vec![[f64::from_bits(1024), 0.0, 0.0]],
            vec![[0.0; 3]],
            0.0,
            1e-12,
            1e-12,
        )
        .unwrap();
        let q_sub =
            NativeCtQuantization::from_state_with_axis_lengths(&s_sub, [1, 1, 1], 2048).unwrap();
        assert_eq!(q_sub.velocity_unit(), f64::from_bits(1));
        let bind_sub = s_sub.bind_native_ct_tangent(q_sub, 1).unwrap();
        assert_eq!(bind_sub.velocity()[0][0], 1024);
        assert_eq!(bind_sub.max_velocity_quant_error(), 0.0);
        assert!(bind_sub.is_exact_work_paired());
    }

    struct Eigenmode {
        u0: Vec<[f64; 3]>,
        u0_quad: Vec<[f64; 3]>,
        b0: Vec<[f64; 3]>,
        omega: f64,
    }

    /// Build an exact discrete transverse circularly polarized eigenmode of the linearized
    /// fixed-guide Hall-Alfven operator on a periodic grid, returning in-phase/quadrature fields
    /// and discrete angular frequency.
    fn hall_alfven_eigenmode(
        model: &CoupledHallModel,
        q_idx: [usize; 3],
        branch_sign: f64,
        amp: f64,
    ) -> Eigenmode {
        let extents = model.extents();
        let h = model.spacing();
        let sites = model.site_count();
        let guide = model.guide();
        let rho = model.density();
        let mu = model.permeability();
        let d_h = model.induction().hall_coefficient()[0];
        let v_cell = h[0] * h[1] * h[2];
        let sqrt_mu_rho = (mu * rho).sqrt();

        let mut phase_re = [0.0_f64; 3];
        let mut phase_im = [0.0_f64; 3];
        let mut k = [0.0_f64; 3];
        for a in 0..3 {
            let (s, c) = sin_cos_turns((q_idx[a] as f64) / (2.0 * (extents[a] as f64)));
            phase_re[a] = c;
            phase_im[a] = s;
            k[a] = 2.0 * s / h[a];
        }
        let k_len = (k[0] * k[0] + k[1] * k[1] + k[2] * k[2]).sqrt();
        let n_hat = [k[0] / k_len, k[1] / k_len, k[2] / k_len];

        // Orthonormal basis (e1, e2, n_hat) with e1 x e2 = n_hat.
        let ref_vec = if n_hat[0].abs() < 0.8 {
            [1.0, 0.0, 0.0]
        } else {
            [0.0, 1.0, 0.0]
        };
        let cross = |u: [f64; 3], v: [f64; 3]| -> [f64; 3] {
            [
                u[1] * v[2] - u[2] * v[1],
                u[2] * v[0] - u[0] * v[2],
                u[0] * v[1] - u[1] * v[0],
            ]
        };
        let e1_raw = cross(n_hat, ref_vec);
        let e1_len = (e1_raw[0] * e1_raw[0] + e1_raw[1] * e1_raw[1] + e1_raw[2] * e1_raw[2]).sqrt();
        let e1 = [e1_raw[0] / e1_len, e1_raw[1] / e1_len, e1_raw[2] / e1_len];
        let e2 = cross(n_hat, e1);

        // Discrete Alfven and Hall frequencies on the staggered MAC stencil.
        let k_dot_g_cos = (0..3).map(|a| guide[a] * phase_re[a] * k[a]).sum::<f64>();
        let cos_prod = phase_re[0] * phase_re[1] * phase_re[2];
        let omega_a = k_dot_g_cos / sqrt_mu_rho;
        let omega_h = d_h * k_len * k_dot_g_cos * cos_prod;

        // Eigenvalue of circular mode `(e1 + i * s * e2)` satisfies
        // `omega^2 - (s * omega_h) * omega - omega_a^2 = 0`.
        let disc = (omega_h * omega_h + 4.0 * omega_a * omega_a).sqrt();
        let omega = 0.5 * (branch_sign * omega_h + disc);
        // Velocity-to-magnetic ratio `w_u / w_b = -omega_a / omega` in energy-normalized variables.
        let u_over_b = -omega_a / omega;

        let mut u0 = vec![[0.0; 3]; sites];
        let mut u0_quad = vec![[0.0; 3]; sites];
        let mut b0 = vec![[0.0; 3]; sites];
        for site in 0..sites {
            let coords = model.induction().coordinates(site).unwrap();
            let base_turns: f64 = (0..3)
                .map(|a| (q_idx[a] as f64) * (coords[a] as f64) / (extents[a] as f64))
                .sum();
            for a in 0..3 {
                // Face `a` sits shifted by `-0.5 * q_a / n_a` turns relative to cell center.
                let face_turns = base_turns - 0.5 * (q_idx[a] as f64) / (extents[a] as f64);
                let (sin_p, cos_p) = sin_cos_turns(face_turns);
                let mode_val = e1[a] * cos_p - branch_sign * e2[a] * sin_p;
                let quad_val = -e1[a] * sin_p - branch_sign * e2[a] * cos_p;
                let area_a = v_cell / h[a];
                let b_mean_a = guide[a] * area_a;
                b0[site][a] = b_mean_a + amp * area_a * mode_val;
                u0[site][a] = (amp / sqrt_mu_rho) * u_over_b * mode_val;
                u0_quad[site][a] = (amp / sqrt_mu_rho) * u_over_b * quad_val;
            }
        }
        Eigenmode {
            u0,
            u0_quad,
            b0,
            omega,
        }
    }

    #[test]
    fn analytic_oblique_alfven_whistler_and_ion_cyclotron_dispersion_parity() {
        // Sweep parallel (1,0,0), 2D oblique (1,1,0), and 3D oblique (1,1,1) wavevectors across
        // Hall-free Alfven (`d_h = 0`) and Hall-active whistler (`+1`) / ion-cyclotron (`-1`)
        // branches, checking exact midpoint phase rotation `2 * atan(omega_disc * dt / 2)` and
        // energy conservation.
        struct DispersionCase {
            extents: [usize; 3],
            q_idx: [usize; 3],
            guide: [f64; 3],
            hall: f64,
            branch: f64,
        }
        let cases = [
            DispersionCase {
                extents: [8, 1, 1],
                q_idx: [1, 0, 0],
                guide: [1.2, 0.0, 0.0],
                hall: 0.0,
                branch: 1.0,
            },
            DispersionCase {
                extents: [8, 8, 1],
                q_idx: [1, 1, 0],
                guide: [1.0, 0.5, 0.0],
                hall: 0.0,
                branch: 1.0,
            },
            DispersionCase {
                extents: [8, 8, 1],
                q_idx: [1, 1, 0],
                guide: [1.0, 0.4, 0.3],
                hall: 0.35,
                branch: 1.0,
            },
            DispersionCase {
                extents: [8, 8, 1],
                q_idx: [1, 1, 0],
                guide: [1.0, 0.4, 0.3],
                hall: 0.35,
                branch: -1.0,
            },
            DispersionCase {
                extents: [4, 4, 4],
                q_idx: [1, 1, 1],
                guide: [0.8, 0.5, 0.3],
                hall: 0.25,
                branch: 1.0,
            },
            DispersionCase {
                extents: [4, 4, 4],
                q_idx: [1, 1, 1],
                guide: [0.8, 0.5, 0.3],
                hall: 0.25,
                branch: -1.0,
            },
        ];
        for DispersionCase {
            extents,
            q_idx,
            guide,
            hall,
            branch,
        } in cases
        {
            let h = [0.5, 0.625, 0.75];
            let model = uniform_model(extents, h, guide, 1.25, 0.8, 0.0, hall, 0.0);
            let Eigenmode {
                u0,
                u0_quad,
                b0,
                omega: omega_disc,
            } = hall_alfven_eigenmode(&model, q_idx, branch, 1e-4);
            assert!(omega_disc > 0.0);

            let mut state = CoupledHallState::new(
                Arc::clone(&model),
                u0.clone(),
                b0.clone(),
                0.0,
                1e-11,
                1e-11,
            )
            .unwrap();
            let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
            let mut budget = HallCtBudget::new(5_000_000);
            let e0 = state.kinetic_energy().unwrap() + state.magnetic_energy().unwrap();
            let dt = 0.05;
            let n_steps = 4;
            for _ in 0..n_steps {
                state
                    .advance(dt, default_limits(), &mut ws, &mut budget)
                    .unwrap();
            }
            let e1 = state.kinetic_energy().unwrap() + state.magnetic_energy().unwrap();
            assert!(
                (e1 - e0).abs() <= 1e-12 * e0.max(1.0),
                "energy drift on {extents:?} q={q_idx:?} hall={hall} branch={branch}: {:e}",
                (e1 - e0).abs()
            );

            // Check both cosine and signed quadrature projections of the velocity wave:
            // `u(t) = u0 * cos(theta) - u0_quad * sin(theta)` verifies both frequency and
            // signed propagation direction on every oblique branch.
            let step_angle = 2.0 * (0.5 * omega_disc * dt).atan();
            let total_angle = n_steps as f64 * step_angle;
            let expected_cos = total_angle.cos();
            let expected_quad = -total_angle.sin();
            let mut dot_u = 0.0_f64;
            let mut dot_quad = 0.0_f64;
            let mut norm_u0 = 0.0_f64;
            for ((u_now, u_init), u_q) in state.velocity().iter().zip(u0.iter()).zip(u0_quad.iter())
            {
                for a in 0..3 {
                    dot_u += u_now[a] * u_init[a];
                    dot_quad += u_now[a] * u_q[a];
                    norm_u0 += u_init[a] * u_init[a];
                }
            }
            let measured_cos = dot_u / norm_u0;
            let measured_quad = dot_quad / norm_u0;
            assert!(
                (measured_cos - expected_cos).abs() < 1e-9,
                "dispersion cos mismatch on {extents:?} q={q_idx:?} hall={hall} branch={branch}: \
                 got cos={measured_cos:.12} vs expected={expected_cos:.12} (step_angle={step_angle:.6}, PI={PI:.6})"
            );
            assert!(
                (measured_quad - expected_quad).abs() < 1e-9,
                "dispersion sin mismatch on {extents:?} q={q_idx:?} hall={hall} branch={branch}: \
                 got quad={measured_quad:.12} vs expected={expected_quad:.12}"
            );
        }
    }

    #[test]
    fn coupled_replay_is_bit_exact_and_reuses_workspace_buffers_without_reallocating() {
        let model = uniform_model(
            [4, 4, 2],
            [0.5, 0.5, 0.5],
            [0.4, 0.3, 0.8],
            1.1,
            0.9,
            0.01,
            0.2,
            0.02,
        );
        let Eigenmode { u0, b0, .. } = hall_alfven_eigenmode(&model, [1, 1, 0], 1.0, 0.05);

        let mut s_a = CoupledHallState::new(
            Arc::clone(&model),
            u0.clone(),
            b0.clone(),
            0.0,
            1e-11,
            1e-11,
        )
        .unwrap();
        let mut s_b = CoupledHallState::new(Arc::clone(&model), u0, b0, 0.0, 1e-11, 1e-11).unwrap();
        let mut ws_a = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut ws_b = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut b_a = HallCtBudget::new(10_000_000);
        let mut b_b = HallCtBudget::new(10_000_000);

        // Track buffer pointers across double-buffered `mem::swap` transitions on `s_a` + `ws_a`.
        let u_ptr_0 = s_a.velocity().as_ptr();
        let b_ptr_0 = s_a.flux().as_ptr();
        let p_ptr_0 = s_a.pressure().as_ptr();
        let mut u_ptr_1 = None;
        let mut b_ptr_1 = None;
        let mut p_ptr_1 = None;

        for step in 0..6 {
            let r_a = s_a
                .advance(0.02, default_limits(), &mut ws_a, &mut b_a)
                .unwrap();
            let r_b = s_b
                .advance(0.02, default_limits(), &mut ws_b, &mut b_b)
                .unwrap();
            assert_eq!(r_a.iterations, r_b.iterations);
            assert_eq!(s_a.step(), s_b.step());
            assert_eq!(s_a.time().to_bits(), s_b.time().to_bits());
            for (ra, rb) in s_a.velocity().iter().zip(s_b.velocity().iter()) {
                for a in 0..3 {
                    assert_eq!(ra[a].to_bits(), rb[a].to_bits());
                }
            }
            for (ra, rb) in s_a.flux().iter().zip(s_b.flux().iter()) {
                for a in 0..3 {
                    assert_eq!(ra[a].to_bits(), rb[a].to_bits());
                }
            }
            for (&pa, &pb) in s_a.pressure().iter().zip(s_b.pressure().iter()) {
                assert_eq!(pa.to_bits(), pb.to_bits());
            }

            // Even steps swap back to ptr_0; odd steps use the single workspace buffer ptr_1.
            if step == 0 {
                u_ptr_1 = Some(s_a.velocity().as_ptr());
                b_ptr_1 = Some(s_a.flux().as_ptr());
                p_ptr_1 = Some(s_a.pressure().as_ptr());
                assert_ne!(u_ptr_1.unwrap(), u_ptr_0);
            } else if step % 2 == 1 {
                assert_eq!(s_a.velocity().as_ptr(), u_ptr_0);
                assert_eq!(s_a.flux().as_ptr(), b_ptr_0);
                assert_eq!(s_a.pressure().as_ptr(), p_ptr_0);
            } else {
                assert_eq!(s_a.velocity().as_ptr(), u_ptr_1.unwrap());
                assert_eq!(s_a.flux().as_ptr(), b_ptr_1.unwrap());
                assert_eq!(s_a.pressure().as_ptr(), p_ptr_1.unwrap());
            }
        }
    }
}
