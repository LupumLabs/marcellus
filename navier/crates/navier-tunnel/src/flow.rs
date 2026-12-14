use crate::grid::{
    CellAxis,
    precision::{
        Compensated, MIN_SUBNORMAL, SUBNORMAL_SCALE,
        rounding::{
            AffineNumerator, MIN_EXPONENT, compare_plane, interpolate_rate_products, least_bit,
            round_sum, sum_sign,
        },
    },
};
use crate::{Domain, Face, Grid, LOCAL_VELOCITY_SCALE, LocalVelocityError};

/// Convergence and volume flux of the returned field. Inlet flux is positive
/// into the tunnel and outlet flux is positive out of the tunnel.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Diagnostics {
    pub iterations: usize,
    pub active_fluid_cells: usize,
    pub solid_cells: usize,
    pub enclosed_fluid_cells: usize,
    pub inlet_flux_m3_s: f64,
    pub outlet_flux_m3_s: f64,
    /// Absolute difference between opening fluxes, divided by inlet flux.
    pub relative_flux_imbalance: f64,
    /// Largest absolute cell flux sum divided by inlet speed times face area.
    pub max_normalized_cell_flux_imbalance: f64,
    /// Largest absolute cell flux sum divided by cell volume.
    pub max_abs_divergence_s_inv: f64,
}

/// A converged field whose face and sample velocities are in metres per second.
#[derive(Debug)]
pub struct Flow {
    pub(crate) domain: Domain,
    pub(crate) correction: Vec<f64>,
    pub(crate) inlet_speed_m_s: f64,
    pub(crate) diagnostics: Diagnostics,
}

impl Flow {
    pub fn grid(&self) -> Grid {
        self.domain.grid()
    }

    pub fn domain(&self) -> &Domain {
        &self.domain
    }

    pub fn diagnostics(&self) -> &Diagnostics {
        &self.diagnostics
    }

    /// Quantizes the normalized correction into primal words for
    /// [`crate::certify_local_velocity`] in the same X-fast order as the mask.
    /// The certificate recomputes the residual for these rounded values.
    pub fn quantized_correction(&self) -> Result<Vec<i64>, LocalVelocityError> {
        let mut numerators = Vec::new();
        numerators
            .try_reserve_exact(self.correction.len())
            .map_err(|_| LocalVelocityError::ScratchAllocation)?;
        let limit = -(i64::MIN as f64);
        for &correction in &self.correction {
            let numerator = (correction * f64::from(LOCAL_VELOCITY_SCALE)).round();
            if !(-limit..limit).contains(&numerator) {
                return Err(LocalVelocityError::ArithmeticRange);
            }
            numerators.push(numerator as i64);
        }
        Ok(numerators)
    }

    pub fn is_fluid(&self, cell: [usize; 3]) -> bool {
        self.domain.is_fluid(cell)
    }

    /// Returns the outward normal velocity of a fluid cell face.
    ///
    /// The two cells sharing a face report opposite velocities. Multiplying
    /// by cell edge length squared gives the outward volume flux in m³/s.
    /// The face speed is rounded in SI units. Scaled interpolation can retain
    /// subnormal physical contributions that round away in this query.
    pub fn face_normal_velocity_m_s(&self, cell: [usize; 3], face: Face) -> Option<f64> {
        let index = self.domain.fluid_index(cell)?;
        Some(
            self.inlet_speed_m_s
                * self
                    .domain
                    .normalized_face_velocity(&self.correction, index, face),
        )
    }

    /// Returns the velocity at the center of an active fluid cell.
    pub fn cell_velocity_m_s(&self, cell: [usize; 3]) -> Option<[f64; 3]> {
        let index = self.domain.fluid_index(cell)?;
        let unit_axis = CellAxis {
            lower_m: Compensated::ZERO,
            upper_m: Compensated::ONE,
            size_m: 1.0,
        };
        Some(self.interpolate(index, [unit_axis; 3], [Compensated::from_f64(0.5); 3]))
    }

    /// Samples the velocity inside an active voxel, using the opposing face
    /// velocities in each direction. Normal traces agree at shared faces, and
    /// tangential components can jump there. At a nominal face the normal
    /// component uses the directly rounded face rate. Inside a voxel,
    /// subnormal coefficients are retained before interpolation.
    /// Certification uses the explicitly named one-sided [`crate::LocalVelocityTrace`].
    pub fn sample_velocity_m_s(&self, position_m: [f64; 3]) -> Option<[f64; 3]> {
        let grid = self.grid();
        let (cell, offsets_m) = grid.cell_and_offsets_m(position_m)?;
        let index = self.domain.fluid_index(cell)?;
        Some(self.interpolate(index, cell.map(|index| grid.cell_axis(index)), offsets_m))
    }

    fn interpolate(
        &self,
        index: usize,
        bounds: [CellAxis; 3],
        offsets_m: [Compensated; 3],
    ) -> [f64; 3] {
        core::array::from_fn(|axis| {
            interpolate_axis_m_s(
                self.normalized_axis_face_speeds(index, axis),
                bounds[axis],
                offsets_m[axis],
                Compensated::ZERO,
                self.inlet_speed_m_s,
            )
        })
    }

    pub(crate) fn normalized_axis_face_speeds(&self, index: usize, axis: usize) -> [f64; 2] {
        let [min, max] = Face::PAIRS[axis];
        [
            -self
                .domain
                .normalized_face_velocity(&self.correction, index, min),
            self.domain
                .normalized_face_velocity(&self.correction, index, max),
        ]
    }
}

/// Once-rounded face coefficients carried in a common power-of-two scale.
/// Normal SI coefficients agree exactly with their published face speeds.
/// Subnormal physical coefficients retain their precision in the scaled field.
#[derive(Clone, Copy)]
pub(crate) struct ScaledFaces {
    speeds: [f64; 2],
    scale_m_s: f64,
}

pub(crate) struct CommandedRates {
    pub(crate) faces: [Compensated; 2],
    pub(crate) difference: Compensated,
    pub(crate) gradient: Compensated,
    pub(crate) scale_m_s: f64,
    pub(crate) retained_face_product: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum ScaleLimit {
    Overflow,
    GradientUnderflow,
    Precision,
}

impl ScaledFaces {
    fn new(normalized: [f64; 2], inlet_m_s: f64) -> Self {
        let exposed = normalized.map(|speed| speed * inlet_m_s);
        Self::from_rounded(normalized, inlet_m_s, exposed)
    }

    fn from_rounded(normalized: [f64; 2], inlet_m_s: f64, exposed: [f64; 2]) -> Self {
        let maximum = exposed[0].abs().max(exposed[1].abs());
        let scale_m_s = power_of_two_scale(maximum).min(1.0);
        let scaled_inlet = inlet_m_s / scale_m_s;
        let speeds = core::array::from_fn(|face| {
            if exposed[face].is_normal() {
                exposed[face] / scale_m_s
            } else if scaled_inlet.is_finite() {
                normalized[face] * scaled_inlet
            } else {
                // A large inlet can overflow when scaled first. The small
                // normalized coefficient can absorb the exact scale instead.
                (normalized[face] / scale_m_s) * inlet_m_s
            }
        });
        Self { speeds, scale_m_s }
    }

    fn references(self, normalized: [f64; 2], inlet_m_s: f64) -> [(f64, f64); 2] {
        core::array::from_fn(|face| {
            let speed = self.speeds[face];
            if speed.abs() <= f64::MIN_POSITIVE
                && normalized[face] != 0.0
                && self.scale_m_s > f64::MIN_POSITIVE
            {
                // A stronger ambient face can narrow its neighbor before
                // any command is added. Recover the smaller face alone.
                let scaled = Self::new([normalized[face]; 2], inlet_m_s);
                (scaled.speeds[0], scaled.scale_m_s)
            } else {
                (speed, self.scale_m_s)
            }
        })
    }

    pub(crate) fn for_command(
        normalized: [f64; 2],
        inlet_m_s: f64,
        command_m_s: f64,
        span_m: f64,
    ) -> Option<CommandedRates> {
        let exposed = normalized.map(|rate| rate * inlet_m_s);
        let [Some(lower), Some(upper)] = std::array::from_fn(|face| {
            let sample = exposed[face];
            let coefficient = normalized[face];
            if !sample.is_finite() {
                return None;
            }
            if sample.is_normal() || coefficient == 0.0 {
                return Some((Compensated::from_f64(sample), 1.0));
            }
            // Use the widest normal scale for a subnormal SI speed. Form
            // both product words here before selecting the commanded scale.
            let scaled_inlet = inlet_m_s / f64::MIN_POSITIVE;
            let (a, b) = if scaled_inlet.is_finite() {
                (coefficient, scaled_inlet)
            } else {
                (coefficient / f64::MIN_POSITIVE, inlet_m_s)
            };
            if !a.is_finite() || a == 0.0 || b == 0.0 || least_bit(a) + least_bit(b) < MIN_EXPONENT
            {
                return None;
            }
            let product = Compensated::product(a, b);
            product
                .rounded()
                .is_finite()
                .then_some((product, f64::MIN_POSITIVE))
        }) else {
            return None;
        };
        let references = [lower, upper];
        let retained_face_product = references.iter().any(|(rate, _)| rate.residual() != 0.0);
        let maximum = exposed[0]
            .abs()
            .max(exposed[1].abs())
            .max(command_m_s.abs());
        let preferred_m_s = power_of_two_scale(maximum).min(1.0);

        // The smallest retained bit sets an upper limit on the scale.
        // Leave room for widening fractional displacements during a hold.
        let max_exponent = references
            .into_iter()
            .flat_map(|(speed, scale)| [(speed.rounded(), scale), (speed.residual(), scale)])
            .chain([(command_m_s, 1.0)])
            .filter(|&(speed, _)| speed != 0.0)
            .map(|(speed, scale)| least_bit(scale) + least_bit(speed) - MIN_EXPONENT)
            .fold(f64::MAX_EXP - 1 - least_bit(SUBNORMAL_SCALE), i32::min);
        let power = |exponent: i32| f64::from_bits(((1023 + exponent) as u64) << 52);
        let commanded_at = |exponent: i32| {
            let speeds = references.map(|(speed, original_scale)| {
                let shift = least_bit(original_scale) - exponent;
                let normal_shift = shift.max(f64::MIN_EXP - 1);
                // Apply the shift in two parts when the ratio itself would
                // be subnormal. The retained-bit bound also protects the
                // coefficient through the intermediate result.
                let scale = |word| (word * power(normal_shift)) * power(shift - normal_shift);
                Compensated::sum(scale(speed.rounded()), scale(speed.residual()))
            });
            let scale_m_s = power(exponent);
            Self::with_command(
                speeds,
                command_m_s,
                span_m,
                scale_m_s,
                retained_face_product,
            )
        };
        let mut rejected = least_bit(preferred_m_s).min(max_exponent);
        let limit = match commanded_at(rejected) {
            Ok(commanded) => return Some(commanded),
            Err(limit) => limit,
        };
        // Choose the closest scale that clears the failed bound. The
        // opposite bound can still make that scale infeasible.
        let mut candidate = match limit {
            ScaleLimit::Overflow => max_exponent,
            ScaleLimit::GradientUnderflow => f64::MIN_EXP - 1,
            ScaleLimit::Precision => return None,
        };
        while rejected.abs_diff(candidate) > 1 {
            let middle = i32::midpoint(rejected, candidate);
            if commanded_at(middle).err() == Some(limit) {
                rejected = middle;
            } else {
                candidate = middle;
            }
        }
        commanded_at(candidate).ok()
    }

    fn with_command(
        [lower, upper]: [Compensated; 2],
        command_m_s: f64,
        span_m: f64,
        scale_m_s: f64,
        retained_face_product: bool,
    ) -> Result<CommandedRates, ScaleLimit> {
        let command = Compensated::from_f64(command_m_s / scale_m_s);
        let finite =
            |value: Compensated| value.rounded().is_finite() && value.residual().is_finite();
        if ![lower, upper, command].into_iter().all(finite) {
            return Err(ScaleLimit::Overflow);
        }
        let faces = [lower.plus(command), upper.plus(command)];
        let difference = upper.minus(lower);
        if !faces.into_iter().all(finite) || !finite(difference) {
            return Err(ScaleLimit::Overflow);
        }
        if retained_face_product {
            let exact_sum = |a: Compensated, b: Compensated, sum: Compensated| {
                sum_sign(
                    [
                        a.rounded(),
                        a.residual(),
                        b.rounded(),
                        b.residual(),
                        -sum.rounded(),
                        -sum.residual(),
                    ],
                    [],
                )
                .is_eq()
            };
            if !exact_sum(lower, command, faces[0])
                || !exact_sum(upper, command, faces[1])
                || !exact_sum(upper, lower.scaled_by(-1.0), difference)
            {
                return Err(ScaleLimit::Precision);
            }
        }
        let mut gradient = difference.divided_by(span_m);
        if !finite(gradient) {
            // Divide the significands together before rescaling. The low
            // difference word can keep the full quotient below overflow.
            gradient =
                difference.product_ratio(Compensated::ONE, Compensated::from_f64(span_m), 1.0);
            if !finite(gradient) {
                return Err(ScaleLimit::Overflow);
            }
        }
        if lower != upper && gradient.rounded().abs() <= MIN_SUBNORMAL {
            let direction = difference.rounded().signum();
            // Test the half-quantum before narrowing the quotient. For
            // spans below one, a nonzero difference already exceeds it.
            if span_m >= 1.0
                && difference.scaled_by(direction * (2.0 / f64::EPSILON))
                    <= Compensated::from_f64(span_m * f64::MIN_POSITIVE)
            {
                return Err(ScaleLimit::GradientUnderflow);
            }
            if gradient == Compensated::ZERO {
                gradient = Compensated::from_f64(MIN_SUBNORMAL * direction);
            }
        }
        Ok(CommandedRates {
            faces,
            difference,
            gradient,
            scale_m_s,
            retained_face_product,
        })
    }
}

pub(crate) fn power_of_two_scale(value: f64) -> f64 {
    const EXPONENT_MASK: u64 = f64::INFINITY.to_bits();
    f64::from_bits(value.to_bits() & EXPONENT_MASK).max(f64::MIN_POSITIVE)
}

pub(crate) fn opposing_face_rates([lower, upper]: [f64; 2]) -> bool {
    lower > 0.0 && upper < 0.0 || lower < 0.0 && upper > 0.0
}

pub(crate) fn interpolate_axis_m_s(
    normalized: [f64; 2],
    bounds: CellAxis,
    offset_m: Compensated,
    fine_m: Compensated,
    inlet_speed_m_s: f64,
) -> f64 {
    if let Some(face) = [bounds.lower_m, bounds.upper_m]
        .into_iter()
        .position(|plane| compare_plane(offset_m, fine_m, plane).is_eq())
    {
        return normalized[face] * inlet_speed_m_s;
    }
    if normalized[0] == normalized[1] {
        return normalized[0] * inlet_speed_m_s;
    }
    let exposed = normalized.map(|rate| rate * inlet_speed_m_s);
    if exposed[0].to_bits() == exposed[1].to_bits() {
        return exposed[0];
    }
    if normalized
        .into_iter()
        .zip(exposed)
        .any(|(rate, sample)| rate != 0.0 && sample.abs() < f64::MIN_POSITIVE)
    {
        // A scaled product can round two distinct subnormal rates to the
        // same coefficient or lose which side of an SI midpoint they lie on.
        let rates = core::array::from_fn(|face| {
            if exposed[face].is_normal() {
                (exposed[face], 1.0)
            } else {
                (normalized[face], inlet_speed_m_s)
            }
        });
        if let Some(rate) = interpolate_rate_products(bounds, offset_m, fine_m, rates) {
            return rate;
        }
    }
    let faces = ScaledFaces::from_rounded(normalized, inlet_speed_m_s, exposed);
    if opposing_face_rates(normalized) {
        let references = faces.references(normalized, inlet_speed_m_s);
        if references.iter().all(|(rate, _)| rate.is_finite())
            && let Some(numerator) = AffineNumerator::new(
                bounds,
                offset_m,
                fine_m,
                references.map(|(rate, scale)| (Compensated::from_f64(rate), scale)),
            )
        {
            return numerator.rounded();
        }
    }
    let [lower, upper] = faces.speeds;
    let distances_m = bounds.distances_to_faces_m(offset_m);
    let span_m = bounds.size_m;
    let weights = distances_m.map(|distance| distance.divided_by(span_m).rounded());
    let weighted = [weights[0] * lower, weights[1] * upper];
    let narrows_early = (0..2).any(|face| {
        distances_m[face] != Compensated::ZERO
            && faces.speeds[face] != 0.0
            && (weights[face].abs() < f64::MIN_POSITIVE
                || (weighted[face] * faces.scale_m_s).abs() < f64::MIN_POSITIVE)
    });
    let span = Compensated::from_f64(span_m);
    let difference = Compensated::sum(upper, -lower);
    if !narrows_early {
        if fine_m == Compensated::ZERO {
            return (weighted[0] + weighted[1]) * faces.scale_m_s;
        }
        let fine = fine_m.product_ratio(difference, span, faces.scale_m_s);
        let terms = weighted.map(|speed| speed * faces.scale_m_s);
        if fine.rounded().is_finite() && terms.into_iter().all(f64::is_finite) {
            return round_sum(terms, [fine.rounded(), fine.residual()]);
        }
    }

    // In the thin part of a cell, a rounded weight can lose a contribution
    // that its face speed makes visible. Apply the speed to the distance
    // and divide by the edge before narrowing either contribution.
    let evaluate = |wide| {
        let scale = faces.scale_m_s * if wide { SUBNORMAL_SCALE } else { 1.0 };
        let [a, b] = core::array::from_fn(|face| {
            distances_m[face].product_ratio(Compensated::from_f64(faces.speeds[face]), span, scale)
        });
        let fine_scale = if wide {
            faces.scale_m_s
        } else {
            faces.scale_m_s / SUBNORMAL_SCALE
        };
        let fine = if fine_scale > 0.0 {
            fine_m.product_ratio(difference, span, fine_scale)
        } else {
            Compensated::ZERO
        };
        [a, b, fine]
    };
    let [a, b, fine] = evaluate(true);
    let widened = [
        a.rounded(),
        a.residual(),
        b.rounded(),
        b.residual(),
        fine.rounded(),
        fine.residual(),
    ];
    if widened.into_iter().all(f64::is_finite) {
        round_sum([], widened)
    } else {
        let [a, b, fine] = evaluate(false);
        let terms = [
            a.rounded(),
            a.residual(),
            b.rounded(),
            b.residual(),
            fine.rounded(),
            fine.residual(),
        ];
        if terms.into_iter().all(f64::is_finite) {
            round_sum(terms, [])
        } else {
            a.plus(b).plus(fine).rounded()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn distinct_subnormal_face_rates_retain_their_interior_midpoint() {
        let lower = f64::from_bits(0x3ff3_c422_d6e0_ac8d);
        let upper = lower.next_up();
        let inlet = f64::from_bits(0x0006_b5e4_f1ed_2560);
        let lower_m_s = lower * inlet;
        let upper_m_s = upper * inlet;
        assert_eq!(upper_m_s, lower_m_s.next_up());
        let bounds = CellAxis {
            lower_m: Compensated::ZERO,
            upper_m: Compensated::ONE,
            size_m: 1.0,
        };
        for sign in [-1.0, 1.0] {
            let motion =
                ScaledFaces::for_command([sign * lower, sign * upper], inlet, 0.0, 1.0).unwrap();
            assert_eq!(motion.gradient.rounded().signum(), sign);
            for (point, expected_m_s) in [(0.5, lower_m_s), (0.75, upper_m_s)] {
                assert_eq!(
                    interpolate_axis_m_s(
                        [sign * lower, sign * upper],
                        bounds,
                        Compensated::from_f64(point),
                        Compensated::ZERO,
                        inlet,
                    ),
                    sign * expected_m_s
                );
                assert_eq!(
                    interpolate_axis_m_s(
                        [sign * upper, sign * lower],
                        bounds,
                        Compensated::from_f64(1.0 - point),
                        Compensated::ZERO,
                        inlet,
                    ),
                    sign * expected_m_s
                );
            }
        }
    }

    #[test]
    fn a_command_scale_preserves_the_lowest_face_bit_when_a_sum_would_overflow() {
        let q = f64::from_bits(1);
        let faces = ScaledFaces::for_command([2.0 * q, f64::MAX], 1.0, f64::MAX, 1.0).unwrap();
        assert_eq!(faces.scale_m_s, 2.0);
        assert_eq!(
            faces.faces,
            [
                Compensated::sum(q, 0.5 * f64::MAX),
                Compensated::from_f64(f64::MAX)
            ]
        );
        assert!(ScaledFaces::for_command([q, f64::MAX], 1.0, f64::MAX, 1.0).is_none());
        let opposing = ScaledFaces::for_command([q, f64::MAX], 1.0, -f64::MAX, 1.0).unwrap();
        assert_eq!(opposing.scale_m_s, 1.0);
        assert_eq!(
            opposing.faces,
            [Compensated::sum(q, -f64::MAX), Compensated::ZERO]
        );
    }

    #[test]
    fn a_large_gradient_and_a_tiny_command_require_compatible_scales() {
        let inlet_m_s = 2.0_f64.powi(1000);
        let span_m = 2.0_f64.powi(-500);
        let faces = ScaledFaces::for_command([-1.0, 1.0], inlet_m_s, -f64::MAX, span_m).unwrap();
        assert_eq!(faces.scale_m_s, 2.0_f64.powi(478));
        assert_eq!(faces.difference, Compensated::from_f64(2.0_f64.powi(523)));
        assert_eq!(faces.gradient, Compensated::from_f64(2.0_f64.powi(1023)));
        let q = f64::from_bits(1);
        assert!(ScaledFaces::for_command([-1.0, 1.0], inlet_m_s, q, span_m).is_none());
    }

    #[test]
    fn a_tiny_gradient_and_a_large_command_require_compatible_scales() {
        let q = f64::from_bits(1);
        for sign in [-1.0, 1.0] {
            let ambient = [0.0, sign * 3.0 * q];
            let command_m_s = sign * 0.5 * f64::MAX;
            let field = ScaledFaces::for_command(ambient, 1.0, command_m_s, 8.0).unwrap();
            assert_eq!(field.scale_m_s, 0.5);
            assert_eq!(field.gradient, Compensated::from_f64(sign * q));
            assert_eq!(
                field.faces[1],
                Compensated::sum(sign * 6.0 * q, sign * f64::MAX)
            );
            assert!(ScaledFaces::for_command(ambient, 1.0, sign * f64::MAX, 8.0).is_none());
        }
    }

    #[test]
    fn the_low_word_can_keep_a_gradient_below_overflow() {
        let q = f64::from_bits(1);
        let upper = 1.5 * 2.0_f64.powi(1022);
        let half_spacing = 2.0_f64.powi(969);
        for sign in [-1.0, 1.0] {
            let faces =
                ScaledFaces::for_command([sign * half_spacing, sign * upper], 1.0, q, 0.375)
                    .unwrap();
            assert_eq!(faces.scale_m_s, 1.0);
            assert_eq!(
                faces.difference,
                Compensated::sum(sign * upper, -sign * half_spacing)
            );
            assert_eq!(faces.gradient.rounded(), sign * f64::MAX);
            assert!(
                ScaledFaces::for_command([0.5 * sign * half_spacing, sign * upper], 1.0, q, 0.375)
                    .is_none()
            );
        }
    }

    #[test]
    fn a_wide_cell_can_keep_the_low_word_that_lifts_a_gradient_above_half_a_quantum() {
        let q = f64::from_bits(1);
        let span_m = 2.0_f64.powi(500);
        let midpoint_difference = 2.0_f64.powi(-575);
        for sign in [-1.0, 1.0] {
            for (offset, expected) in [(-q, None), (0.0, None), (q, Some(sign * q))] {
                let field = ScaledFaces::for_command(
                    [-sign * offset, sign * midpoint_difference],
                    1.0,
                    f64::MAX,
                    span_m,
                );
                assert_eq!(field.map(|field| field.gradient.rounded()), expected);
            }
        }
    }
}
