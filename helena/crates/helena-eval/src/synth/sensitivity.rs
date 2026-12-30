use helena::{Error, Result};

use super::validation::{
    coefficient_of_variation, finite_metric, l2_norm, mean, population_stddev, validate_matrix,
};

/// Local finite-difference decoder sensitivity over exposed controls.
///
/// `base_descriptors` are shaped `[points, descriptor_dim]`; `perturbed_descriptors`
/// are shaped `[points, control_dim, descriptor_dim]`, with one positive
/// `epsilon` step per exposed control direction. The report summarizes the
/// directional descriptor norms induced by those steps.
#[derive(Clone, Debug, PartialEq)]
pub struct LocalSensitivity {
    point_count: usize,
    control_dim: usize,
    descriptor_dim: usize,
    epsilon: f64,
    mean_direction_norm: f64,
    mean_direction_norm_by_axis: Vec<f64>,
    min_direction_norm: f64,
    max_direction_norm: f64,
    direction_norm_cv: f64,
    mean_point_frobenius_norm: f64,
    max_point_frobenius_norm: f64,
    mean_axis_dominance: f64,
}

impl LocalSensitivity {
    /// Measure forward finite differences around `point_count` latent points.
    pub fn measure_forward_differences(
        base_descriptors: &[f64],
        perturbed_descriptors: &[f64],
        point_count: usize,
        control_dim: usize,
        descriptor_dim: usize,
        epsilon: f64,
    ) -> Result<Self> {
        if point_count == 0 {
            return Err(Error::validation(
                "local-sensitivity diagnostic needs at least one point",
            ));
        }
        if control_dim == 0 {
            return Err(Error::validation(
                "local-sensitivity control_dim must be non-zero",
            ));
        }
        if descriptor_dim == 0 {
            return Err(Error::validation(
                "local-sensitivity descriptor_dim must be non-zero",
            ));
        }
        if !epsilon.is_finite() || epsilon <= 0.0 {
            return Err(Error::validation(format!(
                "local-sensitivity epsilon must be finite and positive, got {epsilon}"
            )));
        }
        validate_matrix(
            base_descriptors,
            point_count,
            descriptor_dim,
            "local-sensitivity base descriptors",
        )?;
        validate_matrix(
            perturbed_descriptors,
            point_count
                .checked_mul(control_dim)
                .ok_or_else(|| Error::validation("local-sensitivity shape overflows usize"))?,
            descriptor_dim,
            "local-sensitivity perturbed descriptors",
        )?;

        let mut direction_norms = Vec::with_capacity(point_count * control_dim);
        let mut axis_norm_sums = vec![0.0f64; control_dim];
        let mut point_frobenius = Vec::with_capacity(point_count);
        let mut point_dominance = Vec::with_capacity(point_count);
        let mut scratch = vec![0.0f64; descriptor_dim];

        for point in 0..point_count {
            let base = &base_descriptors[point * descriptor_dim..(point + 1) * descriptor_dim];
            let point_start = point * control_dim * descriptor_dim;
            let before = direction_norms.len();
            for (axis, axis_norm_sum) in axis_norm_sums.iter_mut().enumerate() {
                let offset = point_start + axis * descriptor_dim;
                let perturbed = &perturbed_descriptors[offset..offset + descriptor_dim];
                for (dst, (after, before)) in scratch.iter_mut().zip(perturbed.iter().zip(base)) {
                    *dst = (after - before) / epsilon;
                }
                let norm = finite_metric(l2_norm(&scratch), "local-sensitivity direction norm")?;
                direction_norms.push(norm);
                *axis_norm_sum += norm;
            }

            let norms = &direction_norms[before..];
            let frobenius = finite_metric(
                norms.iter().map(|value| value * value).sum::<f64>().sqrt(),
                "local-sensitivity point Frobenius norm",
            )?;
            let axis_mean = finite_metric(mean(norms), "local-sensitivity axis mean")?;
            let axis_max = finite_metric(
                norms.iter().copied().fold(0.0, f64::max),
                "local-sensitivity axis max",
            )?;
            point_frobenius.push(frobenius);
            point_dominance.push(if axis_mean > 0.0 {
                finite_metric(axis_max / axis_mean, "local-sensitivity axis dominance")?
            } else {
                0.0
            });
        }

        let mean_direction_norm = finite_metric(
            mean(&direction_norms),
            "local-sensitivity mean direction norm",
        )?;
        let mean_direction_norm_by_axis = axis_norm_sums
            .into_iter()
            .map(|sum| {
                finite_metric(
                    sum / point_count as f64,
                    "local-sensitivity per-axis mean direction norm",
                )
            })
            .collect::<Result<Vec<_>>>()?;
        let direction_stddev = finite_metric(
            population_stddev(&direction_norms, mean_direction_norm),
            "local-sensitivity direction-norm standard deviation",
        )?;
        let min_direction_norm = finite_metric(
            direction_norms
                .iter()
                .copied()
                .fold(f64::INFINITY, f64::min),
            "local-sensitivity min direction norm",
        )?;
        let max_direction_norm = finite_metric(
            direction_norms.iter().copied().fold(0.0, f64::max),
            "local-sensitivity max direction norm",
        )?;
        let direction_norm_cv = finite_metric(
            coefficient_of_variation(direction_stddev, mean_direction_norm),
            "local-sensitivity direction-norm coefficient of variation",
        )?;
        let mean_point_frobenius_norm = finite_metric(
            mean(&point_frobenius),
            "local-sensitivity mean point Frobenius norm",
        )?;
        let max_point_frobenius_norm = finite_metric(
            point_frobenius.iter().copied().fold(0.0, f64::max),
            "local-sensitivity max point Frobenius norm",
        )?;
        let mean_axis_dominance = finite_metric(
            mean(&point_dominance),
            "local-sensitivity mean axis dominance",
        )?;
        Ok(Self {
            point_count,
            control_dim,
            descriptor_dim,
            epsilon,
            mean_direction_norm,
            mean_direction_norm_by_axis,
            min_direction_norm,
            max_direction_norm,
            direction_norm_cv,
            mean_point_frobenius_norm,
            max_point_frobenius_norm,
            mean_axis_dominance,
        })
    }

    /// Latent points probed.
    pub fn point_count(&self) -> usize {
        self.point_count
    }

    /// Exposed control dimensions probed per point.
    pub fn control_dim(&self) -> usize {
        self.control_dim
    }

    /// Descriptor width.
    pub fn descriptor_dim(&self) -> usize {
        self.descriptor_dim
    }

    /// Positive finite-difference step.
    pub fn epsilon(&self) -> f64 {
        self.epsilon
    }

    /// Mean directional descriptor sensitivity.
    pub fn mean_direction_norm(&self) -> f64 {
        self.mean_direction_norm
    }

    /// Mean directional descriptor sensitivity per exposed control axis.
    pub fn mean_direction_norm_by_axis(&self) -> &[f64] {
        &self.mean_direction_norm_by_axis
    }

    /// Smallest directional descriptor sensitivity.
    pub fn min_direction_norm(&self) -> f64 {
        self.min_direction_norm
    }

    /// Largest directional descriptor sensitivity.
    pub fn max_direction_norm(&self) -> f64 {
        self.max_direction_norm
    }

    /// Coefficient of variation across all directional sensitivities.
    pub fn direction_norm_cv(&self) -> f64 {
        self.direction_norm_cv
    }

    /// Mean per-point Frobenius norm of the local descriptor Jacobian.
    pub fn mean_point_frobenius_norm(&self) -> f64 {
        self.mean_point_frobenius_norm
    }

    /// Maximum per-point Frobenius norm.
    pub fn max_point_frobenius_norm(&self) -> f64 {
        self.max_point_frobenius_norm
    }

    /// Mean `max_axis_norm / mean_axis_norm` per point.
    pub fn mean_axis_dominance(&self) -> f64 {
        self.mean_axis_dominance
    }
}
