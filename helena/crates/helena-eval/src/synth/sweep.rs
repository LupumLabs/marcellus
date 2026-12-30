use helena::{Error, Result};

use super::validation::{
    coefficient_of_variation, finite_metric, mean, population_stddev, validate_matrix,
};

/// Descriptor continuity along one slow control sweep.
///
/// The metric is computed over adjacent descriptor-frame distances. A smooth,
/// uniform sweep has a low distance coefficient of variation and a max step near
/// the mean. Thresholds are intentionally caller-owned because acceptable
/// motion depends on the chosen descriptor and interaction budget.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SweepContinuity {
    frames: usize,
    descriptor_dim: usize,
    mean_step_distance: f64,
    step_distance_stddev: f64,
    step_distance_cv: f64,
    max_step_distance: f64,
}

impl SweepContinuity {
    /// Measure continuity for descriptors shaped `[frames, descriptor_dim]`.
    pub fn measure(descriptors: &[f64], frames: usize, descriptor_dim: usize) -> Result<Self> {
        if frames < 2 {
            return Err(Error::validation(
                "sweep-continuity diagnostic needs at least two frames",
            ));
        }
        if descriptor_dim == 0 {
            return Err(Error::validation(
                "sweep-continuity descriptor_dim must be non-zero",
            ));
        }
        validate_matrix(
            descriptors,
            frames,
            descriptor_dim,
            "sweep-continuity descriptors",
        )?;

        let mut distances = Vec::with_capacity(frames - 1);
        for frame in 1..frames {
            let prev = &descriptors[(frame - 1) * descriptor_dim..frame * descriptor_dim];
            let next = &descriptors[frame * descriptor_dim..(frame + 1) * descriptor_dim];
            let sq = prev
                .iter()
                .zip(next)
                .map(|(a, b)| {
                    let diff = b - a;
                    diff * diff
                })
                .sum::<f64>();
            distances.push(finite_metric(sq.sqrt(), "sweep-continuity step distance")?);
        }

        let mean_step_distance =
            finite_metric(mean(&distances), "sweep-continuity mean step distance")?;
        let step_distance_stddev = finite_metric(
            population_stddev(&distances, mean_step_distance),
            "sweep-continuity step-distance standard deviation",
        )?;
        let max_step_distance = finite_metric(
            distances.iter().copied().fold(0.0, f64::max),
            "sweep-continuity max step distance",
        )?;
        let step_distance_cv = finite_metric(
            coefficient_of_variation(step_distance_stddev, mean_step_distance),
            "sweep-continuity step-distance coefficient of variation",
        )?;
        Ok(Self {
            frames,
            descriptor_dim,
            mean_step_distance,
            step_distance_stddev,
            step_distance_cv,
            max_step_distance,
        })
    }

    /// Descriptor frames in the sweep.
    pub fn frames(&self) -> usize {
        self.frames
    }

    /// Width of each descriptor frame.
    pub fn descriptor_dim(&self) -> usize {
        self.descriptor_dim
    }

    /// Mean adjacent-frame descriptor distance.
    pub fn mean_step_distance(&self) -> f64 {
        self.mean_step_distance
    }

    /// Population standard deviation of adjacent-frame descriptor distances.
    pub fn step_distance_stddev(&self) -> f64 {
        self.step_distance_stddev
    }

    /// `step_distance_stddev / mean_step_distance`, or `0` for a static path.
    pub fn step_distance_cv(&self) -> f64 {
        self.step_distance_cv
    }

    /// Largest adjacent-frame descriptor distance.
    pub fn max_step_distance(&self) -> f64 {
        self.max_step_distance
    }
}
