use helena::{Continuous, Error, FrameSeq, Latent, Result};

/// Deterministic residual-probe interventions used by the held-out evaluator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ResidualProbeControl {
    Identity,
    Zero,
    TemporalMean,
    RotateDimensions,
    NextWindow,
}

impl ResidualProbeControl {
    pub(super) const ALL: [Self; 5] = [
        Self::Identity,
        Self::Zero,
        Self::TemporalMean,
        Self::RotateDimensions,
        Self::NextWindow,
    ];

    pub(super) const fn as_str(self) -> &'static str {
        match self {
            Self::Identity => "identity",
            Self::Zero => "zero",
            Self::TemporalMean => "temporal_mean",
            Self::RotateDimensions => "shuffled_latent_dimensions",
            Self::NextWindow => "mismatched_next_window",
        }
    }

    pub(super) const fn definition(self) -> &'static str {
        match self {
            Self::Identity => "held-out posterior mean paired with its own carrier and target",
            Self::Zero => "all latent values replaced by zero",
            Self::TemporalMean => {
                "each latent dimension replaced by its within-window temporal mean"
            }
            Self::RotateDimensions => {
                "latent dimensions rotated left by one at every frame, preserving time"
            }
            Self::NextWindow => {
                "each carrier and target paired with the next held-out window latent cyclically"
            }
        }
    }
}

pub(super) fn apply_control(
    control: ResidualProbeControl,
    latents: &[Latent<Continuous>],
) -> Result<Vec<Latent<Continuous>>> {
    if latents.is_empty() {
        return Err(Error::validation(
            "residual-probe controls need at least one latent",
        ));
    }
    match control {
        ResidualProbeControl::Identity => Ok(latents.to_vec()),
        ResidualProbeControl::Zero => latents
            .iter()
            .map(|latent| map_values(latent, vec![0.0; latent.repr().values().len()]))
            .collect(),
        ResidualProbeControl::TemporalMean => latents.iter().map(temporal_mean).collect(),
        ResidualProbeControl::RotateDimensions => latents.iter().map(rotate_dimensions).collect(),
        ResidualProbeControl::NextWindow => {
            if latents.len() < 2 {
                return Err(Error::validation(
                    "the mismatched-pair control needs at least two held-out windows",
                ));
            }
            Ok((0..latents.len())
                .map(|index| latents[(index + 1) % latents.len()].clone())
                .collect())
        }
    }
}

fn temporal_mean(latent: &Latent<Continuous>) -> Result<Latent<Continuous>> {
    let seq = latent.repr();
    let mut means = vec![0.0f64; seq.dim()];
    for frame in 0..seq.frames() {
        for (dim, value) in seq.frame(frame).iter().enumerate() {
            means[dim] += f64::from(*value);
        }
    }
    for mean in &mut means {
        *mean /= seq.frames() as f64;
    }
    let mut values = Vec::with_capacity(seq.values().len());
    for _ in 0..seq.frames() {
        values.extend(means.iter().map(|value| *value as f32));
    }
    map_values(latent, values)
}

fn rotate_dimensions(latent: &Latent<Continuous>) -> Result<Latent<Continuous>> {
    let seq = latent.repr();
    let mut values = Vec::with_capacity(seq.values().len());
    for frame in 0..seq.frames() {
        let row = seq.frame(frame);
        for dim in 0..seq.dim() {
            values.push(row[(dim + 1) % seq.dim()]);
        }
    }
    map_values(latent, values)
}

fn map_values(latent: &Latent<Continuous>, values: Vec<f32>) -> Result<Latent<Continuous>> {
    Ok(Latent::new(
        FrameSeq::new(latent.repr().frames(), latent.repr().dim(), values)?,
        latent.time_base(),
    ))
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;

    use helena::{SampleRate, TimeBase};

    use super::*;

    fn latent(values: Vec<f32>) -> Latent<Continuous> {
        Latent::new(
            FrameSeq::new(3, 2, values).unwrap(),
            TimeBase::new(
                SampleRate::try_from(48_000).unwrap(),
                NonZeroU32::new(32).unwrap(),
            ),
        )
    }

    #[test]
    fn controls_have_stable_order_and_names() {
        assert_eq!(
            ResidualProbeControl::ALL.map(ResidualProbeControl::as_str),
            [
                "identity",
                "zero",
                "temporal_mean",
                "shuffled_latent_dimensions",
                "mismatched_next_window",
            ]
        );
    }

    #[test]
    fn temporal_mean_is_constant_per_dimension() {
        let source = latent(vec![1.0, 10.0, 3.0, 30.0, 5.0, 50.0]);
        let controlled = apply_control(ResidualProbeControl::TemporalMean, &[source]).unwrap();

        assert_eq!(
            controlled[0].repr().values(),
            &[3.0, 30.0, 3.0, 30.0, 3.0, 30.0]
        );
    }

    #[test]
    fn dimension_rotation_preserves_frames_and_rotates_columns() {
        let source = latent(vec![1.0, 10.0, 3.0, 30.0, 5.0, 50.0]);
        let controlled = apply_control(ResidualProbeControl::RotateDimensions, &[source]).unwrap();

        assert_eq!(
            controlled[0].repr().values(),
            &[10.0, 1.0, 30.0, 3.0, 50.0, 5.0]
        );
    }

    #[test]
    fn mismatched_control_is_cyclic_and_needs_two_windows() {
        let first = latent(vec![1.0; 6]);
        let second = latent(vec![2.0; 6]);
        let controlled = apply_control(
            ResidualProbeControl::NextWindow,
            &[first.clone(), second.clone()],
        )
        .unwrap();

        assert_eq!(controlled, vec![second, first]);
        assert!(apply_control(ResidualProbeControl::NextWindow, &[controlled[0].clone()]).is_err());
    }
}
