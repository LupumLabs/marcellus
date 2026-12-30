use helena::{Continuous, Error, FrameSeq, Latent, Result};
use helena_model::EncoderLatentLayout;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ResidualSplitControl {
    Identity,
    ZeroResidual,
    TemporalMeanResidual,
    RotateResidualDimensions,
    NextWindowResidual,
}

impl ResidualSplitControl {
    pub(super) const ALL: [Self; 5] = [
        Self::Identity,
        Self::ZeroResidual,
        Self::TemporalMeanResidual,
        Self::RotateResidualDimensions,
        Self::NextWindowResidual,
    ];

    pub(super) const fn as_str(self) -> &'static str {
        match self {
            Self::Identity => "identity",
            Self::ZeroResidual => "zero_residual_suffix",
            Self::TemporalMeanResidual => "temporal_mean_residual_suffix",
            Self::RotateResidualDimensions => "rotated_residual_dimensions",
            Self::NextWindowResidual => "mismatched_next_window_residual_suffix",
        }
    }

    pub(super) const fn definition(self) -> &'static str {
        match self {
            Self::Identity => "posterior mean paired with its own conditioning and target",
            Self::ZeroResidual => {
                "residual-only suffix replaced by zero; decoder-body prefix is unchanged"
            }
            Self::TemporalMeanResidual => {
                "each residual-only coordinate replaced by its within-window temporal mean"
            }
            Self::RotateResidualDimensions => {
                "residual-only coordinates rotated left by one per frame"
            }
            Self::NextWindowResidual => {
                "residual-only suffix replaced cyclically from the next evaluation window"
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ResidualSplitLayout {
    total_dim: usize,
    body_dim: usize,
    residual_dim: usize,
}

impl ResidualSplitLayout {
    pub(super) fn from_encoder_layout(
        layout: EncoderLatentLayout,
        total_dim: usize,
    ) -> Result<Self> {
        let residual_dim = layout.residual_dim().ok_or_else(|| {
            Error::validation(
                "evaluate-vae-residual-split requires encoder latent_layout residual_split",
            )
        })?;
        let body_dim = layout.decoder_dim(total_dim)?;
        Ok(Self {
            total_dim,
            body_dim,
            residual_dim,
        })
    }

    pub(super) const fn total_dim(self) -> usize {
        self.total_dim
    }

    pub(super) const fn body_dim(self) -> usize {
        self.body_dim
    }

    pub(super) const fn residual_dim(self) -> usize {
        self.residual_dim
    }

    fn validate_latents(self, latents: &[Latent<Continuous>]) -> Result<()> {
        let Some(first) = latents.first() else {
            return Err(Error::validation(
                "residual-split controls need at least one latent",
            ));
        };
        if first.repr().frames() == 0 {
            return Err(Error::validation(
                "residual-split controls need non-empty latent sequences",
            ));
        }
        for latent in latents {
            if latent.repr().dim() != self.total_dim {
                return Err(Error::validation(format!(
                    "residual-split control expected latent dim {}, got {}",
                    self.total_dim,
                    latent.repr().dim()
                )));
            }
            if latent.repr().frames() != first.repr().frames()
                || latent.time_base() != first.time_base()
            {
                return Err(Error::validation(
                    "residual-split controls require equal-shaped, co-timed latents",
                ));
            }
        }
        Ok(())
    }
}

pub(super) fn apply_control(
    layout: ResidualSplitLayout,
    control: ResidualSplitControl,
    latents: &[Latent<Continuous>],
) -> Result<Vec<Latent<Continuous>>> {
    layout.validate_latents(latents)?;
    if control == ResidualSplitControl::NextWindowResidual && latents.len() < 2 {
        return Err(Error::validation(
            "the mismatched residual-suffix control needs at least two windows",
        ));
    }
    latents
        .iter()
        .enumerate()
        .map(|(index, latent)| {
            let replacement = match control {
                ResidualSplitControl::NextWindowResidual => {
                    Some(&latents[(index + 1) % latents.len()])
                }
                _ => None,
            };
            apply_to_latent(layout, control, latent, replacement)
        })
        .collect()
}

fn apply_to_latent(
    layout: ResidualSplitLayout,
    control: ResidualSplitControl,
    latent: &Latent<Continuous>,
    replacement: Option<&Latent<Continuous>>,
) -> Result<Latent<Continuous>> {
    let source = latent.repr();
    let mut values = source.values().to_vec();
    let temporal_means = (control == ResidualSplitControl::TemporalMeanResidual).then(|| {
        (0..layout.residual_dim)
            .map(|residual| {
                (0..source.frames())
                    .map(|frame| f64::from(source.frame(frame)[layout.body_dim + residual]))
                    .sum::<f64>()
                    / source.frames() as f64
            })
            .collect::<Vec<_>>()
    });

    for frame in 0..source.frames() {
        for residual in 0..layout.residual_dim {
            let dim = layout.body_dim + residual;
            values[frame * layout.total_dim + dim] = match control {
                ResidualSplitControl::Identity => source.frame(frame)[dim],
                ResidualSplitControl::ZeroResidual => 0.0,
                ResidualSplitControl::TemporalMeanResidual => {
                    temporal_means.as_ref().expect("computed for this control")[residual] as f32
                }
                ResidualSplitControl::RotateResidualDimensions => {
                    let rotated = (residual + 1) % layout.residual_dim;
                    source.frame(frame)[layout.body_dim + rotated]
                }
                ResidualSplitControl::NextWindowResidual => replacement
                    .expect("validated for this control")
                    .repr()
                    .frame(frame)[dim],
            };
        }
    }
    Ok(Latent::new(
        FrameSeq::new(source.frames(), layout.total_dim, values)?,
        latent.time_base(),
    ))
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;

    use helena::{SampleRate, TimeBase};

    use super::*;

    fn layout() -> ResidualSplitLayout {
        ResidualSplitLayout::from_encoder_layout(
            EncoderLatentLayout::ResidualSplit { residual_dim: 2 },
            4,
        )
        .unwrap()
    }

    fn latent(offset: f32) -> Latent<Continuous> {
        Latent::new(
            FrameSeq::new(
                2,
                4,
                vec![
                    1.0,
                    2.0,
                    10.0 + offset,
                    20.0 + offset,
                    3.0,
                    4.0,
                    30.0 + offset,
                    40.0 + offset,
                ],
            )
            .unwrap(),
            TimeBase::new(
                SampleRate::try_from(48_000).unwrap(),
                NonZeroU32::new(32).unwrap(),
            ),
        )
    }

    #[test]
    fn every_control_preserves_the_body_prefix() {
        let inputs = [latent(0.0), latent(100.0)];
        for control in ResidualSplitControl::ALL {
            let outputs = apply_control(layout(), control, &inputs).unwrap();
            for (input, output) in inputs.iter().zip(outputs) {
                for frame in 0..input.repr().frames() {
                    assert_eq!(
                        &output.repr().frame(frame)[..layout().body_dim()],
                        &input.repr().frame(frame)[..layout().body_dim()]
                    );
                }
            }
        }
    }

    #[test]
    fn controls_only_transform_the_residual_suffix() {
        let inputs = [latent(0.0), latent(100.0)];
        let zero = apply_control(layout(), ResidualSplitControl::ZeroResidual, &inputs).unwrap();
        assert_eq!(zero[0].repr().frame(0), &[1.0, 2.0, 0.0, 0.0]);

        let mean = apply_control(
            layout(),
            ResidualSplitControl::TemporalMeanResidual,
            &inputs,
        )
        .unwrap();
        assert_eq!(
            mean[0].repr().values(),
            &[1.0, 2.0, 20.0, 30.0, 3.0, 4.0, 20.0, 30.0]
        );

        let rotate = apply_control(
            layout(),
            ResidualSplitControl::RotateResidualDimensions,
            &inputs,
        )
        .unwrap();
        assert_eq!(rotate[0].repr().frame(0), &[1.0, 2.0, 20.0, 10.0]);

        let mismatch =
            apply_control(layout(), ResidualSplitControl::NextWindowResidual, &inputs).unwrap();
        assert_eq!(mismatch[0].repr().frame(0), &[1.0, 2.0, 110.0, 120.0]);
    }

    #[test]
    fn shared_layout_and_single_window_mismatch_are_rejected() {
        assert!(ResidualSplitLayout::from_encoder_layout(EncoderLatentLayout::Shared, 4).is_err());
        assert!(
            apply_control(
                layout(),
                ResidualSplitControl::NextWindowResidual,
                &[latent(0.0)]
            )
            .is_err()
        );
    }
}
