use helena::{Error, Result};
use helena_infer::LatentControlSurface;

use crate::commands::VaePreviewPath;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PreviewPathPlan {
    Center,
    SweepAxis { axis: usize },
    LoopAxis { axis: usize },
}

impl PreviewPathPlan {
    pub(super) fn resolve(
        path: VaePreviewPath,
        axis: Option<usize>,
        surface: &LatentControlSurface,
    ) -> Result<Self> {
        match path {
            VaePreviewPath::Center => {
                if axis.is_some() {
                    return Err(Error::validation(
                        "preview axis is only valid for axis-based preview paths",
                    ));
                }
                Ok(Self::Center)
            }
            VaePreviewPath::SweepAxis => Ok(Self::SweepAxis {
                axis: resolve_axis(axis, surface)?,
            }),
            VaePreviewPath::LoopAxis => Ok(Self::LoopAxis {
                axis: resolve_axis(axis, surface)?,
            }),
        }
    }

    pub(super) const fn axis(self) -> Option<usize> {
        match self {
            Self::Center => None,
            Self::SweepAxis { axis } | Self::LoopAxis { axis } => Some(axis),
        }
    }

    pub(super) const fn label(self) -> &'static str {
        match self {
            Self::Center => "center",
            Self::SweepAxis { .. } => "sweep-axis",
            Self::LoopAxis { .. } => "loop-axis",
        }
    }

    pub(super) fn filename(self) -> String {
        match self {
            Self::Center => "center.wav".to_owned(),
            Self::SweepAxis { axis } => format!("sweep-axis-{axis:06}.wav"),
            Self::LoopAxis { axis } => format!("loop-axis-{axis:06}.wav"),
        }
    }
}

fn resolve_axis(axis: Option<usize>, surface: &LatentControlSurface) -> Result<usize> {
    let axis = axis.unwrap_or(0);
    if axis >= surface.control_dim() {
        return Err(Error::validation(format!(
            "preview axis {axis} is out of range for control_dim {}",
            surface.control_dim()
        )));
    }
    Ok(axis)
}
