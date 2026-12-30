use helena::{Error, Result};
use helena_dsp::{HAAR_BANDS, HaarBand};
use helena_model::BandCodeSet;

use crate::vae::tensor_vec;

/// Checked host view of one predicted and teacher code group.
#[derive(Clone, Copy, Debug)]
pub struct HaarDetailBandCodePair<'a> {
    predicted: &'a [f32],
    teacher: &'a [f32],
}

impl<'a> HaarDetailBandCodePair<'a> {
    /// Adapter-predicted normalized code values.
    pub const fn predicted(self) -> &'a [f32] {
        self.predicted
    }

    /// Frozen-teacher normalized code values.
    pub const fn teacher(self) -> &'a [f32] {
        self.teacher
    }
}

/// One waveform window's shape-checked adapter and frozen-teacher codes.
#[derive(Debug)]
pub struct HaarDetailCodePair {
    original_len: usize,
    channels: usize,
    frames: usize,
    predicted: [Vec<f32>; HAAR_BANDS],
    teacher: [Vec<f32>; HAAR_BANDS],
}

impl HaarDetailCodePair {
    /// Exact waveform samples represented by both code sets.
    pub const fn original_len(&self) -> usize {
        self.original_len
    }

    /// Audio channels represented as independent code batch lanes.
    pub const fn channels(&self) -> usize {
        self.channels
    }

    /// Stride-16 code frames in every band.
    pub const fn frames(&self) -> usize {
        self.frames
    }

    /// Borrow the checked predicted and teacher values for one band.
    pub fn band(&self, band: HaarBand) -> HaarDetailBandCodePair<'_> {
        HaarDetailBandCodePair {
            predicted: &self.predicted[band.index()],
            teacher: &self.teacher[band.index()],
        }
    }
}

pub(super) fn code_pair(
    predicted: &BandCodeSet,
    teacher: &BandCodeSet,
) -> Result<HaarDetailCodePair> {
    if predicted.normalization() != teacher.normalization()
        || predicted.original_len() != teacher.original_len()
        || predicted.batch() != teacher.batch()
        || predicted.frames() != teacher.frames()
    {
        return Err(Error::validation(
            "adapter prediction and teacher codes must share normalization and shape",
        ));
    }
    let original_len = predicted.original_len();
    let channels = predicted.batch();
    let frames = predicted.frames();
    let export = |codes: &BandCodeSet, label: &str| -> Result<[Vec<f32>; HAAR_BANDS]> {
        Ok([
            tensor_vec(codes.low().tensor().clone(), &format!("{label} low codes"))?,
            tensor_vec(
                codes.low_mid().tensor().clone(),
                &format!("{label} low-mid codes"),
            )?,
            tensor_vec(
                codes.high_mid().tensor().clone(),
                &format!("{label} high-mid codes"),
            )?,
            tensor_vec(
                codes.high().tensor().clone(),
                &format!("{label} high codes"),
            )?,
        ])
    };
    Ok(HaarDetailCodePair {
        original_len,
        channels,
        frames,
        predicted: export(predicted, "adapter prediction")?,
        teacher: export(teacher, "teacher")?,
    })
}
