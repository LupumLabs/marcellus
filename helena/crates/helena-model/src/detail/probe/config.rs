use burn::tensor::Device;
use helena::{Error, Result};
use helena_dsp::{HAAR_DECIMATION, HaarNormalizationFingerprint};
use serde::{Deserialize, Serialize};

use super::{BandAutoencoder, HaarDetailProbe};
use crate::detail::{
    BAND_CODE_DECIMATION, DETAIL_PROBE_DELAY_SAMPLES, DETAIL_PROBE_RECEPTIVE_SAMPLES,
    DETAIL_PROBE_STAGE_CONTEXT_BLOCKS,
};

/// Versioned per-band code topology for a Haar detail probe.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HaarDetailProbeTopology {
    /// Compress four consecutive band coefficients into two code coordinates.
    #[default]
    TwoChannelV1,
    /// Preserve four code coordinates for each four-coefficient band block.
    FourChannelV1,
}

impl HaarDetailProbeTopology {
    fn is_default(topology: &Self) -> bool {
        *topology == Self::TwoChannelV1
    }

    /// Code coordinates emitted per band and frame.
    pub const fn code_channels(self) -> usize {
        match self {
            Self::TwoChannelV1 => 2,
            Self::FourChannelV1 => 4,
        }
    }
}

/// Complete topology identity for one Haar detail probe.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaarDetailProbeConfig {
    #[serde(default, skip_serializing_if = "HaarDetailProbeTopology::is_default")]
    topology: HaarDetailProbeTopology,
}

impl HaarDetailProbeConfig {
    /// The historical two-channel bottleneck topology.
    pub const fn two_channel_v1() -> Self {
        Self {
            topology: HaarDetailProbeTopology::TwoChannelV1,
        }
    }

    /// A matched four-channel topology with no other architectural changes.
    pub const fn four_channel_v1() -> Self {
        Self {
            topology: HaarDetailProbeTopology::FourChannelV1,
        }
    }

    /// Versioned topology selected by this config.
    pub const fn topology(self) -> HaarDetailProbeTopology {
        self.topology
    }

    /// Code coordinates emitted per band and frame.
    pub const fn code_channels(self) -> usize {
        self.topology.code_channels()
    }

    /// Initialize four independent autoencoders for the selected topology.
    pub fn try_init(
        &self,
        normalization: HaarNormalizationFingerprint,
        device: &Device,
    ) -> Result<HaarDetailProbe> {
        let low = BandAutoencoder::try_init(self.code_channels(), device)?;
        let low_mid = BandAutoencoder::try_init(self.code_channels(), device)?;
        let high_mid = BandAutoencoder::try_init(self.code_channels(), device)?;
        let high = BandAutoencoder::try_init(self.code_channels(), device)?;
        Ok(HaarDetailProbe {
            low,
            low_mid,
            high_mid,
            high,
            config: *self,
            normalization,
        })
    }

    /// Code frames emitted for an aligned waveform length.
    pub fn code_frames(&self, waveform_samples: usize) -> Result<usize> {
        if waveform_samples == 0 || !waveform_samples.is_multiple_of(self.block_samples()) {
            return Err(Error::validation(format!(
                "detail probe waveform length must be a positive multiple of {} samples",
                self.block_samples()
            )));
        }
        Ok(waveform_samples / self.block_samples())
    }

    /// Waveform samples represented by one code frame.
    pub const fn block_samples(&self) -> usize {
        HAAR_DECIMATION * BAND_CODE_DECIMATION
    }

    /// Total code coordinates across all four bands for one code frame.
    pub const fn total_code_channels(&self) -> usize {
        4 * self.code_channels()
    }

    /// Prior code frames required to reproduce one decoder suffix exactly.
    pub const fn decoder_context_frames(&self) -> usize {
        DETAIL_PROBE_STAGE_CONTEXT_BLOCKS
    }

    /// Full encoder-decoder receptive field in waveform samples.
    pub const fn receptive_samples(&self) -> usize {
        DETAIL_PROBE_RECEPTIVE_SAMPLES
    }

    /// Bounded analysis and block-buffering delay in waveform samples.
    pub const fn delay_samples(&self) -> usize {
        DETAIL_PROBE_DELAY_SAMPLES
    }
}
