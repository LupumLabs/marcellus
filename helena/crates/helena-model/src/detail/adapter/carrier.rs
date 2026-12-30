use burn::prelude::*;
use helena::{ChannelLayout, Error, Result};
use helena_dsp::{
    HAAR_BANDS, HaarBand, HaarFilterbank, HaarNormalization, HaarNormalizationFingerprint,
};

use crate::causal::{
    CausalConv1d, CausalConv1dCache, CausalConv1dConfig, CausalStack, CausalStackCache, StackLayer,
};
use crate::vae::CausalResBlockConfig;

use super::{BAND_CODE_CHANNELS, HaarDetailAdapterInputPath};
use crate::detail::DETAIL_PROBE_STAGE_CONTEXT_BLOCKS;

/// Carrier Haar coefficients retained per channel and stride-16 feature frame.
pub const CARRIER_HAAR_FEATURES_PER_CHANNEL: usize = 4;

/// Carrier code frames visible to the causal-history projection.
///
/// The current frame plus the accepted Haar encoder's causal context.
pub const CARRIER_HAAR_HISTORY_FRAMES: usize = 1 + DETAIL_PROBE_STAGE_CONTEXT_BLOCKS;

const TOWER_HIDDEN_CHANNELS: usize = 16;
const TOWER_KERNEL_SIZE: usize = 3;
const TOWER_DILATIONS: [usize; 2] = [1, 2];
pub(super) const CARRIER_HAAR_TOWER_RECEPTIVE_FRAMES: usize =
    1 + (TOWER_KERNEL_SIZE - 1) * (TOWER_DILATIONS[0] + TOWER_DILATIONS[1]);
const _: () = assert!(CARRIER_HAAR_TOWER_RECEPTIVE_FRAMES == CARRIER_HAAR_HISTORY_FRAMES);

/// Host-owned, normalized Haar features derived from an accepted carrier waveform.
#[derive(Clone, Debug)]
pub struct HaarDetailCarrierFeatureBatch {
    waveform_samples: usize,
    layout: ChannelLayout,
    normalization: HaarNormalizationFingerprint,
    bands: [Vec<f32>; HAAR_BANDS],
}

impl HaarDetailCarrierFeatureBatch {
    /// Analyze one interleaved carrier without changing its samples.
    pub fn analyze(
        layout: ChannelLayout,
        interleaved: &[f32],
        normalization: &HaarNormalization,
    ) -> Result<Self> {
        let channels = layout.channels();
        if interleaved.is_empty() || !interleaved.len().is_multiple_of(channels) {
            return Err(Error::validation(
                "carrier Haar features require a non-empty whole-frame waveform",
            ));
        }
        let waveform_samples = interleaved.len() / channels;
        if !waveform_samples.is_multiple_of(super::DETAIL_ADAPTER_INPUT_STRIDE) {
            return Err(Error::validation(format!(
                "carrier Haar feature length must be a multiple of {} samples",
                super::DETAIL_ADAPTER_INPUT_STRIDE
            )));
        }
        if let Some(index) = interleaved.iter().position(|value| !value.is_finite()) {
            return Err(Error::validation(format!(
                "carrier Haar feature input is non-finite at interleaved index {index}"
            )));
        }

        let frames = waveform_samples / super::DETAIL_ADAPTER_OUTPUT_STRIDE;
        let width = channels
            .checked_mul(CARRIER_HAAR_FEATURES_PER_CHANNEL)
            .ok_or_else(|| Error::validation("carrier Haar feature width overflows usize"))?;
        let values = width
            .checked_mul(frames)
            .ok_or_else(|| Error::validation("carrier Haar feature size overflows usize"))?;
        let mut bands: [Vec<f32>; HAAR_BANDS] = std::array::from_fn(|_| Vec::with_capacity(values));

        for channel in 0..channels {
            let samples = interleaved
                .iter()
                .skip(channel)
                .step_by(channels)
                .copied()
                .collect::<Vec<_>>();
            let analyzed = HaarFilterbank::analyze(&samples);
            let normalized = normalization.normalize(&analyzed).map_err(|error| {
                Error::validation(format!("carrier Haar normalization failed: {error}"))
            })?;
            for band in [
                HaarBand::Low,
                HaarBand::LowMid,
                HaarBand::HighMid,
                HaarBand::High,
            ] {
                let coefficients = normalized.band(band);
                if coefficients.len() != frames * CARRIER_HAAR_FEATURES_PER_CHANNEL {
                    return Err(Error::shape(
                        vec![frames, CARRIER_HAAR_FEATURES_PER_CHANNEL],
                        vec![coefficients.len()],
                    ));
                }
                for phase in 0..CARRIER_HAAR_FEATURES_PER_CHANNEL {
                    bands[band.index()].extend(
                        coefficients
                            .iter()
                            .skip(phase)
                            .step_by(CARRIER_HAAR_FEATURES_PER_CHANNEL),
                    );
                }
            }
        }

        Ok(Self {
            waveform_samples,
            layout,
            normalization: normalization.fingerprint(),
            bands,
        })
    }

    /// Exact waveform samples represented per audio channel.
    pub const fn waveform_samples(&self) -> usize {
        self.waveform_samples
    }

    /// Audio layout whose channels occupy disjoint feature coordinates.
    pub const fn layout(&self) -> ChannelLayout {
        self.layout
    }

    /// Normalization identity applied to every carrier band.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Stride-16 feature frames.
    pub const fn frames(&self) -> usize {
        self.waveform_samples / super::DETAIL_ADAPTER_OUTPUT_STRIDE
    }

    /// Coordinate-major normalized values for one carrier band.
    pub fn band(&self, band: HaarBand) -> &[f32] {
        &self.bands[band.index()]
    }

    /// Move the checked host features onto one backend.
    pub fn into_tensors(self, device: &Device) -> HaarDetailCarrierFeatures {
        let shape = [
            1,
            self.layout.channels() * CARRIER_HAAR_FEATURES_PER_CHANNEL,
            self.frames(),
        ];
        let mut bands = self.bands.into_iter();
        HaarDetailCarrierFeatures {
            waveform_samples: self.waveform_samples,
            layout: self.layout,
            normalization: self.normalization,
            low: Tensor::from_data(TensorData::new(bands.next().unwrap(), shape), device),
            low_mid: Tensor::from_data(TensorData::new(bands.next().unwrap(), shape), device),
            high_mid: Tensor::from_data(TensorData::new(bands.next().unwrap(), shape), device),
            high: Tensor::from_data(TensorData::new(bands.next().unwrap(), shape), device),
        }
    }
}

/// Device-resident carrier features with complete band and clock identity.
#[derive(Clone, Debug)]
pub struct HaarDetailCarrierFeatures {
    waveform_samples: usize,
    layout: ChannelLayout,
    normalization: HaarNormalizationFingerprint,
    low: Tensor<3>,
    low_mid: Tensor<3>,
    high_mid: Tensor<3>,
    high: Tensor<3>,
}

impl HaarDetailCarrierFeatures {
    pub(super) const fn layout(&self) -> ChannelLayout {
        self.layout
    }

    pub(super) const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    pub(super) fn validate_latent(
        &self,
        waveform_samples: usize,
        latent: &Tensor<3>,
    ) -> Result<()> {
        if self.waveform_samples != waveform_samples {
            return Err(Error::validation(
                "carrier Haar features do not match the latent waveform extent",
            ));
        }
        let expected = [
            latent.dims()[0],
            self.layout.channels() * CARRIER_HAAR_FEATURES_PER_CHANNEL,
            waveform_samples / super::DETAIL_ADAPTER_OUTPUT_STRIDE,
        ];
        for tensor in [&self.low, &self.low_mid, &self.high_mid, &self.high] {
            if tensor.dims() != expected {
                return Err(Error::shape(expected.to_vec(), tensor.dims().to_vec()));
            }
            crate::detail::band::validate_placement(
                latent,
                tensor,
                "carrier Haar features and latent",
            )?;
        }
        Ok(())
    }

    pub(super) fn into_bands(self) -> [Tensor<3>; HAAR_BANDS] {
        [self.low, self.low_mid, self.high_mid, self.high]
    }
}

#[derive(Module, Debug)]
pub(super) struct CarrierHaarAdapter {
    low: CausalConv1d,
    low_mid: CausalConv1d,
    high_mid: CausalConv1d,
    high: CausalConv1d,
    tower: Option<CarrierHaarTower>,
}

impl CarrierHaarAdapter {
    pub(super) fn try_init(
        input_path: HaarDetailAdapterInputPath,
        layout: ChannelLayout,
        device: &Device,
        zero_output: bool,
    ) -> Result<Self> {
        Ok(Self {
            low: try_init_band(input_path, layout, device, zero_output)?,
            low_mid: try_init_band(input_path, layout, device, zero_output)?,
            high_mid: try_init_band(input_path, layout, device, zero_output)?,
            high: try_init_band(input_path, layout, device, zero_output)?,
            tower: (input_path == HaarDetailAdapterInputPath::CarrierHaarCausalTower)
                .then(|| CarrierHaarTower::try_init(layout, device))
                .transpose()?,
        })
    }

    pub(super) fn validate_placement(&self, latent: &Tensor<3>) -> Result<()> {
        let device = latent.device();
        for projection in [&self.low, &self.low_mid, &self.high_mid, &self.high] {
            crate::validate_module_placement(projection, &device, latent.dtype())?;
        }
        if let Some(tower) = &self.tower {
            crate::detail::band::validate_stacks(
                [&tower.low, &tower.low_mid, &tower.high_mid, &tower.high],
                latent,
            )?;
        }
        Ok(())
    }

    pub(super) fn forward(&self, features: HaarDetailCarrierFeatures) -> [Tensor<3>; HAAR_BANDS] {
        let bands = features.into_bands();
        let [low, low_mid, high_mid, high] = match &self.tower {
            Some(tower) => tower.forward(bands),
            None => bands,
        };
        [
            self.low.forward_prevalidated(low),
            self.low_mid.forward_prevalidated(low_mid),
            self.high_mid.forward_prevalidated(high_mid),
            self.high.forward_prevalidated(high),
        ]
    }

    pub(super) fn empty_cache(
        &self,
        batch: usize,
        device: &Device,
        dtype: burn::tensor::DType,
    ) -> CarrierHaarAdapterCache {
        CarrierHaarAdapterCache {
            low: self.low.empty_cache_with_dtype(batch, device, dtype),
            low_mid: self.low_mid.empty_cache_with_dtype(batch, device, dtype),
            high_mid: self.high_mid.empty_cache_with_dtype(batch, device, dtype),
            high: self.high.empty_cache_with_dtype(batch, device, dtype),
            tower: self
                .tower
                .as_ref()
                .map(|tower| tower.empty_cache(batch, device, dtype)),
        }
    }

    pub(super) fn forward_streaming(
        &self,
        cache: &mut CarrierHaarAdapterCache,
        features: HaarDetailCarrierFeatures,
    ) -> Result<[Tensor<3>; HAAR_BANDS]> {
        let bands = features.into_bands();
        let [low, low_mid, high_mid, high] = match (&self.tower, &mut cache.tower) {
            (Some(tower), Some(cache)) => tower.forward_streaming(cache, bands)?,
            (None, None) => bands,
            _ => {
                return Err(Error::validation(
                    "carrier Haar tower cache state does not match its input path",
                ));
            }
        };
        Ok([
            self.low.forward_streaming(&mut cache.low, low)?,
            self.low_mid
                .forward_streaming(&mut cache.low_mid, low_mid)?,
            self.high_mid
                .forward_streaming(&mut cache.high_mid, high_mid)?,
            self.high.forward_streaming(&mut cache.high, high)?,
        ])
    }
}

#[derive(Module, Debug)]
struct CarrierHaarTower {
    low: CausalStack,
    low_mid: CausalStack,
    high_mid: CausalStack,
    high: CausalStack,
}

impl CarrierHaarTower {
    fn try_init(layout: ChannelLayout, device: &Device) -> Result<Self> {
        Ok(Self {
            low: try_init_tower_band(layout, device)?,
            low_mid: try_init_tower_band(layout, device)?,
            high_mid: try_init_tower_band(layout, device)?,
            high: try_init_tower_band(layout, device)?,
        })
    }

    fn forward(&self, bands: [Tensor<3>; HAAR_BANDS]) -> [Tensor<3>; HAAR_BANDS] {
        let [low, low_mid, high_mid, high] = bands;
        [
            self.low.forward_prevalidated(low),
            self.low_mid.forward_prevalidated(low_mid),
            self.high_mid.forward_prevalidated(high_mid),
            self.high.forward_prevalidated(high),
        ]
    }

    fn empty_cache(
        &self,
        batch: usize,
        device: &Device,
        dtype: burn::tensor::DType,
    ) -> CarrierHaarTowerCache {
        CarrierHaarTowerCache {
            low: self.low.empty_cache_with_dtype(batch, device, dtype),
            low_mid: self.low_mid.empty_cache_with_dtype(batch, device, dtype),
            high_mid: self.high_mid.empty_cache_with_dtype(batch, device, dtype),
            high: self.high.empty_cache_with_dtype(batch, device, dtype),
        }
    }

    fn forward_streaming(
        &self,
        cache: &mut CarrierHaarTowerCache,
        bands: [Tensor<3>; HAAR_BANDS],
    ) -> Result<[Tensor<3>; HAAR_BANDS]> {
        let [low, low_mid, high_mid, high] = bands;
        Ok([
            self.low.forward_streaming(&mut cache.low, low)?,
            self.low_mid
                .forward_streaming(&mut cache.low_mid, low_mid)?,
            self.high_mid
                .forward_streaming(&mut cache.high_mid, high_mid)?,
            self.high.forward_streaming(&mut cache.high, high)?,
        ])
    }
}

pub(super) fn validate_input_path(
    input_path: HaarDetailAdapterInputPath,
    layout: ChannelLayout,
) -> Result<()> {
    if input_path.requires_carrier_haar() {
        output_config(input_path, layout)?.validate_zero_initialization()?;
    }
    if input_path == HaarDetailAdapterInputPath::CarrierHaarCausalTower {
        tower_input_config(layout)?.validate()?;
        for dilation in TOWER_DILATIONS {
            tower_residual_config(dilation).validate()?;
        }
    }
    Ok(())
}

fn try_init_band(
    input_path: HaarDetailAdapterInputPath,
    layout: ChannelLayout,
    device: &Device,
    zero_output: bool,
) -> Result<CausalConv1d> {
    let config = output_config(input_path, layout)?;
    Ok(if zero_output {
        config.try_init_zeroed(device)?
    } else {
        config.try_init(device)?
    })
}

fn output_config(
    input_path: HaarDetailAdapterInputPath,
    layout: ChannelLayout,
) -> Result<CausalConv1dConfig> {
    let (input_channels, kernel_size) = match input_path {
        HaarDetailAdapterInputPath::LatentOnly => {
            return Err(Error::validation(
                "latent-only detail adapter has no carrier Haar projection",
            ));
        }
        HaarDetailAdapterInputPath::CarrierHaar => (carrier_feature_channels(layout)?, 1),
        HaarDetailAdapterInputPath::CarrierHaarHistory => (
            carrier_feature_channels(layout)?,
            CARRIER_HAAR_HISTORY_FRAMES,
        ),
        HaarDetailAdapterInputPath::CarrierHaarCausalTower => (TOWER_HIDDEN_CHANNELS, 1),
    };
    Ok(CausalConv1dConfig::new(
        input_channels,
        BAND_CODE_CHANNELS * layout.channels(),
        kernel_size,
    )
    .with_bias(false))
}

fn carrier_feature_channels(layout: ChannelLayout) -> Result<usize> {
    layout
        .channels()
        .checked_mul(CARRIER_HAAR_FEATURES_PER_CHANNEL)
        .ok_or_else(|| Error::validation("carrier Haar feature width overflows usize"))
}

fn tower_input_config(layout: ChannelLayout) -> Result<CausalConv1dConfig> {
    Ok(
        CausalConv1dConfig::new(carrier_feature_channels(layout)?, TOWER_HIDDEN_CHANNELS, 1)
            .with_bias(false),
    )
}

fn tower_residual_config(dilation: usize) -> CausalResBlockConfig {
    CausalResBlockConfig::new(TOWER_HIDDEN_CHANNELS)
        .with_kernel_size(TOWER_KERNEL_SIZE)
        .with_dilation(dilation)
        .with_bias(false)
}

fn try_init_tower_band(layout: ChannelLayout, device: &Device) -> Result<CausalStack> {
    let mut layers = Vec::with_capacity(1 + TOWER_DILATIONS.len());
    layers.push(StackLayer::Conv(
        tower_input_config(layout)?.try_init(device)?,
    ));
    for dilation in TOWER_DILATIONS {
        layers.push(StackLayer::ResBlock(
            tower_residual_config(dilation).try_init(device)?,
        ));
    }
    Ok(CausalStack::new(layers))
}

#[derive(Debug, Clone)]
pub(super) struct CarrierHaarAdapterCache {
    low: CausalConv1dCache,
    low_mid: CausalConv1dCache,
    high_mid: CausalConv1dCache,
    high: CausalConv1dCache,
    tower: Option<CarrierHaarTowerCache>,
}

impl CarrierHaarAdapterCache {
    pub(super) fn reset(&mut self) {
        self.low.reset();
        self.low_mid.reset();
        self.high_mid.reset();
        self.high.reset();
        if let Some(cache) = &mut self.tower {
            cache.reset();
        }
    }
}

#[derive(Debug, Clone)]
struct CarrierHaarTowerCache {
    low: CausalStackCache,
    low_mid: CausalStackCache,
    high_mid: CausalStackCache,
    high: CausalStackCache,
}

impl CarrierHaarTowerCache {
    fn reset(&mut self) {
        self.low.reset();
        self.low_mid.reset();
        self.high_mid.reset();
        self.high.reset();
    }
}
