use burn::prelude::*;
use helena::{ChannelLayout, Error, Result};
use helena_dsp::HaarNormalizationFingerprint;
use serde::{Deserialize, Serialize};

use crate::causal::{
    CausalConv1dConfig, CausalConvUp1dConfig, CausalStack, CausalStackCache, StackLayer,
};
use crate::vae::CausalResBlockConfig;

use super::{
    BAND_CODE_CHANNELS, BandCodeSet, HighBand, HighMidBand, LowBand, LowMidBand, OwnedBandTensor,
};

mod carrier;
mod checkpoint;

pub use carrier::{
    CARRIER_HAAR_FEATURES_PER_CHANNEL, HaarDetailCarrierFeatureBatch, HaarDetailCarrierFeatures,
};
pub use checkpoint::{
    HAAR_DETAIL_ADAPTER_META_FILE, HAAR_DETAIL_ADAPTER_SIDECAR_SCHEMA,
    HaarDetailAdapterCheckpointMeta, HaarDetailAdapterSource, load_haar_detail_adapter,
    load_haar_detail_adapter_with_weights_fingerprint,
};

/// Waveform samples represented by one accepted VAE latent frame.
pub const DETAIL_ADAPTER_INPUT_STRIDE: usize = 32;
/// Waveform samples represented by one Haar detail code frame.
pub const DETAIL_ADAPTER_OUTPUT_STRIDE: usize = 16;
/// Haar code frames emitted for each VAE latent frame.
pub const DETAIL_ADAPTER_CLOCK_EXPANSION: usize =
    DETAIL_ADAPTER_INPUT_STRIDE / DETAIL_ADAPTER_OUTPUT_STRIDE;

const HIDDEN_CHANNELS: usize = 16;
const KERNEL_SIZE: usize = 3;
const DILATIONS: [usize; 2] = [1, 2];

/// A VAE latent sequence with its waveform extent fixed to the accepted clock.
#[derive(Debug, Clone)]
pub struct HaarDetailAdapterInput {
    waveform_samples: usize,
    latent: Tensor<3>,
    carrier_haar: Option<HaarDetailCarrierFeatures>,
}

impl HaarDetailAdapterInput {
    /// Bind `[batch, latent_dim, frames]` to a positive stride-32 waveform extent.
    pub fn new(waveform_samples: usize, latent: Tensor<3>) -> Result<Self> {
        let [batch, latent_dim, frames] = latent.dims();
        if batch == 0 || latent_dim == 0 || frames == 0 {
            return Err(Error::validation(
                "detail adapter input batch, latent width, and frames must be positive",
            ));
        }
        if waveform_samples == 0 || !waveform_samples.is_multiple_of(DETAIL_ADAPTER_INPUT_STRIDE) {
            return Err(Error::validation(format!(
                "detail adapter waveform extent must be a positive multiple of {DETAIL_ADAPTER_INPUT_STRIDE} samples"
            )));
        }
        let expected_frames = waveform_samples / DETAIL_ADAPTER_INPUT_STRIDE;
        if frames != expected_frames {
            return Err(Error::shape(
                vec![batch, latent_dim, expected_frames],
                vec![batch, latent_dim, frames],
            ));
        }
        Ok(Self {
            waveform_samples,
            latent,
            carrier_haar: None,
        })
    }

    /// Bind the latent and complete carrier-derived Haar feature set.
    pub fn with_carrier_haar(
        waveform_samples: usize,
        latent: Tensor<3>,
        carrier_haar: HaarDetailCarrierFeatures,
    ) -> Result<Self> {
        let mut input = Self::new(waveform_samples, latent)?;
        if input.batch() != 1 {
            return Err(Error::validation(
                "carrier-Haar detail adapter input currently requires one example",
            ));
        }
        carrier_haar.validate_latent(waveform_samples, &input.latent)?;
        input.carrier_haar = Some(carrier_haar);
        Ok(input)
    }

    /// Exact waveform extent represented by this sequence or stream chunk.
    pub const fn waveform_samples(&self) -> usize {
        self.waveform_samples
    }

    /// Shared batch size.
    pub fn batch(&self) -> usize {
        self.latent.dims()[0]
    }

    /// Latent coordinate width.
    pub fn latent_dim(&self) -> usize {
        self.latent.dims()[1]
    }

    /// VAE-clock frame count.
    pub fn frames(&self) -> usize {
        self.latent.dims()[2]
    }

    fn into_parts(self) -> (Tensor<3>, Option<HaarDetailCarrierFeatures>) {
        (self.latent, self.carrier_haar)
    }
}

/// Deterministic information path admitted to a Haar detail adapter.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HaarDetailAdapterInputPath {
    /// Preserve the accepted stride-32 posterior-mean input.
    #[default]
    LatentOnly,
    /// Add band-local normalized Haar features from the accepted carrier.
    CarrierHaar,
    /// Add a band-local causal history of normalized carrier Haar features.
    CarrierHaarHistory,
    /// Add a nonlinear band-local causal tower over normalized carrier Haar features.
    CarrierHaarCausalTower,
}

impl HaarDetailAdapterInputPath {
    fn is_latent_only(path: &Self) -> bool {
        *path == Self::LatentOnly
    }

    /// Whether this path requires the complete carrier Haar feature capability.
    pub const fn requires_carrier_haar(self) -> bool {
        matches!(
            self,
            Self::CarrierHaar | Self::CarrierHaarHistory | Self::CarrierHaarCausalTower
        )
    }
}

/// Fixed topology of the first causal VAE-latent to Haar-code adapter.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaarDetailAdapterConfig {
    latent_dim: usize,
    output_layout: ChannelLayout,
    #[serde(
        default,
        skip_serializing_if = "HaarDetailAdapterInputPath::is_latent_only"
    )]
    input_path: HaarDetailAdapterInputPath,
}

impl HaarDetailAdapterConfig {
    /// Bind the fixed adapter topology to one VAE latent width and audio layout.
    pub const fn new(latent_dim: usize, output_layout: ChannelLayout) -> Self {
        Self {
            latent_dim,
            output_layout,
            input_path: HaarDetailAdapterInputPath::LatentOnly,
        }
    }

    /// Select a deterministic carrier-derived feature path.
    pub const fn with_input_path(mut self, input_path: HaarDetailAdapterInputPath) -> Self {
        self.input_path = input_path;
        self
    }

    /// Accepted VAE latent width.
    pub const fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    /// Audio layout represented by each predicted Haar code set.
    pub const fn output_layout(&self) -> ChannelLayout {
        self.output_layout
    }

    /// Deterministic information presented to each band predictor.
    pub const fn input_path(&self) -> HaarDetailAdapterInputPath {
        self.input_path
    }

    /// Validate fixed topology and resource bounds before allocation.
    pub fn validate(&self) -> Result<()> {
        if self.latent_dim == 0 {
            return Err(Error::validation(
                "detail adapter latent width must be positive",
            ));
        }
        input_config(self.latent_dim).validate()?;
        for dilation in DILATIONS {
            residual_config(dilation).validate()?;
        }
        upsample_config().validate()?;
        output_config(self.output_layout).validate_zero_initialization()?;
        carrier::validate_input_path(self.input_path, self.output_layout)?;
        Ok(())
    }

    /// Initialize four independent band-owned adapters.
    pub fn try_init(
        &self,
        normalization: HaarNormalizationFingerprint,
        device: &Device,
    ) -> Result<HaarDetailAdapter> {
        self.try_init_with_output(normalization, device, true)
    }

    fn try_init_with_output(
        &self,
        normalization: HaarNormalizationFingerprint,
        device: &Device,
        zero_output: bool,
    ) -> Result<HaarDetailAdapter> {
        self.validate()?;
        Ok(HaarDetailAdapter {
            low: try_init_band(self.latent_dim, self.output_layout, device, zero_output)?,
            low_mid: try_init_band(self.latent_dim, self.output_layout, device, zero_output)?,
            high_mid: try_init_band(self.latent_dim, self.output_layout, device, zero_output)?,
            high: try_init_band(self.latent_dim, self.output_layout, device, zero_output)?,
            carrier_haar: self
                .input_path
                .requires_carrier_haar()
                .then(|| {
                    carrier::CarrierHaarAdapter::try_init(
                        self.input_path,
                        self.output_layout,
                        device,
                        zero_output,
                    )
                })
                .transpose()?,
            config: self.clone(),
            normalization,
        })
    }

    #[cfg(test)]
    fn try_init_active_output(
        &self,
        normalization: HaarNormalizationFingerprint,
        device: &Device,
    ) -> Result<HaarDetailAdapter> {
        self.try_init_with_output(normalization, device, false)
    }
}

fn input_config(latent_dim: usize) -> CausalConv1dConfig {
    CausalConv1dConfig::new(latent_dim, HIDDEN_CHANNELS, 1).with_bias(false)
}

fn residual_config(dilation: usize) -> CausalResBlockConfig {
    CausalResBlockConfig::new(HIDDEN_CHANNELS)
        .with_kernel_size(KERNEL_SIZE)
        .with_dilation(dilation)
        .with_bias(false)
}

fn upsample_config() -> CausalConvUp1dConfig {
    CausalConvUp1dConfig::new(
        HIDDEN_CHANNELS,
        HIDDEN_CHANNELS,
        KERNEL_SIZE,
        DETAIL_ADAPTER_CLOCK_EXPANSION,
    )
    .with_bias(false)
}

fn output_config(layout: ChannelLayout) -> CausalConv1dConfig {
    CausalConv1dConfig::new(HIDDEN_CHANNELS, BAND_CODE_CHANNELS * layout.channels(), 1)
        .with_bias(false)
}

fn try_init_band(
    latent_dim: usize,
    output_layout: ChannelLayout,
    device: &Device,
    zero_output: bool,
) -> Result<CausalStack> {
    let mut layers = Vec::with_capacity(3 + DILATIONS.len());
    layers.push(StackLayer::Conv(input_config(latent_dim).try_init(device)?));
    for dilation in DILATIONS {
        layers.push(StackLayer::ResBlock(
            residual_config(dilation).try_init(device)?,
        ));
    }
    layers.push(StackLayer::Up(upsample_config().try_init(device)?));
    let output = if zero_output {
        output_config(output_layout).try_init_zeroed(device)?
    } else {
        output_config(output_layout).try_init(device)?
    };
    layers.push(StackLayer::Conv(output));
    Ok(CausalStack::new(layers))
}

/// Four independent causal adapters from one VAE latent to band-owned Haar codes.
///
/// Every band output starts at exact zero, so an untrained adapter requests the
/// decoder's zero-detail baseline rather than an arbitrary residual.
#[derive(Module, Debug)]
pub struct HaarDetailAdapter {
    low: CausalStack,
    low_mid: CausalStack,
    high_mid: CausalStack,
    high: CausalStack,
    carrier_haar: Option<carrier::CarrierHaarAdapter>,
    #[module(skip)]
    config: HaarDetailAdapterConfig,
    #[module(skip)]
    normalization: HaarNormalizationFingerprint,
}

impl HaarDetailAdapter {
    fn validate_input(&self, input: &HaarDetailAdapterInput) -> Result<()> {
        if input.latent_dim() != self.config.latent_dim {
            return Err(Error::shape(
                vec![self.config.latent_dim],
                vec![input.latent_dim()],
            ));
        }
        match (
            self.config.input_path.requires_carrier_haar(),
            input.carrier_haar.as_ref(),
        ) {
            (false, None) => {}
            (true, Some(features)) => {
                if features.layout() != self.config.output_layout
                    || features.normalization() != self.normalization
                {
                    return Err(Error::validation(
                        "carrier Haar features do not match adapter layout or normalization",
                    ));
                }
            }
            (false, Some(_)) => {
                return Err(Error::validation(
                    "latent-only detail adapter rejects carrier Haar features",
                ));
            }
            (true, None) => {
                return Err(Error::validation(
                    "carrier-Haar detail adapter requires carrier Haar features",
                ));
            }
        }
        super::band::validate_stacks(
            [&self.low, &self.low_mid, &self.high_mid, &self.high],
            &input.latent,
        )?;
        if let Some(carrier) = &self.carrier_haar {
            carrier.validate_placement(&input.latent)?;
        }
        Ok(())
    }

    fn reshape_band_output(&self, output: Tensor<3>) -> Result<Tensor<3>> {
        let [batch, coordinates, frames] = output.dims();
        let channels = self.config.output_layout.channels();
        let expected_coordinates = channels * BAND_CODE_CHANNELS;
        if coordinates != expected_coordinates {
            return Err(Error::shape(
                vec![batch, expected_coordinates, frames],
                vec![batch, coordinates, frames],
            ));
        }
        let output_batch = batch
            .checked_mul(channels)
            .ok_or_else(|| Error::validation("detail adapter output batch overflows usize"))?;
        Ok(output.reshape([output_batch, BAND_CODE_CHANNELS, frames]))
    }

    /// Exact validated topology that constructed this adapter.
    pub const fn config(&self) -> &HaarDetailAdapterConfig {
        &self.config
    }

    /// Haar normalization identity attached to every emitted code group.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Predict two band-owned Haar code frames per VAE latent frame.
    pub fn forward(&self, input: HaarDetailAdapterInput) -> Result<BandCodeSet> {
        self.validate_input(&input)?;
        let waveform_samples = input.waveform_samples;
        let (latent, carrier_haar) = input.into_parts();
        let mut outputs = [
            self.low.forward_prevalidated(latent.clone()),
            self.low_mid.forward_prevalidated(latent.clone()),
            self.high_mid.forward_prevalidated(latent.clone()),
            self.high.forward_prevalidated(latent),
        ];
        if let (Some(adapter), Some(features)) = (&self.carrier_haar, carrier_haar) {
            for (output, contribution) in outputs.iter_mut().zip(adapter.forward(features)) {
                *output = output.clone() + contribution;
            }
        }
        let [low, low_mid, high_mid, high] = outputs.map(|output| self.reshape_band_output(output));
        BandCodeSet::from_bands(
            super::HaarDetailProbeConfig::two_channel_v1(),
            waveform_samples,
            self.normalization,
            OwnedBandTensor::<LowBand>::new(low?),
            OwnedBandTensor::<LowMidBand>::new(low_mid?),
            OwnedBandTensor::<HighMidBand>::new(high_mid?),
            OwnedBandTensor::<HighBand>::new(high?),
        )
    }

    /// Mint bounded, branded state for one streaming adapter instance.
    pub fn empty_cache(&self, batch: usize, device: &Device) -> HaarDetailAdapterCache {
        let dtype = self.low.cache_dtype(device);
        HaarDetailAdapterCache {
            low: self.low.empty_cache_with_dtype(batch, device, dtype),
            low_mid: self.low_mid.empty_cache_with_dtype(batch, device, dtype),
            high_mid: self.high_mid.empty_cache_with_dtype(batch, device, dtype),
            high: self.high.empty_cache_with_dtype(batch, device, dtype),
            carrier_haar: self
                .carrier_haar
                .as_ref()
                .map(|adapter| adapter.empty_cache(batch, device, dtype)),
            batch,
        }
    }

    /// Predict codes for one positive latent chunk.
    ///
    /// Concatenated outputs are bit-exact with [`forward`](Self::forward).
    pub fn forward_streaming(
        &self,
        cache: &mut HaarDetailAdapterCache,
        input: HaarDetailAdapterInput,
    ) -> Result<BandCodeSet> {
        self.validate_input(&input)?;
        if input.batch() != cache.batch {
            return Err(Error::shape(vec![cache.batch], vec![input.batch()]));
        }
        let waveform_samples = input.waveform_samples;
        let (latent, carrier_haar) = input.into_parts();
        let mut outputs = [
            self.low.forward_streaming(&mut cache.low, latent.clone())?,
            self.low_mid
                .forward_streaming(&mut cache.low_mid, latent.clone())?,
            self.high_mid
                .forward_streaming(&mut cache.high_mid, latent.clone())?,
            self.high.forward_streaming(&mut cache.high, latent)?,
        ];
        match (
            self.carrier_haar.as_ref(),
            cache.carrier_haar.as_mut(),
            carrier_haar,
        ) {
            (Some(adapter), Some(cache), Some(features)) => {
                for (output, contribution) in outputs
                    .iter_mut()
                    .zip(adapter.forward_streaming(cache, features)?)
                {
                    *output = output.clone() + contribution;
                }
            }
            (None, None, None) => {}
            _ => {
                return Err(Error::validation(
                    "detail adapter carrier-Haar cache state does not match its input path",
                ));
            }
        }
        let [low, low_mid, high_mid, high] = outputs.map(|output| self.reshape_band_output(output));
        BandCodeSet::from_bands(
            super::HaarDetailProbeConfig::two_channel_v1(),
            waveform_samples,
            self.normalization,
            OwnedBandTensor::<LowBand>::new(low?),
            OwnedBandTensor::<LowMidBand>::new(low_mid?),
            OwnedBandTensor::<HighMidBand>::new(high_mid?),
            OwnedBandTensor::<HighBand>::new(high?),
        )
    }
}

/// Per-stream state for [`HaarDetailAdapter`].
#[derive(Debug, Clone)]
pub struct HaarDetailAdapterCache {
    low: CausalStackCache,
    low_mid: CausalStackCache,
    high_mid: CausalStackCache,
    high: CausalStackCache,
    carrier_haar: Option<carrier::CarrierHaarAdapterCache>,
    batch: usize,
}

impl HaarDetailAdapterCache {
    /// Reset all band-local state to stream start. Idempotent.
    pub fn reset(&mut self) {
        self.low.reset();
        self.low_mid.reset();
        self.high_mid.reset();
        self.high.reset();
        if let Some(cache) = &mut self.carrier_haar {
            cache.reset();
        }
    }
}

#[cfg(test)]
mod tests;
