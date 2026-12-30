use burn::prelude::*;
use helena::{Error, Result};
use helena_dsp::HaarNormalizationFingerprint;

use super::{
    BAND_CODE_DECIMATION, BandCodeSet, BandSignalSet, DILATIONS, HIDDEN_CHANNELS, KERNEL_SIZE,
    OwnedBandTensor,
};
use crate::causal::{CausalConv1dConfig, CausalStack, CausalStackCache, StackLayer};
use crate::vae::CausalResBlockConfig;

mod capability;
mod config;

pub use capability::{
    HaarDetailDecoder, HaarDetailDecoderCache, HaarDetailEncoder, HaarDetailEncoderCache,
};
use capability::{validate_codes, validate_signal};
pub use config::{HaarDetailProbeConfig, HaarDetailProbeTopology};

#[derive(Module, Debug)]
pub(super) struct BandAutoencoder {
    pub(super) encoder: CausalStack,
    pub(super) decoder: CausalStack,
}

impl BandAutoencoder {
    pub(super) fn try_init(code_channels: usize, device: &Device) -> Result<Self> {
        let mut encoder = Vec::new();
        encoder.push(StackLayer::Conv(
            CausalConv1dConfig::new(BAND_CODE_DECIMATION, HIDDEN_CHANNELS, 1)
                .with_bias(false)
                .try_init(device)?,
        ));
        for dilation in DILATIONS {
            encoder.push(StackLayer::ResBlock(
                CausalResBlockConfig::new(HIDDEN_CHANNELS)
                    .with_kernel_size(KERNEL_SIZE)
                    .with_dilation(dilation)
                    .with_bias(false)
                    .try_init(device)?,
            ));
        }
        encoder.push(StackLayer::Conv(
            CausalConv1dConfig::new(HIDDEN_CHANNELS, code_channels, 1)
                .with_bias(false)
                .try_init(device)?,
        ));

        let mut decoder = Vec::new();
        decoder.push(StackLayer::Conv(
            CausalConv1dConfig::new(code_channels, HIDDEN_CHANNELS, 1)
                .with_bias(false)
                .try_init(device)?,
        ));
        for dilation in DILATIONS {
            decoder.push(StackLayer::ResBlock(
                CausalResBlockConfig::new(HIDDEN_CHANNELS)
                    .with_kernel_size(KERNEL_SIZE)
                    .with_dilation(dilation)
                    .with_bias(false)
                    .try_init(device)?,
            ));
        }
        decoder.push(StackLayer::Conv(
            CausalConv1dConfig::new(HIDDEN_CHANNELS, BAND_CODE_DECIMATION, 1)
                .with_bias(false)
                .try_init(device)?,
        ));
        Ok(Self {
            encoder: CausalStack::new(encoder),
            decoder: CausalStack::new(decoder),
        })
    }

    pub(super) fn encode(&self, signal: Tensor<3>) -> Tensor<3> {
        self.encoder.forward_prevalidated(pack_band_blocks(signal))
    }

    pub(super) fn decode(&self, code: Tensor<3>) -> Tensor<3> {
        unpack_band_blocks(self.decoder.forward_prevalidated(code))
    }

    fn forward_streaming(
        &self,
        cache: &mut BandAutoencoderCache,
        signal: Tensor<3>,
    ) -> Result<Tensor<3>> {
        let code = self
            .encoder
            .forward_streaming(&mut cache.encoder, pack_band_blocks(signal))?;
        Ok(unpack_band_blocks(
            self.decoder.forward_streaming(&mut cache.decoder, code)?,
        ))
    }
}

pub(super) fn pack_band_blocks(signal: Tensor<3>) -> Tensor<3> {
    let [batch, _, frames] = signal.dims();
    let blocks = frames / BAND_CODE_DECIMATION;
    signal
        .reshape([batch, 1, blocks, BAND_CODE_DECIMATION])
        .swap_dims(2, 3)
        .reshape([batch, BAND_CODE_DECIMATION, blocks])
}

pub(super) fn unpack_band_blocks(blocks: Tensor<3>) -> Tensor<3> {
    let [batch, _, frames] = blocks.dims();
    blocks
        .reshape([batch, 1, BAND_CODE_DECIMATION, frames])
        .swap_dims(2, 3)
        .reshape([batch, 1, frames * BAND_CODE_DECIMATION])
}

/// Four independent deterministic band autoencoders.
#[derive(Module, Debug)]
pub struct HaarDetailProbe {
    low: BandAutoencoder,
    low_mid: BandAutoencoder,
    high_mid: BandAutoencoder,
    high: BandAutoencoder,
    #[module(skip)]
    config: HaarDetailProbeConfig,
    #[module(skip)]
    normalization: HaarNormalizationFingerprint,
}

impl HaarDetailProbe {
    fn branches(&self) -> [&BandAutoencoder; helena_dsp::HAAR_BANDS] {
        [&self.low, &self.low_mid, &self.high_mid, &self.high]
    }

    fn validate_signal(&self, bands: &BandSignalSet) -> Result<()> {
        validate_signal(self.normalization, bands)?;
        super::band::validate_stacks(self.branches().map(|b| &b.encoder), bands.low().tensor())
    }

    /// Encode all four bands without cross-band mixing.
    pub fn encode(&self, bands: BandSignalSet) -> Result<BandCodeSet> {
        self.validate_signal(&bands)?;
        BandCodeSet::new(
            self.config,
            bands.original_len,
            bands.normalization,
            self.low.encode(bands.low.into_tensor()),
            self.low_mid.encode(bands.low_mid.into_tensor()),
            self.high_mid.encode(bands.high_mid.into_tensor()),
            self.high.encode(bands.high.into_tensor()),
        )
    }

    /// Decode each code group only through its owning band decoder.
    pub fn decode(&self, codes: BandCodeSet) -> Result<BandSignalSet> {
        validate_codes(self.config, self.normalization, &codes)?;
        super::band::validate_stacks(self.branches().map(|b| &b.decoder), codes.low().tensor())?;
        BandSignalSet::new(
            codes.original_len,
            codes.normalization,
            OwnedBandTensor::new(self.low.decode(codes.low.into_tensor())),
            OwnedBandTensor::new(self.low_mid.decode(codes.low_mid.into_tensor())),
            OwnedBandTensor::new(self.high_mid.decode(codes.high_mid.into_tensor())),
            OwnedBandTensor::new(self.high.decode(codes.high.into_tensor())),
        )
    }

    /// Encode and decode a complete aligned Haar-band batch.
    pub fn forward(&self, bands: BandSignalSet) -> Result<BandSignalSet> {
        self.decode(self.encode(bands)?)
    }

    /// Normalization artifact identity bound to this model instance.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Exact topology that constructed this probe.
    pub const fn config(&self) -> HaarDetailProbeConfig {
        self.config
    }

    /// Mint bounded per-stream state for all band encoders and decoders.
    pub fn empty_cache(&self, batch: usize, device: &Device) -> HaarDetailProbeCache {
        let dtype = self.low.encoder.cache_dtype(device);
        HaarDetailProbeCache {
            low: BandAutoencoderCache::new(&self.low, batch, device, dtype),
            low_mid: BandAutoencoderCache::new(&self.low_mid, batch, device, dtype),
            high_mid: BandAutoencoderCache::new(&self.high_mid, batch, device, dtype),
            high: BandAutoencoderCache::new(&self.high, batch, device, dtype),
            batch,
        }
    }

    /// Stream one aligned block through every band-local autoencoder.
    ///
    /// Each block must represent a positive multiple of 16 waveform samples.
    /// Concatenated outputs are bit-exact with [`forward`](Self::forward).
    pub fn forward_streaming(
        &self,
        cache: &mut HaarDetailProbeCache,
        bands: BandSignalSet,
    ) -> Result<BandSignalSet> {
        self.validate_signal(&bands)?;
        super::band::validate_stacks(self.branches().map(|b| &b.decoder), bands.low().tensor())?;
        if bands.batch() != cache.batch {
            return Err(Error::shape(vec![cache.batch], vec![bands.batch()]));
        }
        BandSignalSet::new(
            bands.original_len,
            bands.normalization,
            OwnedBandTensor::new(
                self.low
                    .forward_streaming(&mut cache.low, bands.low.into_tensor())?,
            ),
            OwnedBandTensor::new(
                self.low_mid
                    .forward_streaming(&mut cache.low_mid, bands.low_mid.into_tensor())?,
            ),
            OwnedBandTensor::new(
                self.high_mid
                    .forward_streaming(&mut cache.high_mid, bands.high_mid.into_tensor())?,
            ),
            OwnedBandTensor::new(
                self.high
                    .forward_streaming(&mut cache.high, bands.high.into_tensor())?,
            ),
        )
    }
}

#[derive(Debug, Clone)]
struct BandAutoencoderCache {
    encoder: CausalStackCache,
    decoder: CausalStackCache,
}

impl BandAutoencoderCache {
    fn new(
        model: &BandAutoencoder,
        batch: usize,
        device: &Device,
        dtype: burn::tensor::DType,
    ) -> Self {
        Self {
            encoder: model.encoder.empty_cache_with_dtype(batch, device, dtype),
            decoder: model.decoder.empty_cache_with_dtype(batch, device, dtype),
        }
    }

    fn reset(&mut self) {
        self.encoder.reset();
        self.decoder.reset();
    }
}

/// Per-stream state for the four band-local autoencoders.
#[derive(Debug, Clone)]
pub struct HaarDetailProbeCache {
    low: BandAutoencoderCache,
    low_mid: BandAutoencoderCache,
    high_mid: BandAutoencoderCache,
    high: BandAutoencoderCache,
    batch: usize,
}

impl HaarDetailProbeCache {
    /// Reset all band-local state. Idempotent.
    pub fn reset(&mut self) {
        self.low.reset();
        self.low_mid.reset();
        self.high_mid.reset();
        self.high.reset();
    }
}
