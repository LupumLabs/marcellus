use burn::prelude::*;
use helena::{Error, Result};
use helena_dsp::HaarNormalizationFingerprint;

use super::{HaarDetailProbe, HaarDetailProbeConfig, pack_band_blocks, unpack_band_blocks};
use crate::causal::{CausalStack, CausalStackCache};
use crate::detail::{BAND_CODE_DECIMATION, BandCodeSet, BandSignalSet, OwnedBandTensor};

impl HaarDetailProbe {
    /// Consume the qualified probe into disjoint teacher and runtime capabilities.
    pub fn into_parts(self) -> (HaarDetailEncoder, HaarDetailDecoder) {
        let Self {
            low,
            low_mid,
            high_mid,
            high,
            config,
            normalization,
        } = self;
        (
            HaarDetailEncoder {
                low: low.encoder,
                low_mid: low_mid.encoder,
                high_mid: high_mid.encoder,
                high: high.encoder,
                config,
                normalization,
            },
            HaarDetailDecoder {
                low: low.decoder,
                low_mid: low_mid.decoder,
                high_mid: high_mid.decoder,
                high: high.decoder,
                config,
                normalization,
            },
        )
    }
}

/// Frozen training-time capability that mints band-owned detail targets.
#[derive(Module, Debug)]
pub struct HaarDetailEncoder {
    low: CausalStack,
    low_mid: CausalStack,
    high_mid: CausalStack,
    high: CausalStack,
    #[module(skip)]
    config: HaarDetailProbeConfig,
    #[module(skip)]
    normalization: HaarNormalizationFingerprint,
}

impl HaarDetailEncoder {
    fn validate_input(&self, bands: &BandSignalSet) -> Result<()> {
        validate_signal(self.normalization, bands)?;
        crate::detail::band::validate_stacks(
            [&self.low, &self.low_mid, &self.high_mid, &self.high],
            bands.low().tensor(),
        )
    }

    /// Probe topology that owns the emitted codes.
    pub const fn config(&self) -> HaarDetailProbeConfig {
        self.config
    }

    /// Encode all four bands without exposing a reconstruction capability.
    pub fn encode(&self, bands: BandSignalSet) -> Result<BandCodeSet> {
        self.validate_input(&bands)?;
        BandCodeSet::new(
            self.config,
            bands.original_len,
            bands.normalization,
            self.low
                .forward_prevalidated(pack_band_blocks(bands.low.into_tensor())),
            self.low_mid
                .forward_prevalidated(pack_band_blocks(bands.low_mid.into_tensor())),
            self.high_mid
                .forward_prevalidated(pack_band_blocks(bands.high_mid.into_tensor())),
            self.high
                .forward_prevalidated(pack_band_blocks(bands.high.into_tensor())),
        )
    }

    /// Mint bounded state for one causal band-encoding stream.
    pub fn empty_cache(&self, batch: usize, device: &Device) -> HaarDetailEncoderCache {
        let dtype = self.low.cache_dtype(device);
        HaarDetailEncoderCache {
            low: self.low.empty_cache_with_dtype(batch, device, dtype),
            low_mid: self.low_mid.empty_cache_with_dtype(batch, device, dtype),
            high_mid: self.high_mid.empty_cache_with_dtype(batch, device, dtype),
            high: self.high.empty_cache_with_dtype(batch, device, dtype),
            batch,
        }
    }

    /// Encode one positive aligned chunk while retaining causal history.
    ///
    /// Concatenated outputs are bit-exact with [`encode`](Self::encode).
    pub fn encode_streaming(
        &self,
        cache: &mut HaarDetailEncoderCache,
        bands: BandSignalSet,
    ) -> Result<BandCodeSet> {
        self.validate_input(&bands)?;
        if bands.batch() != cache.batch {
            return Err(Error::shape(vec![cache.batch], vec![bands.batch()]));
        }
        BandCodeSet::new(
            self.config,
            bands.original_len,
            bands.normalization,
            self.low
                .forward_streaming(&mut cache.low, pack_band_blocks(bands.low.into_tensor()))?,
            self.low_mid.forward_streaming(
                &mut cache.low_mid,
                pack_band_blocks(bands.low_mid.into_tensor()),
            )?,
            self.high_mid.forward_streaming(
                &mut cache.high_mid,
                pack_band_blocks(bands.high_mid.into_tensor()),
            )?,
            self.high
                .forward_streaming(&mut cache.high, pack_band_blocks(bands.high.into_tensor()))?,
        )
    }

    /// Normalization artifact identity bound to this teacher.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }
}

/// Bounded causal state for the encoder-only capability.
#[derive(Debug, Clone)]
pub struct HaarDetailEncoderCache {
    low: CausalStackCache,
    low_mid: CausalStackCache,
    high_mid: CausalStackCache,
    high: CausalStackCache,
    batch: usize,
}

impl HaarDetailEncoderCache {
    /// Forget all prior band coefficients. Idempotent.
    pub fn reset(&mut self) {
        self.low.reset();
        self.low_mid.reset();
        self.high_mid.reset();
        self.high.reset();
    }
}

/// Frozen runtime capability that reconstructs band-owned detail codes.
#[derive(Module, Debug)]
pub struct HaarDetailDecoder {
    low: CausalStack,
    low_mid: CausalStack,
    high_mid: CausalStack,
    high: CausalStack,
    #[module(skip)]
    config: HaarDetailProbeConfig,
    #[module(skip)]
    normalization: HaarNormalizationFingerprint,
}

impl HaarDetailDecoder {
    pub(in crate::detail) fn validate_input(&self, codes: &BandCodeSet) -> Result<()> {
        validate_codes(self.config, self.normalization, codes)?;
        crate::detail::band::validate_stacks(
            [&self.low, &self.low_mid, &self.high_mid, &self.high],
            codes.low().tensor(),
        )
    }

    /// Probe topology accepted by this decoder capability.
    pub const fn config(&self) -> HaarDetailProbeConfig {
        self.config
    }

    /// Decode each code group only through its owning band decoder.
    pub fn decode(&self, codes: BandCodeSet) -> Result<BandSignalSet> {
        self.validate_input(&codes)?;
        BandSignalSet::new(
            codes.original_len,
            codes.normalization,
            OwnedBandTensor::new(unpack_band_blocks(
                self.low.forward_prevalidated(codes.low.into_tensor()),
            )),
            OwnedBandTensor::new(unpack_band_blocks(
                self.low_mid
                    .forward_prevalidated(codes.low_mid.into_tensor()),
            )),
            OwnedBandTensor::new(unpack_band_blocks(
                self.high_mid
                    .forward_prevalidated(codes.high_mid.into_tensor()),
            )),
            OwnedBandTensor::new(unpack_band_blocks(
                self.high.forward_prevalidated(codes.high.into_tensor()),
            )),
        )
    }

    /// Normalization artifact identity bound to this runtime capability.
    pub const fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization
    }

    /// Mint bounded per-stream state for the four band decoders.
    pub fn empty_cache(&self, batch: usize, device: &Device) -> HaarDetailDecoderCache {
        let dtype = self.low.cache_dtype(device);
        HaarDetailDecoderCache {
            low: self.low.empty_cache_with_dtype(batch, device, dtype),
            low_mid: self.low_mid.empty_cache_with_dtype(batch, device, dtype),
            high_mid: self.high_mid.empty_cache_with_dtype(batch, device, dtype),
            high: self.high.empty_cache_with_dtype(batch, device, dtype),
            batch,
        }
    }

    /// Decode one positive, aligned sequence of code frames.
    ///
    /// `codes.original_len()` is the waveform extent of this chunk, not the
    /// lifetime extent of the stream.
    ///
    /// Concatenated outputs are bit-exact with [`decode`](Self::decode).
    pub fn decode_streaming(
        &self,
        cache: &mut HaarDetailDecoderCache,
        codes: BandCodeSet,
    ) -> Result<BandSignalSet> {
        self.validate_input(&codes)?;
        if codes.batch() != cache.batch {
            return Err(Error::shape(vec![cache.batch], vec![codes.batch()]));
        }
        BandSignalSet::new(
            codes.original_len,
            codes.normalization,
            OwnedBandTensor::new(unpack_band_blocks(
                self.low
                    .forward_streaming(&mut cache.low, codes.low.into_tensor())?,
            )),
            OwnedBandTensor::new(unpack_band_blocks(
                self.low_mid
                    .forward_streaming(&mut cache.low_mid, codes.low_mid.into_tensor())?,
            )),
            OwnedBandTensor::new(unpack_band_blocks(
                self.high_mid
                    .forward_streaming(&mut cache.high_mid, codes.high_mid.into_tensor())?,
            )),
            OwnedBandTensor::new(unpack_band_blocks(
                self.high
                    .forward_streaming(&mut cache.high, codes.high.into_tensor())?,
            )),
        )
    }
}

/// Per-stream state for the decoder-only runtime capability.
#[derive(Debug, Clone)]
pub struct HaarDetailDecoderCache {
    low: CausalStackCache,
    low_mid: CausalStackCache,
    high_mid: CausalStackCache,
    high: CausalStackCache,
    batch: usize,
}

impl HaarDetailDecoderCache {
    /// Reset all band-local decoder state. Idempotent.
    pub fn reset(&mut self) {
        self.low.reset();
        self.low_mid.reset();
        self.high_mid.reset();
        self.high.reset();
    }
}

pub(super) fn validate_signal(
    normalization: HaarNormalizationFingerprint,
    bands: &BandSignalSet,
) -> Result<()> {
    if bands.normalization != normalization {
        return Err(Error::validation(format!(
            "detail probe normalization {normalization} does not match input {}",
            bands.normalization
        )));
    }
    HaarDetailProbeConfig::default().code_frames(bands.original_len)?;
    if !bands.frames().is_multiple_of(BAND_CODE_DECIMATION) {
        return Err(Error::validation(format!(
            "detail probe Haar frame count must be a multiple of {BAND_CODE_DECIMATION}"
        )));
    }
    Ok(())
}

pub(super) fn validate_codes(
    config: HaarDetailProbeConfig,
    normalization: HaarNormalizationFingerprint,
    codes: &BandCodeSet,
) -> Result<()> {
    if codes.normalization != normalization {
        return Err(Error::validation(format!(
            "detail probe normalization {normalization} does not match code {}",
            codes.normalization
        )));
    }
    if codes.config != config {
        return Err(Error::validation(format!(
            "detail probe topology {:?} does not match code topology {:?}",
            config.topology(),
            codes.config.topology()
        )));
    }
    let expected_frames = config.code_frames(codes.original_len)?;
    if codes.frames() != expected_frames {
        return Err(Error::shape(vec![expected_frames], vec![codes.frames()]));
    }
    Ok(())
}
