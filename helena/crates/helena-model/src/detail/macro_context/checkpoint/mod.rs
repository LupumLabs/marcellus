use burn::tensor::Device;
use std::io::Write as _;
use std::path::Path;

use burn::module::Module;
use burn::tensor::Tensor;
use helena::{Error, Fingerprint, RecipeFingerprint, Result, SchemaVersion, SidecarEnvelope};
use helena_dsp::{HaarNormalization, HaarNormalizationFingerprint};
use serde::{Deserialize, Serialize};

use crate::checkpoint::{
    CheckpointMeta, MAX_SIDECAR_BYTES, MAX_WEIGHTS_BYTES, io_err, stage_weights_content_addressed,
};
use crate::detail::{
    BandCodeSet, BandSignalSet, HaarDetailDecoder, HaarDetailEncoder, HaarDetailEncoderCache,
    HaarDetailProbeCheckpointMeta, HaarDetailProbeConfig, HighBand, HighMidBand, LowBand,
    LowMidBand, OwnedBandTensor, load_haar_detail_probe_with_weights_fingerprint,
};
use crate::weights::load_declared_weights_from_bytes;

use super::{HaarMacroAttention, HaarMacroAttentionConfig, HaarMacroAttentionSourceIdentity};

/// Filename of the macro-attention checkpoint sidecar.
pub const HAAR_MACRO_ATTENTION_META_FILE: &str = "haar-macro-attention-checkpoint.json";

/// Schema for independently owned macro-attention checkpoints.
pub const HAAR_MACRO_ATTENTION_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(2);

/// Exact four-channel Haar teacher used to train a macro sidecar.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(try_from = "HaarMacroAttentionSourceWire")]
pub struct HaarMacroAttentionSource {
    probe: HaarDetailProbeCheckpointMeta,
    probe_weights: Fingerprint,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HaarMacroAttentionSourceWire {
    probe: HaarDetailProbeCheckpointMeta,
    probe_weights: Fingerprint,
}

impl HaarMacroAttentionSource {
    /// Authenticate and load one published four-channel macro teacher.
    pub fn load_teacher_checkpoint(
        probe_dir: impl AsRef<Path>,
        expected_recipe: &RecipeFingerprint,
        device: &Device,
    ) -> Result<(Self, HaarMacroAttentionTeacher)> {
        let (meta, probe, weights) =
            load_haar_detail_probe_with_weights_fingerprint(probe_dir, expected_recipe, device)?;
        let source = Self::new(meta, weights)?;
        let teacher = source.build_teacher(probe, device)?;
        Ok((source, teacher))
    }

    /// Bind complete teacher metadata to the exact weights used during training.
    pub fn new(probe: HaarDetailProbeCheckpointMeta, probe_weights: Fingerprint) -> Result<Self> {
        let source = Self {
            probe,
            probe_weights,
        };
        source.validate()?;
        Ok(source)
    }

    fn validate(&self) -> Result<()> {
        self.probe.validate()?;
        if self.probe.config != HaarDetailProbeConfig::four_channel_v1() {
            return Err(Error::validation(
                "macro attention requires a four_channel_v1 Haar teacher",
            ));
        }
        Ok(())
    }

    fn validate_attention(&self, attention: &HaarMacroAttention) -> Result<()> {
        self.validate()?;
        attention.validate_source_marker()?;
        let expected = self.probe.normalization.fingerprint();
        if attention.normalization() != expected {
            return Err(Error::validation(format!(
                "macro attention normalization {} does not match Haar teacher {expected}",
                attention.normalization()
            )));
        }
        if attention.source_identity() != self.identity()? {
            return Err(Error::validation(
                "macro attention source identity does not match its Haar teacher",
            ));
        }
        Ok(())
    }

    /// Opaque identity of this complete metadata-and-weight binding.
    pub fn identity(&self) -> Result<HaarMacroAttentionSourceIdentity> {
        Ok(HaarMacroAttentionSourceIdentity(Fingerprint::of(self)?))
    }

    /// Complete accepted teacher metadata, including its frozen source VAE.
    pub const fn probe(&self) -> &HaarDetailProbeCheckpointMeta {
        &self.probe
    }

    /// Digest of the exact teacher weights used during training.
    pub const fn probe_weights(&self) -> Fingerprint {
        self.probe_weights
    }

    /// Verify a teacher directory still contains the bound metadata and weights.
    pub fn verify_checkpoint(&self, probe_dir: impl AsRef<Path>) -> Result<()> {
        let probe_dir = probe_dir.as_ref();
        let probe = HaarDetailProbeCheckpointMeta::load_from_dir(probe_dir)?;
        let weights_path = probe.provenance.resolve_weights(probe_dir)?;
        let bytes = helena_io::read_bounded(weights_path, MAX_WEIGHTS_BYTES).map_err(io_err)?;
        let weights: Fingerprint = helena::provenance::sha256_hex(&bytes).parse()?;
        self.verify_loaded_source(&probe, weights)
    }

    /// Verify teacher metadata and exact bytes already loaded by a caller.
    pub fn verify_loaded_source(
        &self,
        probe: &HaarDetailProbeCheckpointMeta,
        probe_weights: Fingerprint,
    ) -> Result<()> {
        self.verify_loaded_metadata(probe)?;
        if probe_weights != self.probe_weights {
            return Err(Error::Checkpoint(format!(
                "macro attention Haar teacher weights {probe_weights} do not match frozen weights {}",
                self.probe_weights
            )));
        }
        Ok(())
    }

    fn verify_loaded_metadata(&self, probe: &HaarDetailProbeCheckpointMeta) -> Result<()> {
        if serde_json::to_value(probe)? != serde_json::to_value(&self.probe)? {
            return Err(Error::Checkpoint(
                "macro attention Haar teacher metadata no longer matches".to_owned(),
            ));
        }
        Ok(())
    }

    /// Load the exact probe bound by this source and mint its training capabilities.
    pub fn load_teacher(
        &self,
        probe_dir: impl AsRef<Path>,
        device: &Device,
    ) -> Result<HaarMacroAttentionTeacher> {
        let probe_dir = probe_dir.as_ref();
        let meta = HaarDetailProbeCheckpointMeta::load_from_dir(probe_dir)?;
        meta.provenance
            .verify_recipe(&self.probe.provenance.recipe)?;
        self.verify_loaded_metadata(&meta)?;
        let weights_path = meta.provenance.resolve_weights(probe_dir)?;
        let bytes = helena_io::read_bounded(weights_path, MAX_WEIGHTS_BYTES).map_err(io_err)?;
        let weights: Fingerprint = helena::provenance::sha256_hex(&bytes).parse()?;
        self.verify_loaded_source(&meta, weights)?;
        let skeleton = meta
            .config
            .try_init(meta.normalization.fingerprint(), device)?;
        let probe = load_declared_weights_from_bytes(skeleton, &bytes)?;
        self.build_teacher(probe, device)
    }

    fn build_teacher(
        &self,
        probe: crate::detail::HaarDetailProbe,
        device: &Device,
    ) -> Result<HaarMacroAttentionTeacher> {
        let source_identity = self.identity()?;
        let normalization = self.probe.normalization.clone();
        let (encoder, decoder) = probe.into_parts();
        Ok(HaarMacroAttentionTeacher {
            encoder: encoder.no_grad(),
            decoder: decoder.no_grad(),
            normalization,
            source_identity,
            device: device.clone(),
        })
    }
}

impl TryFrom<HaarMacroAttentionSourceWire> for HaarMacroAttentionSource {
    type Error = Error;

    fn try_from(value: HaarMacroAttentionSourceWire) -> Result<Self> {
        Self::new(value.probe, value.probe_weights)
    }
}

/// Encoder and decoder capabilities minted from one authenticated probe checkpoint.
pub struct HaarMacroAttentionTeacher {
    encoder: HaarDetailEncoder,
    decoder: HaarDetailDecoder,
    normalization: HaarNormalization,
    source_identity: HaarMacroAttentionSourceIdentity,
    device: Device,
}

impl HaarMacroAttentionTeacher {
    /// Encode normalized bands through the authenticated frozen teacher.
    pub fn encode(&self, bands: BandSignalSet) -> Result<BandCodeSet> {
        bands.validate_device(self.device())?;
        self.encoder.encode(bands)
    }

    /// Mint source-bound state for one causal physical-feedback stream.
    pub fn empty_encoder_state(&self, batch: usize) -> Result<HaarMacroAttentionEncoderState> {
        if batch == 0 {
            return Err(Error::validation(
                "macro attention encoder stream batch must be positive",
            ));
        }
        Ok(HaarMacroAttentionEncoderState {
            cache: self.encoder.empty_cache(batch, &self.device),
            source_identity: self.source_identity,
            normalization: self.normalization.fingerprint(),
            batch,
        })
    }

    /// Encode one aligned physical chunk through its source-bound causal state.
    pub fn encode_streaming(
        &self,
        state: &mut HaarMacroAttentionEncoderState,
        bands: BandSignalSet,
    ) -> Result<BandCodeSet> {
        if state.source_identity != self.source_identity
            || state.normalization != self.normalization.fingerprint()
        {
            return Err(Error::validation(
                "macro attention encoder state belongs to a different teacher source",
            ));
        }
        if bands.batch() != state.batch {
            return Err(Error::shape(vec![state.batch], vec![bands.batch()]));
        }
        bands.validate_device(self.device())?;
        self.encoder.encode_streaming(&mut state.cache, bands)
    }

    /// Decode codes through the same authenticated teacher instance.
    pub fn decode(&self, codes: BandCodeSet) -> Result<BandSignalSet> {
        self.decoder.decode(codes)
    }

    /// Decode one token with the exact bounded causal history from its prefix.
    pub fn decode_token_with_prefix(
        &self,
        prefix: &BandCodeSet,
        token: BandCodeSet,
    ) -> Result<BandSignalSet> {
        decode_token_with_prefix(&self.decoder, &self.normalization, prefix, token)
    }

    /// Complete metadata-and-weight identity of the source checkpoint.
    pub const fn source_identity(&self) -> HaarMacroAttentionSourceIdentity {
        self.source_identity
    }

    /// Normalization identity shared by the teacher and its training examples.
    pub fn normalization(&self) -> HaarNormalizationFingerprint {
        self.normalization.fingerprint()
    }

    /// Exact fitted artifact for normalizing independent long residuals.
    pub const fn normalization_artifact(&self) -> &HaarNormalization {
        &self.normalization
    }

    /// Device shared by both authenticated probe capabilities.
    pub const fn device(&self) -> &Device {
        &self.device
    }

    /// Consume the encoding capability after freezing and retain only decoding.
    pub fn into_decoder(self) -> HaarMacroAttentionDecoder {
        HaarMacroAttentionDecoder {
            decoder: self.decoder,
            normalization: self.normalization,
            source_identity: self.source_identity,
            device: self.device,
        }
    }
}

/// Authenticated bounded state for causal physical-to-code feedback.
#[derive(Debug, Clone)]
pub struct HaarMacroAttentionEncoderState {
    cache: HaarDetailEncoderCache,
    source_identity: HaarMacroAttentionSourceIdentity,
    normalization: HaarNormalizationFingerprint,
    batch: usize,
}

impl HaarMacroAttentionEncoderState {
    /// Forget causal encoder history while retaining source and batch identity.
    pub fn reset(&mut self) {
        self.cache.reset();
    }

    /// Exact teacher checkpoint permitted to advance this state.
    pub const fn source_identity(&self) -> HaarMacroAttentionSourceIdentity {
        self.source_identity
    }

    /// Independent audio-channel lanes bound at state creation.
    pub const fn batch(&self) -> usize {
        self.batch
    }
}

/// Frozen decoder branded with the exact probe checkpoint that produced it.
pub struct HaarMacroAttentionDecoder {
    decoder: HaarDetailDecoder,
    normalization: HaarNormalization,
    source_identity: HaarMacroAttentionSourceIdentity,
    device: Device,
}

impl HaarMacroAttentionDecoder {
    /// Decode corrected codes through the source-bound frozen decoder.
    pub fn decode(&self, codes: BandCodeSet) -> Result<BandSignalSet> {
        self.decoder.decode(codes)
    }

    /// Decode one token with the exact bounded causal history from its prefix.
    pub fn decode_token_with_prefix(
        &self,
        prefix: &BandCodeSet,
        token: BandCodeSet,
    ) -> Result<BandSignalSet> {
        decode_token_with_prefix(&self.decoder, &self.normalization, prefix, token)
    }

    /// Decode a token proven to have traversed its source-bound correction path.
    pub fn decode_corrected_step(
        &self,
        corrected: super::HaarMacroCorrectedStep,
    ) -> Result<BandSignalSet> {
        let (source, prefix, token) = corrected.into_parts();
        if source != self.source_identity {
            return Err(Error::validation(
                "corrected macro step belongs to a different Haar decoder source",
            ));
        }
        decode_token_with_prefix(&self.decoder, &self.normalization, &prefix, token)
    }

    /// Complete metadata-and-weight identity of the source checkpoint.
    pub const fn source_identity(&self) -> HaarMacroAttentionSourceIdentity {
        self.source_identity
    }

    /// Exact normalization artifact used for waveform-domain reconstruction.
    pub const fn normalization(&self) -> &HaarNormalization {
        &self.normalization
    }

    /// Device on which the frozen decoder and sidecar must operate.
    pub const fn device(&self) -> &Device {
        &self.device
    }

    /// Initialize the only attention module branded for this decoder source.
    pub fn init_attention(&self, config: HaarMacroAttentionConfig) -> Result<HaarMacroAttention> {
        config.try_init(
            self.normalization.fingerprint(),
            self.source_identity,
            &self.device,
        )
    }
}

fn decode_token_with_prefix(
    decoder: &HaarDetailDecoder,
    normalization: &HaarNormalization,
    prefix: &BandCodeSet,
    token: BandCodeSet,
) -> Result<BandSignalSet> {
    if prefix.config() != decoder.config()
        || token.config() != decoder.config()
        || prefix.normalization() != normalization.fingerprint()
        || token.normalization() != normalization.fingerprint()
        || prefix.batch() != token.batch()
        || token.frames() != super::CODE_FRAMES_PER_TOKEN
    {
        return Err(Error::validation(
            "macro decoder prefix and token must share its authenticated identity",
        ));
    }
    crate::detail::band::validate_placement(
        prefix.low().tensor(),
        token.low().tensor(),
        "macro decoder prefix and token",
    )?;
    decoder.validate_input(prefix)?;
    let context_frames = prefix
        .frames()
        .min(decoder.config().decoder_context_frames());
    let context_start = prefix.frames() - context_frames;
    let combined_frames = context_frames
        .checked_add(token.frames())
        .ok_or_else(|| Error::validation("macro decoder context extent overflows usize"))?;
    let original_len = decoder
        .config()
        .block_samples()
        .checked_mul(combined_frames)
        .ok_or_else(|| Error::validation("macro decoder context samples overflow usize"))?;
    let join = |prefix: Tensor<3>, token: Tensor<3>| {
        Tensor::cat(
            vec![prefix.narrow(2, context_start, context_frames), token],
            2,
        )
    };
    let combined = BandCodeSet::from_bands(
        token.config(),
        original_len,
        token.normalization(),
        OwnedBandTensor::<LowBand>::new(join(
            prefix.low().tensor().clone(),
            token.low().tensor().clone(),
        )),
        OwnedBandTensor::<LowMidBand>::new(join(
            prefix.low_mid().tensor().clone(),
            token.low_mid().tensor().clone(),
        )),
        OwnedBandTensor::<HighMidBand>::new(join(
            prefix.high_mid().tensor().clone(),
            token.high_mid().tensor().clone(),
        )),
        OwnedBandTensor::<HighBand>::new(join(
            prefix.high().tensor().clone(),
            token.high().tensor().clone(),
        )),
    )?;
    let decoded = decoder.decode(combined)?;
    let token_frames = token.original_len() / helena_dsp::HAAR_DECIMATION;
    let start = decoded.frames() - token_frames;
    BandSignalSet::new(
        token.original_len(),
        token.normalization(),
        OwnedBandTensor::<LowBand>::new(decoded.low().tensor().clone().narrow(
            2,
            start,
            token_frames,
        )),
        OwnedBandTensor::<LowMidBand>::new(decoded.low_mid().tensor().clone().narrow(
            2,
            start,
            token_frames,
        )),
        OwnedBandTensor::<HighMidBand>::new(decoded.high_mid().tensor().clone().narrow(
            2,
            start,
            token_frames,
        )),
        OwnedBandTensor::<HighBand>::new(decoded.high().tensor().clone().narrow(
            2,
            start,
            token_frames,
        )),
    )
}

/// A trained macro sidecar bound to its exact four-channel Haar teacher.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaarMacroAttentionCheckpointMeta {
    /// Run, step, recipe, and content-addressed weights provenance.
    pub provenance: CheckpointMeta,
    /// Digest of the exact macro weights authenticated by this sidecar.
    pub weights: Fingerprint,
    /// Complete macro-attention topology.
    pub config: HaarMacroAttentionConfig,
    /// Exact frozen teacher used to form inputs and reconstruction targets.
    pub source: HaarMacroAttentionSource,
}

impl HaarMacroAttentionCheckpointMeta {
    /// Validate the persisted composition and mint checkpoint metadata.
    pub fn new(
        provenance: CheckpointMeta,
        weights: Fingerprint,
        config: HaarMacroAttentionConfig,
        source: HaarMacroAttentionSource,
    ) -> Result<Self> {
        source.validate()?;
        Ok(Self {
            provenance,
            weights,
            config,
            source,
        })
    }

    /// Stage weights, then publish the authenticated sidecar last.
    pub fn save_attention(
        dir: impl AsRef<Path>,
        attention: &HaarMacroAttention,
        source: HaarMacroAttentionSource,
        run_id: impl Into<String>,
        step: u64,
        recipe: RecipeFingerprint,
    ) -> Result<Self> {
        source.validate_attention(attention)?;
        let dir = dir.as_ref();
        std::fs::create_dir_all(dir)?;
        let weights_file =
            stage_weights_content_addressed(dir, attention, step, "haar-macro-attention-weights")?;
        let provenance = CheckpointMeta::new(run_id, step, recipe, weights_file)?;
        let weights = provenance.weights_fingerprint(dir)?;
        let meta = Self::new(provenance, weights, attention.config(), source)?;
        meta.save(dir.join(HAAR_MACRO_ATTENTION_META_FILE))?;
        Ok(meta)
    }

    /// Atomically write the validated, versioned sidecar.
    pub fn save(&self, path: impl AsRef<Path>) -> Result<()> {
        self.source.validate()?;
        let bytes = SidecarEnvelope::encode(HAAR_MACRO_ATTENTION_SIDECAR_SCHEMA, self)?;
        helena_io::write_atomic(path, |file| file.write_all(&bytes)).map_err(io_err)
    }

    /// Load and validate a sidecar from its checkpoint directory.
    pub fn load_from_dir(dir: impl AsRef<Path>) -> Result<Self> {
        let path = dir.as_ref().join(HAAR_MACRO_ATTENTION_META_FILE);
        let bytes = helena_io::read_bounded(path, MAX_SIDECAR_BYTES).map_err(io_err)?;
        let meta: Self =
            SidecarEnvelope::decode_slice(&bytes, HAAR_MACRO_ATTENTION_SIDECAR_SCHEMA)?;
        Self::new(meta.provenance, meta.weights, meta.config, meta.source)
    }
}

/// Reload a macro sidecar after validating its recipe and teacher binding.
pub fn load_haar_macro_attention(
    dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    expected_source: &HaarMacroAttentionSource,
    device: &Device,
) -> Result<(HaarMacroAttentionCheckpointMeta, HaarMacroAttention)> {
    let (meta, attention, _) = load_haar_macro_attention_with_weights_fingerprint(
        dir,
        expected_recipe,
        expected_source,
        device,
    )?;
    Ok((meta, attention))
}

/// Reload a macro sidecar and fingerprint the exact weights bytes used.
pub fn load_haar_macro_attention_with_weights_fingerprint(
    dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    expected_source: &HaarMacroAttentionSource,
    device: &Device,
) -> Result<(
    HaarMacroAttentionCheckpointMeta,
    HaarMacroAttention,
    Fingerprint,
)> {
    let dir = dir.as_ref();
    let meta = HaarMacroAttentionCheckpointMeta::load_from_dir(dir)?;
    load_haar_macro_attention_from_meta_with_weights_fingerprint(
        dir,
        meta,
        expected_recipe,
        expected_source,
        device,
    )
}

pub(super) fn load_haar_macro_attention_from_meta_with_weights_fingerprint(
    dir: &Path,
    meta: HaarMacroAttentionCheckpointMeta,
    expected_recipe: &RecipeFingerprint,
    expected_source: &HaarMacroAttentionSource,
    device: &Device,
) -> Result<(
    HaarMacroAttentionCheckpointMeta,
    HaarMacroAttention,
    Fingerprint,
)> {
    meta.provenance.verify_recipe(expected_recipe)?;
    expected_source.verify_loaded_source(meta.source.probe(), meta.source.probe_weights())?;
    let normalization = expected_source.probe.normalization.fingerprint();
    let skeleton = meta
        .config
        .try_init(normalization, expected_source.identity()?, device)?;
    let weights = meta.provenance.resolve_weights(dir)?;
    let bytes = helena_io::read_bounded(weights, MAX_WEIGHTS_BYTES).map_err(io_err)?;
    let weights_fingerprint: Fingerprint = helena::provenance::sha256_hex(&bytes).parse()?;
    if weights_fingerprint != meta.weights {
        return Err(Error::Checkpoint(format!(
            "macro attention weights {weights_fingerprint} do not match authenticated weights {}",
            meta.weights
        )));
    }
    let attention = load_declared_weights_from_bytes(skeleton, &bytes)?;
    attention.validate_source_marker()?;
    Ok((meta, attention, weights_fingerprint))
}

#[cfg(test)]
pub(crate) mod tests;
