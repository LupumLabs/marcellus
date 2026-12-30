use std::path::Path;

use helena::{ChannelLayout, Error, Pcm, RecipeFingerprint, Result, SampleRate};
use helena_model::{
    HaarMacroAttention, HaarMacroAttentionCheckpointMeta, HaarMacroAttentionConfig,
    HaarMacroAttentionTeacher, load_haar_macro_attention,
};

use super::VaeInferenceRuntime;
use super::haar_detail::{normalized_signal_set, signal_set_to_pcm};

/// Matched teacher-identity and macro-context residuals for one excerpt.
pub struct HaarMacroAttentionEvaluation {
    teacher_identity: Pcm,
    macro_context: Pcm,
}

impl HaarMacroAttentionEvaluation {
    /// Frozen four-channel teacher output without the macro correction.
    pub const fn teacher_identity(&self) -> &Pcm {
        &self.teacher_identity
    }

    /// Output after the source-bound macro correction.
    pub const fn macro_context(&self) -> &Pcm {
        &self.macro_context
    }
}

/// Inference composition whose attention and teacher share one authenticated source.
pub struct HaarMacroAttentionCodec {
    attention: HaarMacroAttention,
    teacher: HaarMacroAttentionTeacher,
    rate: SampleRate,
    layout: ChannelLayout,
}

impl HaarMacroAttentionCodec {
    /// Bind loaded modules after checking their complete source identities.
    pub fn new(
        meta: &HaarMacroAttentionCheckpointMeta,
        attention: HaarMacroAttention,
        teacher: HaarMacroAttentionTeacher,
    ) -> Result<Self> {
        super::runtime::require_inference_device(teacher.device())?;
        helena_model::validate_module_placement(
            &attention,
            teacher.device(),
            burn::tensor::DType::F32,
        )?;
        if attention.config() != meta.config
            || attention.normalization() != teacher.normalization()
            || attention.source_identity() != teacher.source_identity()
            || attention.source_identity() != meta.source.identity()?
        {
            return Err(Error::Checkpoint(
                "macro attention and Haar teacher identities differ".to_owned(),
            ));
        }
        Ok(Self {
            rate: SampleRate::try_from(meta.source.probe().source.vae().config.synth.sample_rate)?,
            layout: ChannelLayout::from_channels(
                meta.source.probe().source.vae().config.synth.channels,
            )?,
            attention,
            teacher,
        })
    }

    /// Evaluate one coherent, token-aligned residual through both matched paths.
    pub fn evaluate(&self, residual: &Pcm) -> Result<HaarMacroAttentionEvaluation> {
        self.validate_excerpt(residual)?;
        let bands = normalized_signal_set(
            residual,
            self.rate,
            self.layout,
            self.teacher.normalization_artifact(),
            self.teacher.device(),
        )?;
        let codes = self.teacher.encode(bands)?;
        let identity = self.teacher.decode(codes.clone())?;
        let corrected = self.attention.forward(codes)?;
        let contextual = self.teacher.decode(corrected)?;
        Ok(HaarMacroAttentionEvaluation {
            teacher_identity: signal_set_to_pcm(
                &identity,
                self.rate,
                self.layout,
                self.teacher.normalization_artifact(),
            )?,
            macro_context: signal_set_to_pcm(
                &contextual,
                self.rate,
                self.layout,
                self.teacher.normalization_artifact(),
            )?,
        })
    }

    fn validate_excerpt(&self, residual: &Pcm) -> Result<()> {
        if residual.rate() != self.rate || residual.layout() != self.layout {
            return Err(Error::validation(
                "macro attention residual does not match checkpoint audio layout",
            ));
        }
        let token_samples = HaarMacroAttentionConfig::default().token_waveform_samples();
        let tokens = residual.frames() / token_samples;
        if residual.frames() == 0
            || !residual.frames().is_multiple_of(token_samples)
            || !(2..=HaarMacroAttentionConfig::default().context_tokens()).contains(&tokens)
        {
            return Err(Error::validation(format!(
                "macro attention residual must contain 2..={} complete {token_samples}-sample tokens",
                HaarMacroAttentionConfig::default().context_tokens()
            )));
        }
        Ok(())
    }
}

/// Reload a macro sidecar and both checkpoints in its authenticated source chain.
pub fn load_trained_haar_macro_attention_codec_with_runtime(
    checkpoint_dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    teacher_checkpoint_dir: impl AsRef<Path>,
    source_checkpoint_dir: impl AsRef<Path>,
    runtime: VaeInferenceRuntime,
) -> Result<(HaarMacroAttentionCheckpointMeta, HaarMacroAttentionCodec)> {
    let checkpoint_dir = checkpoint_dir.as_ref();
    let teacher_checkpoint_dir = teacher_checkpoint_dir.as_ref();
    let source_checkpoint_dir = source_checkpoint_dir.as_ref();
    let preflight = HaarMacroAttentionCheckpointMeta::load_from_dir(checkpoint_dir)?;
    preflight.provenance.verify_recipe(expected_recipe)?;
    preflight.source.verify_checkpoint(teacher_checkpoint_dir)?;
    preflight
        .source
        .probe()
        .verify_source_checkpoint(source_checkpoint_dir)?;
    let device = runtime.device()?;
    let teacher = preflight
        .source
        .load_teacher(teacher_checkpoint_dir, &device)?;
    let (meta, attention) =
        load_haar_macro_attention(checkpoint_dir, expected_recipe, &preflight.source, &device)?;
    if serde_json::to_value(&meta)? != serde_json::to_value(&preflight)? {
        return Err(Error::Checkpoint(
            "macro attention metadata changed during evaluator startup".to_owned(),
        ));
    }
    let codec = HaarMacroAttentionCodec::new(&meta, attention, teacher)?;
    Ok((meta, codec))
}

#[cfg(test)]
mod tests {
    use helena::Fingerprint;
    use helena_dsp::{HaarFilterbank, HaarNormalizationFitter};
    use helena_model::{
        CheckpointMeta, DecoderCarrierConfig, DecoderCarrierLevel, DecoderConfig,
        DecoderStageConfig, EncoderConfig, EncoderStageConfig, HaarDetailProbeCheckpointMeta,
        HaarDetailProbeConfig, HaarDetailProbeSource, HaarMacroAttentionSource,
        NoiseBandSynthConfig, VaeCheckpointMeta, VaeConfig,
    };

    use super::*;

    #[test]
    fn matched_codec_preserves_zero_initialized_teacher_identity() {
        let residual = (0..2048)
            .map(|index| (index as f32 * 0.017).sin() * 0.1)
            .collect::<Vec<_>>();
        let bands = HaarFilterbank::analyze(&residual);
        let mut fitter = HaarNormalizationFitter::new(bands.frames()).unwrap();
        fitter.push(&bands).unwrap();
        let normalization = fitter.finish().unwrap();
        let detail_source =
            HaarDetailProbeSource::new(source_meta(), Fingerprint::of("source weights").unwrap())
                .unwrap();
        let device = helena_model::cpu_device();
        let probe = HaarDetailProbeConfig::four_channel_v1()
            .try_init(normalization.fingerprint(), &device)
            .unwrap();
        let directory = tempfile::tempdir().unwrap();
        let teacher_recipe = recipe('b');
        HaarDetailProbeCheckpointMeta::save_probe(
            directory.path(),
            &probe,
            normalization,
            detail_source,
            "teacher",
            1,
            teacher_recipe,
        )
        .unwrap();
        let (source, teacher) = HaarMacroAttentionSource::load_teacher_checkpoint(
            directory.path(),
            &teacher_recipe,
            &device,
        )
        .unwrap();
        let (_, attention_teacher) = HaarMacroAttentionSource::load_teacher_checkpoint(
            directory.path(),
            &teacher_recipe,
            &device,
        )
        .unwrap();
        let attention = attention_teacher
            .into_decoder()
            .init_attention(HaarMacroAttentionConfig::default())
            .unwrap();
        let meta = HaarMacroAttentionCheckpointMeta::new(
            CheckpointMeta::new("macro", 1, recipe('c'), "macro.helw").unwrap(),
            Fingerprint::of("macro weights").unwrap(),
            attention.config(),
            source,
        )
        .unwrap();
        let codec = HaarMacroAttentionCodec::new(&meta, attention, teacher).unwrap();
        let input = Pcm::new(
            SampleRate::try_from(16_000).unwrap(),
            ChannelLayout::Mono,
            residual,
        )
        .unwrap();
        let evaluated = codec.evaluate(&input).unwrap();
        assert_eq!(evaluated.teacher_identity().frames(), 2048);
        assert_eq!(
            evaluated.teacher_identity().samples(),
            evaluated.macro_context().samples()
        );
    }

    #[test]
    fn evaluator_rejects_partial_and_overlong_macro_records() {
        let codec = fixture_codec();
        for frames in [1024, 2047, 1025 * 1024] {
            let input = Pcm::new(
                SampleRate::try_from(16_000).unwrap(),
                ChannelLayout::Mono,
                vec![0.0; frames],
            )
            .unwrap();
            assert!(codec.evaluate(&input).is_err());
        }
    }

    fn fixture_codec() -> HaarMacroAttentionCodec {
        let residual = (0..2048)
            .map(|index| (index as f32 * 0.023).cos() * 0.1)
            .collect::<Vec<_>>();
        let bands = HaarFilterbank::analyze(&residual);
        let mut fitter = HaarNormalizationFitter::new(bands.frames()).unwrap();
        fitter.push(&bands).unwrap();
        let normalization = fitter.finish().unwrap();
        let detail_source =
            HaarDetailProbeSource::new(source_meta(), Fingerprint::of("source weights").unwrap())
                .unwrap();
        let device = helena_model::cpu_device();
        let probe = HaarDetailProbeConfig::four_channel_v1()
            .try_init(normalization.fingerprint(), &device)
            .unwrap();
        let directory = tempfile::tempdir().unwrap();
        let teacher_recipe = recipe('d');
        HaarDetailProbeCheckpointMeta::save_probe(
            directory.path(),
            &probe,
            normalization,
            detail_source,
            "teacher",
            1,
            teacher_recipe,
        )
        .unwrap();
        let (source, teacher) = HaarMacroAttentionSource::load_teacher_checkpoint(
            directory.path(),
            &teacher_recipe,
            &device,
        )
        .unwrap();
        let (_, attention_teacher) = HaarMacroAttentionSource::load_teacher_checkpoint(
            directory.path(),
            &teacher_recipe,
            &device,
        )
        .unwrap();
        let attention = attention_teacher
            .into_decoder()
            .init_attention(HaarMacroAttentionConfig::default())
            .unwrap();
        let meta = HaarMacroAttentionCheckpointMeta::new(
            CheckpointMeta::new("macro", 1, recipe('e'), "macro.helw").unwrap(),
            Fingerprint::of("macro weights").unwrap(),
            attention.config(),
            source,
        )
        .unwrap();
        HaarMacroAttentionCodec::new(&meta, attention, teacher).unwrap()
    }

    fn source_meta() -> VaeCheckpointMeta {
        let encoder = EncoderConfig::new(2, vec![EncoderStageConfig::new(4, 4)])
            .with_in_channels(1)
            .with_base_channels(4)
            .with_dilations(vec![1]);
        let decoder = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 4)
            .with_base_channels(4)
            .with_dilations(vec![1])
            .with_carrier(DecoderCarrierConfig::shape_and_level(
                1,
                DecoderCarrierLevel::new(0.1).unwrap(),
            ));
        let synth = NoiseBandSynthConfig::new(16_000)
            .with_bands(4)
            .with_filter_taps(17)
            .with_hop(2)
            .with_noise_len(64)
            .with_low_hz(20.0);
        VaeCheckpointMeta {
            provenance: CheckpointMeta::new("source", 1, recipe('a'), "source.helw").unwrap(),
            config: VaeConfig::new(encoder, decoder, synth),
            beta: 0.1,
            beta_schedule: Default::default(),
            latent_spread: None,
            free_bits: None,
            logvar_clamp: None,
        }
    }

    fn recipe(character: char) -> RecipeFingerprint {
        serde_json::from_value(serde_json::json!(format!(
            "sha256:{}",
            character.to_string().repeat(64)
        )))
        .unwrap()
    }
}
