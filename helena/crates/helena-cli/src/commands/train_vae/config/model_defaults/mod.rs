use helena::{Error, Result};
use helena_model::{
    DecoderConfig, DecoderStageConfig, EncoderConfig, EncoderStageConfig, NoiseBandSynthConfig,
    VaeConfig,
};

mod defaults;
#[cfg(test)]
mod tests;
mod unknown;

/// Serialized model defaults used to validate and complete partial VAE configs.
pub(super) struct VaeConfigModel {
    vae: serde_json::Value,
    encoder_stage: serde_json::Value,
    decoder_stage: serde_json::Value,
}

impl VaeConfigModel {
    pub(super) fn reference() -> Result<Self> {
        let vae = serde_json::to_value(VaeConfig::new(
            EncoderConfig::new(1, vec![EncoderStageConfig::new(1, 1)]),
            DecoderConfig::new(1, vec![DecoderStageConfig::new(1, 1)], 1),
            NoiseBandSynthConfig::new(1),
        ))
        .map_err(|err| Error::validation(format!("cannot derive VAE config field set: {err}")))?;
        let encoder_stage = serde_json::to_value(EncoderStageConfig::new(1, 1)).map_err(|err| {
            Error::validation(format!("cannot derive encoder stage fields: {err}"))
        })?;
        let decoder_stage = serde_json::to_value(DecoderStageConfig::new(1, 1)).map_err(|err| {
            Error::validation(format!("cannot derive decoder stage fields: {err}"))
        })?;
        Ok(Self {
            vae,
            encoder_stage,
            decoder_stage,
        })
    }

    pub(super) fn reject_unknown_keys(&self, vae: &serde_json::Value) -> Result<()> {
        unknown::reject_unknown_keys(vae, &self.vae, &self.encoder_stage, &self.decoder_stage)
    }

    pub(super) fn fill_defaults(&self, vae: &mut serde_json::Value) {
        defaults::fill_defaults(vae, &self.vae, &self.encoder_stage, &self.decoder_stage);
    }
}
