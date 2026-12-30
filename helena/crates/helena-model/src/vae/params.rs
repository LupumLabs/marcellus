use burn::prelude::*;

use super::{Decoder, Encoder};

/// The checkpointable learned half of a [`super::Vae`].
///
/// A VAE checkpoint saves exactly this unit: the trainable encoder and decoder.
/// The filtered-noise synth is deterministic from config and seed, so reload
/// rebuilds it instead of serializing it as weights. As a plain Burn
/// [`Module`](burn::module::Module) of float leaves it serializes through the
/// keyed [`weights`](crate::weights) format directly — the old `PlainWeights`
/// marker is gone, exact-coverage checking having replaced the hand-asserted
/// trust it stood for.
#[derive(Module, Debug)]
pub struct VaeParams {
    encoder: Encoder,
    decoder: Decoder,
}

impl VaeParams {
    /// Bundle an owned encoder and decoder.
    pub fn from_parts(encoder: Encoder, decoder: Decoder) -> Self {
        Self { encoder, decoder }
    }

    /// The learned encoder half.
    pub fn encoder(&self) -> &Encoder {
        &self.encoder
    }

    /// The learned decoder half.
    pub fn decoder(&self) -> &Decoder {
        &self.decoder
    }

    /// Consume into the owned encoder and decoder.
    pub fn into_parts(self) -> (Encoder, Decoder) {
        (self.encoder, self.decoder)
    }
}
