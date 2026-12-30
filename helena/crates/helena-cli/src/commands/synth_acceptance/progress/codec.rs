use helena::{AudioDecoder, Clocked, Continuous, Latent, Pcm, Result, TimeBase};
use helena_infer::{BatchedAudioCodec, EncoderKlSampler, GeneratedDecodeConditioning};

use super::StderrSynthAcceptanceProgress;

pub(in crate::commands::synth_acceptance) struct ProgressCodec<'a, C> {
    inner: C,
    progress: &'a StderrSynthAcceptanceProgress,
}

impl<'a, C> ProgressCodec<'a, C> {
    pub(in crate::commands::synth_acceptance) fn new(
        inner: C,
        progress: &'a StderrSynthAcceptanceProgress,
    ) -> Self {
        Self { inner, progress }
    }
}

impl<C: Clocked> Clocked for ProgressCodec<'_, C> {
    fn time_base(&self) -> TimeBase {
        self.inner.time_base()
    }
}

impl<C> AudioDecoder<Continuous> for ProgressCodec<'_, C>
where
    C: AudioDecoder<Continuous>,
{
    fn decode(&self, latent: &Latent<Continuous>) -> Result<Pcm> {
        self.inner.decode(latent)
    }
}

impl<C> BatchedAudioCodec for ProgressCodec<'_, C>
where
    C: BatchedAudioCodec,
{
    fn decode_batch(&self, latents: &[Latent<Continuous>]) -> Result<Vec<Pcm>> {
        self.inner.decode_batch(latents)
    }

    fn decode_generated_batch(
        &self,
        latents: &[Latent<Continuous>],
        conditioning: GeneratedDecodeConditioning,
    ) -> Result<Vec<Pcm>> {
        self.inner.decode_generated_batch(latents, conditioning)
    }
}

impl<C> EncoderKlSampler for ProgressCodec<'_, C>
where
    C: EncoderKlSampler,
{
    fn mean_kl_by_latent_dim(&self, pcm: &Pcm) -> Result<Vec<f64>> {
        let result = self.inner.mean_kl_by_latent_dim(pcm);
        if result.is_ok() {
            self.progress.ood_kl_sample_encoded();
        }
        result
    }
}
