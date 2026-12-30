use std::marker::PhantomData;

use helena::{
    AnyLatent, AudioDecoder, Conditioning, GeneratedArtifact, GenerationParams, LatentGenerator,
    LatentKind, Pcm, Result, SourceBatch, SourceEncoder, SourceFingerprint,
};

use crate::artifact::{ArtifactContext, generation_record};

/// Wires an encoder, a generator, and a decoder into one callable pipeline —
/// the posture-as-composition seam (PRD §9.3), generic over the latent kind.
///
/// The three stages are the swappable seams: a [`SourceEncoder`] maps source
/// data to [`Conditioning`], a [`LatentGenerator<K>`] maps that conditioning to
/// a [`Latent<K>`](helena::Latent), and an [`AudioDecoder<K>`] decodes the
/// latent to [`Pcm`]. Because the generator and decoder share the kind parameter
/// `K`, a token generator wired to a continuous decoder is a *type error*, not a
/// runtime discovery — the same seam carries the *Surface* (control-map →
/// streaming VAE), *Prior* (diffusion → frozen decoder), and *Token* postures by
/// choosing `K` and the concrete stages.
#[derive(Clone, Debug)]
pub struct GenerationPipeline<E, G, C, K: LatentKind> {
    /// Source-data encoder.
    pub encoder: E,
    /// Learned latent generator.
    pub generator: G,
    /// Audio decoder (the codec's synthesis direction).
    pub decoder: C,
    _kind: PhantomData<fn() -> K>,
}

/// Complete output of one generation run.
#[derive(Clone, Debug)]
pub struct GeneratedRun {
    /// The synthesized waveform.
    pub pcm: Pcm,
    /// The generated latent, in its dynamic edge representation for export.
    pub latent: AnyLatent,
    /// The stamped provenance record (PRD §18.2).
    pub artifact: GeneratedArtifact,
}

impl<E, G, C, K> GenerationPipeline<E, G, C, K>
where
    E: SourceEncoder,
    G: LatentGenerator<K>,
    C: AudioDecoder<K>,
    K: LatentKind,
{
    /// Build a pipeline from its three stages.
    pub fn new(encoder: E, generator: G, decoder: C) -> Self {
        Self {
            encoder,
            generator,
            decoder,
            _kind: PhantomData,
        }
    }

    /// Encode `source` into conditioning.
    pub fn encode(&self, source: &SourceBatch) -> Result<Conditioning> {
        self.encoder.encode(source)
    }

    /// Run the full pipeline from source data to a waveform.
    pub fn generate(&self, source: &SourceBatch, params: &GenerationParams) -> Result<Pcm> {
        let conditioning = self.encoder.encode(source)?;
        self.generate_from_conditioning(&conditioning, params)
    }

    /// Run the pipeline from pre-computed conditioning.
    pub fn generate_from_conditioning(
        &self,
        conditioning: &Conditioning,
        params: &GenerationParams,
    ) -> Result<Pcm> {
        let latent = self.generator.generate(conditioning, params)?;
        self.decoder.decode(&latent)
    }

    /// Run the full pipeline and return waveform, latent, and stamped artifact.
    ///
    /// The `context` supplies the run/experiment facts the pipeline does not
    /// hold ([`ArtifactContext`]); everything else is derived from the call so it
    /// cannot drift from what was generated: the [`SourceFingerprint`] from the
    /// real batch, the codec's sample rate from the decoder's clock, the latent
    /// kind from `K`, and the generation record from `params` and the context's
    /// guidance schedule.
    pub fn generate_run(
        &self,
        source: &SourceBatch,
        params: &GenerationParams,
        context: ArtifactContext,
    ) -> Result<GeneratedRun> {
        let source_fingerprint = SourceFingerprint::of(source)?;
        let conditioning = self.encoder.encode(source)?;
        let latent = self.generator.generate(&conditioning, params)?;
        let pcm = self.decoder.decode(&latent)?;

        let sample_rate = self.decoder.time_base().sample_rate();
        let generation = generation_record(params, context.guidance_schedule);
        let stamp = context.into_stamp(source_fingerprint, sample_rate, K::TAG, generation);
        let artifact = GeneratedArtifact::stamp(stamp);

        Ok(GeneratedRun {
            pcm,
            latent: AnyLatent::from(latent),
            artifact,
        })
    }

    /// Run the full pipeline and return only the waveform plus its artifact.
    pub fn generate_with_artifact(
        &self,
        source: &SourceBatch,
        params: &GenerationParams,
        context: ArtifactContext,
    ) -> Result<(Pcm, GeneratedArtifact)> {
        let run = self.generate_run(source, params, context)?;
        Ok((run.pcm, run.artifact))
    }
}
