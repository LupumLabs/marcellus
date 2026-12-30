use burn::tensor::{Tensor, TensorData};
use helena::{AudioEncoder, ChannelLayout, Continuous, Error, Latent, Pcm, Result, SampleRate};
use helena_dsp::{HAAR_BANDS, HaarBand, HaarBands, HaarFilterbank, HaarNormalization};
use helena_model::detail::{HaarDetailDecoder, HaarDetailEncoder};
use helena_model::{
    BandCodeSet, DETAIL_ADAPTER_INPUT_STRIDE, HaarDetailAdapter, HaarDetailAdapterCheckpointMeta,
    HaarDetailAdapterInput, HaarDetailCarrierFeatureBatch, VaeConditioningConfig,
    VaeFrameConditioning,
};

use super::code::{HaarDetailCodePair, code_pair};
use crate::vae::{VaeCodec, VaeDecodeInput, tensor_vec};

pub(super) const BANDS: [HaarBand; HAAR_BANDS] = [
    HaarBand::Low,
    HaarBand::LowMid,
    HaarBand::HighMid,
    HaarBand::High,
];

/// Fixed adapter ownership-control outputs for one held-out waveform set.
pub struct HaarDetailAdapterEvaluation {
    carriers: Vec<Pcm>,
    code_pairs: Vec<HaarDetailCodePair>,
    identity: Vec<Pcm>,
    zero: Vec<Pcm>,
    temporal_mean: Vec<Pcm>,
    mismatch: Vec<Pcm>,
    band_ablations: [Vec<Pcm>; HAAR_BANDS],
}

impl HaarDetailAdapterEvaluation {
    /// Frozen source-VAE carrier for each target waveform.
    pub fn carriers(&self) -> &[Pcm] {
        &self.carriers
    }

    /// Adapter and frozen-teacher code pairs in target-window order.
    pub fn code_pairs(&self) -> &[HaarDetailCodePair] {
        &self.code_pairs
    }

    /// Detail decoded from each waveform's own adapter prediction.
    pub fn identity(&self) -> &[Pcm] {
        &self.identity
    }

    /// Detail decoded after zeroing every predicted code group.
    pub fn zero(&self) -> &[Pcm] {
        &self.zero
    }

    /// Detail decoded from within-window temporal-mean predictions.
    pub fn temporal_mean(&self) -> &[Pcm] {
        &self.temporal_mean
    }

    /// Detail decoded from the caller-authenticated mismatched prediction.
    pub fn mismatch(&self) -> &[Pcm] {
        &self.mismatch
    }

    /// Detail decoded after zeroing one predicted band.
    pub fn band_ablation(&self, band: HaarBand) -> &[Pcm] {
        &self.band_ablations[band.index()]
    }
}

struct HaarDetailAdapterCodeAnalysis {
    carrier: Pcm,
    codes: BandCodeSet,
    code_pair: HaarDetailCodePair,
}

/// Evaluation-only composition with the frozen teacher encoder and runtime decoder.
pub struct HaarDetailAdapterEvaluator {
    vae: VaeCodec,
    adapter: HaarDetailAdapter,
    teacher: HaarDetailEncoder,
    decoder: HaarDetailDecoder,
    conditioning: VaeConditioningConfig,
    normalization: HaarNormalization,
    device: burn::tensor::Device,
    rate: SampleRate,
    layout: ChannelLayout,
}

impl HaarDetailAdapterEvaluator {
    pub(super) fn new(
        meta: &HaarDetailAdapterCheckpointMeta,
        vae: helena_model::Vae,
        adapter: HaarDetailAdapter,
        teacher: HaarDetailEncoder,
        decoder: HaarDetailDecoder,
        device: burn::tensor::Device,
    ) -> Result<Self> {
        let source = meta.source.probe();
        if adapter.config() != &meta.config
            || adapter.normalization() != source.normalization.fingerprint()
            || decoder.normalization() != source.normalization.fingerprint()
        {
            return Err(Error::Checkpoint(
                "Haar detail adapter composition does not match checkpoint metadata".to_owned(),
            ));
        }
        let vae = VaeCodec::new(vae, device.clone())?;
        helena_model::validate_module_placement(&adapter, &device, burn::tensor::DType::F32)?;
        helena_model::validate_module_placement(&teacher, &device, burn::tensor::DType::F32)?;
        helena_model::validate_module_placement(&decoder, &device, burn::tensor::DType::F32)?;
        if vae.latent_dim() != meta.config.latent_dim() {
            return Err(Error::Checkpoint(
                "Haar detail adapter latent width does not match source VAE".to_owned(),
            ));
        }
        Ok(Self {
            rate: SampleRate::try_from(source.source.vae().config.synth.sample_rate)?,
            layout: ChannelLayout::from_channels(source.source.vae().config.synth.channels)?,
            conditioning: source.source.vae().config.conditioning,
            normalization: source.normalization.clone(),
            vae,
            adapter,
            teacher,
            decoder,
            device,
        })
    }

    /// Encode each waveform once and evaluate every fixed adapter ownership control.
    pub fn evaluate_batch(
        &self,
        originals: &[Pcm],
        mismatch_indices: &[usize],
    ) -> Result<HaarDetailAdapterEvaluation> {
        crate::vae::haar_detail::validate_mismatch_indices(originals.len(), mismatch_indices)?;
        let mut carriers = Vec::with_capacity(originals.len());
        let mut codes = Vec::with_capacity(originals.len());
        let mut code_pairs = Vec::with_capacity(originals.len());
        for original in originals {
            let analysis = self.analyze_code(original)?;
            carriers.push(analysis.carrier);
            codes.push(analysis.codes);
            code_pairs.push(analysis.code_pair);
        }
        let identity = self.decode_all(codes.clone())?;
        let zero = self.decode_all(codes.iter().cloned().map(BandCodeSet::zeroed).collect())?;
        let temporal_mean = self.decode_all(
            codes
                .iter()
                .cloned()
                .map(BandCodeSet::temporal_mean)
                .collect(),
        )?;
        let mismatch = self.decode_all(
            mismatch_indices
                .iter()
                .map(|&index| codes[index].clone())
                .collect(),
        )?;
        let mut band_ablations: [Vec<Pcm>; HAAR_BANDS] = std::array::from_fn(|_| Vec::new());
        for band in BANDS {
            band_ablations[band.index()] = self.decode_all(
                codes
                    .iter()
                    .cloned()
                    .map(|codes| codes.ablate(band))
                    .collect::<Result<Vec<_>>>()?,
            )?;
        }
        Ok(HaarDetailAdapterEvaluation {
            carriers,
            code_pairs,
            identity,
            zero,
            temporal_mean,
            mismatch,
            band_ablations,
        })
    }

    /// Compare adapter predictions with frozen-teacher codes without decoding controls.
    pub fn evaluate_code_pairs(&self, originals: &[Pcm]) -> Result<Vec<HaarDetailCodePair>> {
        originals
            .iter()
            .map(|original| {
                self.analyze_code(original)
                    .map(|analysis| analysis.code_pair)
            })
            .collect()
    }

    fn analyze_code(&self, original: &Pcm) -> Result<HaarDetailAdapterCodeAnalysis> {
        let latent = self.vae.encode(original)?;
        let carrier = self.carrier(original, &latent)?;
        let predicted = self.predict_codes(original.frames(), &latent, &carrier)?;
        let target_residual = waveform_residual(original, &carrier)?;
        let teacher = self
            .teacher
            .encode(crate::vae::haar_detail::normalized_signal_set(
                &target_residual,
                self.rate,
                self.layout,
                &self.normalization,
                &self.device,
            )?)?;
        let code_pair = code_pair(&predicted, &teacher)?;
        Ok(HaarDetailAdapterCodeAnalysis {
            carrier,
            codes: predicted,
            code_pair,
        })
    }

    fn carrier(&self, original: &Pcm, latent: &Latent<Continuous>) -> Result<Pcm> {
        let conditioning = match self.conditioning {
            VaeConditioningConfig::Disabled => None,
            VaeConditioningConfig::FrameEnergy { .. }
            | VaeConditioningConfig::FrameEnergyFilm { .. }
            | VaeConditioningConfig::FrameEnergyBodyFilm { .. } => {
                Some(VaeFrameConditioning::frame_energy(
                    self.layout.channels(),
                    original.samples(),
                    DETAIL_ADAPTER_INPUT_STRIDE,
                )?)
            }
        };
        let input = match &conditioning {
            Some(conditioning) => VaeDecodeInput::frame_conditioned(latent, conditioning),
            None => VaeDecodeInput::latent_only(latent),
        };
        let mut attribution = self.vae.decode_attribution_conditioned_batch(&[input])?;
        if attribution.len() != 1 {
            return Err(Error::validation(
                "source VAE did not return one carrier attribution",
            ));
        }
        Ok(attribution.remove(0).carrier().clone())
    }

    fn predict_codes(
        &self,
        waveform_samples: usize,
        latent: &Latent<Continuous>,
        carrier: &Pcm,
    ) -> Result<BandCodeSet> {
        let seq = latent.repr();
        let frames = seq.frames();
        let dim = seq.dim();
        let mut channel_major = vec![0.0; frames * dim];
        for frame in 0..frames {
            for dim_index in 0..dim {
                channel_major[dim_index * frames + frame] = seq.frame(frame)[dim_index];
            }
        }
        let latent = Tensor::from_data(
            TensorData::new(channel_major, [1, dim, frames]),
            &self.device,
        );
        let input = if self.adapter.config().input_path().requires_carrier_haar() {
            let features = HaarDetailCarrierFeatureBatch::analyze(
                self.layout,
                carrier.samples(),
                &self.normalization,
            )?;
            HaarDetailAdapterInput::with_carrier_haar(
                waveform_samples,
                latent,
                features.into_tensors(&self.device),
            )?
        } else {
            HaarDetailAdapterInput::new(waveform_samples, latent)?
        };
        self.adapter.forward(input)
    }

    fn decode_all(&self, codes: Vec<BandCodeSet>) -> Result<Vec<Pcm>> {
        codes.into_iter().map(|codes| self.decode(codes)).collect()
    }

    fn decode(&self, codes: BandCodeSet) -> Result<Pcm> {
        let bands = self.decoder.decode(codes)?;
        let original_len = bands.original_len();
        let frames = bands.frames();
        let channels = bands.batch();
        if channels != self.layout.channels() {
            return Err(Error::shape(
                vec![self.layout.channels(), 1, frames],
                vec![channels, 1, frames],
            ));
        }
        let values = [
            tensor_vec(bands.low().tensor().clone(), "adapter low band")?,
            tensor_vec(bands.low_mid().tensor().clone(), "adapter low-mid band")?,
            tensor_vec(bands.high_mid().tensor().clone(), "adapter high-mid band")?,
            tensor_vec(bands.high().tensor().clone(), "adapter high band")?,
        ];
        let mut channel_samples = Vec::with_capacity(channels);
        for channel in 0..channels {
            let normalized = HaarBands::new(
                original_len,
                std::array::from_fn(|band| {
                    values[band][channel * frames..(channel + 1) * frames].to_vec()
                }),
            )
            .map_err(|error| Error::validation(format!("adapter output failed: {error}")))?;
            let denormalized = self
                .normalization
                .denormalize(&normalized)
                .map_err(|error| {
                    Error::validation(format!("adapter denormalization failed: {error}"))
                })?;
            channel_samples.push(HaarFilterbank::synthesize(&denormalized));
        }
        let mut interleaved = Vec::with_capacity(original_len * channels);
        for frame in 0..original_len {
            for channel in &channel_samples {
                interleaved.push(channel[frame]);
            }
        }
        Pcm::new(self.rate, self.layout, interleaved)
    }
}

fn waveform_residual(original: &Pcm, carrier: &Pcm) -> Result<Pcm> {
    if original.rate() != carrier.rate()
        || original.layout() != carrier.layout()
        || original.frames() != carrier.frames()
    {
        return Err(Error::validation(
            "adapter target and carrier must share sample rate, layout, and frame count",
        ));
    }
    Pcm::new(
        original.rate(),
        original.layout(),
        original
            .samples()
            .iter()
            .zip(carrier.samples())
            .map(|(&target, &carrier)| target - carrier)
            .collect(),
    )
}
