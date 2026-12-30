use super::*;
use helena::{
    AudioDecoder, ChannelLayout, Clocked, Continuous, Error, FrameSeq, Latent, Pcm, Result,
    SampleRate, Tensor, TimeBase,
};
use std::num::{NonZeroU32, NonZeroUsize};

fn time_base() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(100).unwrap(),
        NonZeroU32::new(1).unwrap(),
    )
}

fn mono(samples: Vec<f32>) -> Pcm {
    Pcm::new(
        SampleRate::try_from(100).unwrap(),
        ChannelLayout::Mono,
        samples,
    )
    .unwrap()
}

/// A fake continuous codec: each latent row sums to one output sample, and
/// the mean-abs of a clip scales per-dimension KL. It ticks on a
/// one-sample-per-frame clock so a projected latent decodes 1:1.
struct FakeCodec {
    latent_dim: usize,
}

impl FakeCodec {
    fn new(latent_dim: usize) -> Self {
        Self { latent_dim }
    }
}

impl Clocked for FakeCodec {
    fn time_base(&self) -> TimeBase {
        time_base()
    }
}

impl AudioDecoder<Continuous> for FakeCodec {
    fn decode(&self, latent: &Latent<Continuous>) -> Result<Pcm> {
        let seq = latent.repr();
        let mut samples = Vec::with_capacity(seq.frames());
        for frame in 0..seq.frames() {
            samples.push(seq.frame(frame).iter().sum::<f32>());
        }
        mono_result(samples)
    }
}

fn mono_result(samples: Vec<f32>) -> Result<Pcm> {
    Pcm::new(
        SampleRate::try_from(100).unwrap(),
        ChannelLayout::Mono,
        samples,
    )
}

impl BatchedAudioCodec for FakeCodec {
    fn decode_batch(&self, latents: &[Latent<Continuous>]) -> Result<Vec<Pcm>> {
        latents.iter().map(|latent| self.decode(latent)).collect()
    }
}

impl EncoderKlSampler for FakeCodec {
    fn mean_kl_by_latent_dim(&self, pcm: &Pcm) -> Result<Vec<f64>> {
        let mean_abs = pcm.samples().iter().map(|s| s.abs() as f64).sum::<f64>()
            / pcm.samples().len().max(1) as f64;
        Ok((0..self.latent_dim)
            .map(|dim| mean_abs * (dim + 1) as f64)
            .collect())
    }
}

struct BadBatchCodec;

impl Clocked for BadBatchCodec {
    fn time_base(&self) -> TimeBase {
        time_base()
    }
}

impl AudioDecoder<Continuous> for BadBatchCodec {
    fn decode(&self, _latent: &Latent<Continuous>) -> Result<Pcm> {
        mono_result(vec![0.0])
    }
}

impl BatchedAudioCodec for BadBatchCodec {
    fn decode_batch(&self, _latents: &[Latent<Continuous>]) -> Result<Vec<Pcm>> {
        Ok(vec![mono(vec![0.0]), mono(vec![1.0])])
    }
}

fn nz(value: usize) -> NonZeroUsize {
    NonZeroUsize::new(value).unwrap()
}

#[test]
fn single_generated_decode_requires_one_waveform() {
    let codec = BadBatchCodec;
    let latent = Latent::new(FrameSeq::new(1, 1, vec![0.0]).unwrap(), codec.time_base());

    let err = codec
        .decode_generated(&latent, GeneratedDecodeConditioning::latent_only())
        .unwrap_err();

    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
    assert!(err.to_string().contains("expected 1"));
}

#[test]
fn frame_energy_constant_conditioning_is_validated() {
    assert!(GeneratedDecodeConditioning::frame_energy_constant(0, 0.0).is_err());
    assert!(GeneratedDecodeConditioning::frame_energy_constant(1, -0.1).is_err());
    assert!(GeneratedDecodeConditioning::frame_energy_constant(1, f32::NAN).is_err());
    assert!(GeneratedDecodeConditioning::frame_energy_constant(1, 1.25).is_ok());

    let GeneratedDecodeConditioning::FrameEnergyConstant(conditioning) =
        GeneratedDecodeConditioning::frame_energy_constant(2, 0.25).unwrap()
    else {
        panic!("expected frame-energy conditioning");
    };
    assert_eq!(conditioning.channels(), 2);
    assert_eq!(conditioning.value(), 0.25);
}

#[test]
fn measures_complete_acceptance_report() {
    let codec = FakeCodec::new(2);
    let surface =
        LatentControlSurface::new([0.0, 0.0], vec![vec![1.0, 0.0], vec![0.0, 1.0]]).unwrap();
    let descriptor = WaveformSummaryDescriptor;
    let active = ActiveLatentParts::new(4, 2, 2, [1.0, 3.0]).unwrap();
    let sweeps = [ControlSweep::new(0, 0.0, 1.0, nz(3), nz(2)).unwrap()];
    let sensitivity = SensitivityProbe::new(
        ControlPath::new(Tensor::new([2, 2], vec![0.0, 0.0, 0.5, 0.5]).unwrap()).unwrap(),
        0.25,
        nz(1),
    )
    .unwrap();
    let runtime = RuntimeProbe::new([
        ControlPath::new(Tensor::new([1, 2], vec![0.0, 0.0]).unwrap()).unwrap(),
        ControlPath::new(Tensor::new([2, 2], vec![0.2, 0.0, 0.4, 0.0]).unwrap()).unwrap(),
    ])
    .unwrap();
    let in_domain = [mono(vec![1.0, -1.0])];
    let probe = [mono(vec![2.0, -2.0])];

    let report = measure_synth_acceptance(
        &codec,
        &surface,
        &descriptor,
        SynthAcceptanceSpec {
            active,
            generated_conditioning: GeneratedDecodeConditioning::latent_only(),
            sweeps: &sweeps,
            sensitivity: &sensitivity,
            runtime: &runtime,
            in_domain_pcm: &in_domain,
            probe_pcm: &probe,
        },
    )
    .unwrap();

    assert_eq!(report.active().active_rank(), 2);
    assert_eq!(report.active().top_active_kl_fraction(), Some(1.0));
    assert_eq!(report.sweeps().len(), 1);
    assert_eq!(report.sweeps()[0].continuity().frames(), 3);
    assert_eq!(report.sweeps()[0].continuity().descriptor_dim(), 5);
    assert!(report.ood_kl().probe_mean_kl() > report.ood_kl().in_domain_mean_kl());
    let sensitivity: LocalSensitivity = report.sensitivity();
    assert_eq!(sensitivity.point_count(), 2);
    assert_eq!(report.runtime().observation_count(), 2);
}

#[test]
fn validates_probe_shapes_and_parameters() {
    assert!(ControlPath::new(Tensor::new([0, 2], Vec::<f32>::new()).unwrap()).is_err());
    assert!(ControlPath::new(Tensor::new([1, 1], vec![f32::NAN]).unwrap()).is_err());
    assert!(ControlSweep::new(0, 0.0, 0.0, nz(2), nz(1)).is_err());
    assert!(ControlSweep::new(0, 0.0, 1.0, nz(1), nz(1)).is_err());
    assert!(
        SensitivityProbe::new(
            ControlPath::new(Tensor::new([1, 0], Vec::<f32>::new()).unwrap()).unwrap(),
            0.1,
            nz(1),
        )
        .is_err()
    );
    assert!(
        RuntimeProbe::new([
            ControlPath::new(Tensor::new([1, 1], vec![0.0]).unwrap()).unwrap(),
            ControlPath::new(Tensor::new([1, 2], vec![0.0, 0.0]).unwrap()).unwrap(),
        ])
        .is_err()
    );
}

#[test]
fn sweep_axis_must_exist_on_surface() {
    let codec = FakeCodec::new(2);
    let surface = LatentControlSurface::new([0.0, 0.0], vec![vec![1.0, 0.0]]).unwrap();
    let descriptor = WaveformSummaryDescriptor;
    let sweeps = [ControlSweep::new(1, 0.0, 1.0, nz(2), nz(1)).unwrap()];

    assert!(
        measure_control_sweeps(
            &codec,
            &surface,
            &descriptor,
            GeneratedDecodeConditioning::latent_only(),
            &sweeps,
        )
        .is_err()
    );
}

#[test]
fn complete_report_requires_active_parts_to_match_surface() {
    let codec = FakeCodec::new(2);
    let surface = LatentControlSurface::new([0.0, 0.0], vec![vec![1.0, 0.0]]).unwrap();
    let descriptor = WaveformSummaryDescriptor;
    let active = ActiveLatentParts::new(4, 2, 2, [1.0, 1.0]).unwrap();
    let sweeps = [ControlSweep::new(0, 0.0, 1.0, nz(2), nz(1)).unwrap()];
    let sensitivity = SensitivityProbe::new(
        ControlPath::new(Tensor::new([1, 1], vec![0.0]).unwrap()).unwrap(),
        0.25,
        nz(1),
    )
    .unwrap();
    let runtime =
        RuntimeProbe::new([ControlPath::new(Tensor::new([1, 1], vec![0.0]).unwrap()).unwrap()])
            .unwrap();
    let waveforms = [mono(vec![1.0])];

    assert!(
        measure_synth_acceptance(
            &codec,
            &surface,
            &descriptor,
            SynthAcceptanceSpec {
                active,
                generated_conditioning: GeneratedDecodeConditioning::latent_only(),
                sweeps: &sweeps,
                sensitivity: &sensitivity,
                runtime: &runtime,
                in_domain_pcm: &waveforms,
                probe_pcm: &waveforms,
            },
        )
        .is_err()
    );
}

#[test]
fn summary_descriptor_rejects_empty_waveforms() {
    let descriptor = WaveformSummaryDescriptor;
    assert!(descriptor.describe(&mono(Vec::new())).is_err());
}
