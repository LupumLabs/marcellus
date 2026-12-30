use burn::module::{Module, ModuleMapper, Param};
use burn::tensor::{Device, Tensor};
use helena_model::DenoiserConfig;

use super::*;
use crate::DiffusionTrainerConfig;

#[test]
fn save_denoiser_then_load_diffusion_generator_round_trips() {
    let device = helena_model::cpu_device();
    device.seed(0);
    let (latent_dim, cond_dim, time_dim, hidden_dim) = (2, 2, 8, 16);
    let clock = latent_clock(4);

    let norm = LatentNorm::new(vec![1.5, -0.5], vec![2.0, 0.5], LatentNorm::DEFAULT_EPS).unwrap();
    let schedule = CosineSchedule::default();
    let denoiser = MlpDenoiserConfig::new(latent_dim, cond_dim, time_dim, hidden_dim).init(&device);

    let dir = tempfile::tempdir().unwrap();
    let meta = DiffusionCheckpointMeta::save_denoiser(
        dir.path(),
        &denoiser,
        &norm,
        schedule,
        "run-diff",
        7,
        recipe("a"),
    )
    .unwrap();
    // The keyed format commits to a stable per-step name.
    assert_eq!(
        meta.provenance.weights_file.to_str().unwrap(),
        "weights-7.helw",
        "unexpected blob name"
    );
    assert!(dir.path().join(DIFFUSION_META_FILE).exists());

    let in_memory = DiffusionGenerator::new(denoiser, norm, schedule, clock, steps()).unwrap();

    let config = MlpDenoiserConfig::new(latent_dim, cond_dim, time_dim, hidden_dim);
    let (loaded, restored) = load_diffusion_generator(
        dir.path(),
        &config,
        &recipe("a"),
        clock,
        steps(),
        GuidanceSchedule::Constant,
        &device,
    )
    .unwrap();
    assert_eq!(loaded.provenance.run_id, "run-diff");
    assert_eq!(loaded.provenance.step, 7);

    let c = conditioning([0.3, -0.4]);
    let p = deterministic(1.0);
    // Both generators emit `Latent<Continuous>` (kind is a type parameter now).
    assert_eq!(
        in_memory.generate(&c, &p).unwrap(),
        restored.generate(&c, &p).unwrap()
    );
}

// Every leaf is tiny. Only MappedLayer needs realization to reveal its fault.
#[derive(Clone, Copy)]
enum LazyPrior {
    Truncated,
    WrongTailShape,
    WrongOutput([u64; 2]),
    MalformedLayer([usize; 2]),
    MappedLayer,
    WrongTailDevice,
    ZeroHidden,
}

impl ModuleMapper for LazyPrior {
    fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
        let mut shape: [usize; D] = p.lazy_shape().dims();
        if matches!(self, Self::MappedLayer) {
            if shape.as_slice() == [4, 2] {
                shape.copy_from_slice(&[1, 8]);
                return p.init_mapper(move |weight| weight.reshape(shape));
            }
            return p;
        }
        let mut device = p.lazy_device();
        match self {
            Self::MalformedLayer(dims) if shape.as_slice() == [4, 2] => shape.copy_from_slice(dims),
            Self::WrongTailDevice if shape.as_slice() == [2] => device = device.autodiff(),
            _ => {}
        }
        Param::uninitialized(
            p.id,
            |_, _| panic!("invalid prior initialized a lazy weight"),
            device,
            false,
            shape.into(),
        )
    }
}

impl DenoiserConfig for LazyPrior {
    type Denoiser = helena_model::MlpDenoiser;

    fn dims(&self) -> (usize, usize, usize) {
        (2, 2, 8)
    }

    fn build_denoiser(&self, device: &Device) -> Self::Denoiser {
        let mut fault = *self;
        let hidden = match self {
            Self::ZeroHidden => 0,
            _ => 4,
        };
        MlpDenoiserConfig::new(2, 2, 8, hidden)
            .init(device)
            .map(&mut fault)
    }
}

// HELW v2 ends here with [4, 2] and [2]. Each record has a six-byte
// header (u32 key length, one-byte key and rank), u64 dims and F32 values.
fn corrupt_output(path: &Path, fault: LazyPrior) {
    let mut bytes = std::fs::read(path).unwrap();
    let bias = bytes.len() - (8 + 2 * 4);
    let weight = bias - (6 + 2 * 8 + 8 * 4);
    assert_eq!(&bytes[bias - 2..bias], b"3\x01");
    assert_eq!(&bytes[weight - 2..weight], b"2\x02");
    match fault {
        LazyPrior::WrongTailShape => {
            bytes[bias..bias + 8].copy_from_slice(&1u64.to_le_bytes());
            bytes.truncate(bytes.len() - 4);
        }
        LazyPrior::WrongOutput([rows, cols]) => {
            bytes[weight..weight + 8].copy_from_slice(&rows.to_le_bytes());
            bytes[weight + 8..weight + 16].copy_from_slice(&cols.to_le_bytes());
        }
        _ => unreachable!(),
    }
    std::fs::write(path, bytes).unwrap();
}

fn reject_lazy_prior(config: LazyPrior) -> Error {
    let device = helena_model::cpu_device();
    let dir = tempfile::tempdir().unwrap();
    let source = MlpDenoiserConfig::new(2, 2, 8, 4).init(&device);
    let meta = DiffusionCheckpointMeta::save_denoiser(
        dir.path(),
        &source,
        &identity_norm(2),
        CosineSchedule::default(),
        "lazy",
        1,
        recipe("lazy"),
    )
    .unwrap();
    let path = dir.path().join(meta.provenance.weights_file);
    match config {
        LazyPrior::Truncated => std::fs::write(path, b"HELW").unwrap(),
        LazyPrior::WrongTailShape | LazyPrior::WrongOutput(_) => corrupt_output(&path, config),
        _ => {}
    }
    match load_diffusion_prior(
        dir.path(),
        &config,
        &recipe("lazy"),
        latent_clock(4),
        &device,
    ) {
        Err(error) => error,
        Ok(_) => panic!("malformed prior accepted"),
    }
}

#[test]
fn zero_width_prior_rejects_before_loading_weights() {
    assert!(
        matches!(reject_lazy_prior(LazyPrior::ZeroHidden), Error::Validation(msg) if msg.contains("width"))
    );
}

#[test]
fn zero_width_denoiser_rejects_before_creating_directory() {
    let device = helena_model::cpu_device();
    reject_publication(MlpDenoiserConfig::new(2, 2, 8, 0).init(&device));
}

#[test]
fn malformed_mlp_rejects_before_checkpoint_publication() {
    for dims in [[3, 2], [1, 8], [2, 4]] {
        let denoiser = LazyPrior::MalformedLayer(dims).build_denoiser(&helena_model::cpu_device());
        reject_publication(denoiser);
    }
}

#[test]
fn mapped_mlp_rejects_before_checkpoint_publication() {
    let denoiser = LazyPrior::MappedLayer.build_denoiser(&helena_model::cpu_device());
    reject_publication(denoiser);
}

#[test]
fn malformed_mlp_rejects_before_trainer_admission() {
    let device = helena_model::cpu_device().autodiff();
    for dims in [[3, 2], [1, 8], [2, 4]] {
        let denoiser = LazyPrior::MalformedLayer(dims).build_denoiser(&device);
        let result = DiffusionTrainerConfig::new(2, 2, 8, 4).from_denoiser(
            denoiser,
            identity_norm(2),
            Default::default(),
        );
        assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("width")));
    }
}

#[test]
fn zero_conditioning_mlp_enters_training_and_reloads() {
    use crate::trainer::SaveCheckpoint;

    let device = helena_model::cpu_device();
    let config = MlpDenoiserConfig::new(2, 0, 8, 4);
    let trainer = DiffusionTrainerConfig::new(2, 0, 8, 4)
        .from_denoiser(
            config.init(&device.clone().autodiff()),
            identity_norm(2),
            Default::default(),
        )
        .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let tag = recipe("null");
    trainer
        .save_checkpoint(dir.path(), "null", 0, &tag)
        .unwrap();
    load_diffusion_prior(dir.path(), &config, &tag, latent_clock(4), &device).unwrap();
}

fn reject_publication(denoiser: helena_model::MlpDenoiser) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("invalid");
    let result = DiffusionCheckpointMeta::save_denoiser(
        &path,
        &denoiser,
        &identity_norm(2),
        CosineSchedule::default(),
        "invalid",
        1,
        recipe("invalid"),
    );
    assert!(!path.exists());
    assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("width")));
}

#[test]
fn truncated_prior_rejects_before_any_lazy_initializer() {
    assert!(
        matches!(reject_lazy_prior(LazyPrior::Truncated), Error::Checkpoint(msg) if msg.contains("truncated"))
    );
}

#[test]
fn late_prior_shape_mismatch_rejects_before_any_lazy_initializer() {
    assert!(
        matches!(reject_lazy_prior(LazyPrior::WrongTailShape), Error::Checkpoint(msg) if msg.contains("dims"))
    );
}

#[test]
fn late_prior_same_size_shape_rejects_before_any_lazy_initializer() {
    let error = reject_lazy_prior(LazyPrior::WrongOutput([1, 8]));
    assert!(matches!(error, Error::Checkpoint(msg) if msg.contains("dims")));
}

#[test]
fn late_prior_transpose_rejects_before_any_lazy_initializer() {
    let error = reject_lazy_prior(LazyPrior::WrongOutput([2, 4]));
    assert!(matches!(error, Error::Checkpoint(msg) if msg.contains("dims")));
}

#[test]
fn late_prior_device_mismatch_rejects_before_any_lazy_initializer() {
    assert!(
        matches!(reject_lazy_prior(LazyPrior::WrongTailDevice), Error::Validation(msg) if msg.contains("requested device"))
    );
}

#[test]
fn load_diffusion_generator_rejects_dim_mismatch() {
    let device = helena_model::cpu_device();
    device.seed(0);
    let denoiser = MlpDenoiserConfig::new(2, 2, 8, 16).init(&device);
    let dir = tempfile::tempdir().unwrap();
    DiffusionCheckpointMeta::save_denoiser(
        dir.path(),
        &denoiser,
        &identity_norm(2),
        CosineSchedule::default(),
        "r",
        0,
        recipe("a"),
    )
    .unwrap();

    let wrong_split = MlpDenoiserConfig::new(2, 3, 7, 16);
    assert!(matches!(
        load_diffusion_generator(
            dir.path(),
            &wrong_split,
            &recipe("a"),
            latent_clock(4),
            steps(),
            GuidanceSchedule::Constant,
            &device
        ),
        Err(Error::Checkpoint(_))
    ));
}

#[test]
fn load_diffusion_generator_rejects_recipe_mismatch() {
    let device = helena_model::cpu_device();
    device.seed(0);
    let denoiser = MlpDenoiserConfig::new(2, 2, 8, 16).init(&device);
    let dir = tempfile::tempdir().unwrap();
    DiffusionCheckpointMeta::save_denoiser(
        dir.path(),
        &denoiser,
        &identity_norm(2),
        CosineSchedule::default(),
        "r",
        0,
        recipe("trained"),
    )
    .unwrap();

    let config = MlpDenoiserConfig::new(2, 2, 8, 16);
    assert!(matches!(
        load_diffusion_generator(
            dir.path(),
            &config,
            &recipe("other"),
            latent_clock(4),
            steps(),
            GuidanceSchedule::Constant,
            &device
        ),
        Err(Error::Checkpoint(_))
    ));
    assert!(
        load_diffusion_generator(
            dir.path(),
            &config,
            &recipe("trained"),
            latent_clock(4),
            steps(),
            GuidanceSchedule::Constant,
            &device
        )
        .is_ok()
    );
}

#[test]
fn save_denoiser_rejects_normalization_width_mismatch() {
    let device = helena_model::cpu_device();
    device.seed(0);
    let denoiser = MlpDenoiserConfig::new(2, 2, 8, 16).init(&device);
    let dir = tempfile::tempdir().unwrap();
    assert!(matches!(
        DiffusionCheckpointMeta::save_denoiser(
            dir.path(),
            &denoiser,
            &identity_norm(3),
            CosineSchedule::default(),
            "r",
            0,
            recipe("a"),
        ),
        Err(Error::Shape { expected, actual }) if expected == vec![2] && actual == vec![3]
    ));
    assert!(!dir.path().join(DIFFUSION_META_FILE).exists());
    assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 0);
}

#[test]
fn diffusion_sidecar_round_trips_through_the_versioned_envelope() {
    let norm =
        LatentNorm::new(vec![0.25, -0.75], vec![1.25, 3.0], LatentNorm::DEFAULT_EPS).unwrap();
    let schedule = CosineSchedule::new(0.012).unwrap();
    let meta = DiffusionCheckpointMeta {
        provenance: CheckpointMeta::new("r", 3, recipe("a"), "weights-3.helw").unwrap(),
        latent_dim: 2,
        cond_dim: 4,
        time_dim: 8,
        normalization: norm.clone(),
        schedule,
    };
    let dir = tempfile::tempdir().unwrap();
    meta.save(dir.path().join(DIFFUSION_META_FILE)).unwrap();
    let loaded = DiffusionCheckpointMeta::load_from_dir(dir.path()).unwrap();

    assert_eq!(loaded.provenance.step, 3);
    assert_eq!(
        (loaded.latent_dim, loaded.cond_dim, loaded.time_dim),
        (2, 4, 8)
    );
    assert_eq!(loaded.normalization, norm);
    assert_eq!(loaded.schedule, schedule);
}
