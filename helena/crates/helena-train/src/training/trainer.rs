use std::path::Path;

use burn::module::Module;
use burn::optim::GradientsParams;
use burn::tensor::{Device, Tensor, TensorData};
use helena::{Error, RecipeFingerprint, Result};
use helena_model::{Mlp, conditioning_vector, time_conditioned_input};

use crate::checkpoint::CheckpointMeta;
use crate::trainer::{
    SaveCheckpoint, SteppableModule, SynchronizedTrainStep, TrainBatch, TrainStep,
    TrainStepMetrics, synchronize_backend,
};

/// A baseline MLP generator under training.
///
/// The model lives in a [`SteppableModule`] (Burn optimizer steps take the module by
/// value): present between steps by construction. The finite-positive learning rate is
/// validated once at construction (a [`LearningRate`](crate::LearningRate)), so the old
/// per-*step* re-check is gone.
pub struct MlpTrainer {
    pub(super) model: SteppableModule<Mlp>,
    pub(super) optimizer: burn::optim::ModuleOptimizer,
    pub(super) learning_rate: f64,
    pub(super) cond_dim: usize,
    pub(super) latent_dim: usize,
    pub(super) device: Device,
}

impl MlpTrainer {
    /// The trained module on the autodiff backend.
    pub fn model(&self) -> &Mlp {
        self.model.get()
    }

    /// The trained module projected onto the inference backend.
    pub fn trained_model(&self) -> Mlp {
        self.model().valid()
    }
}

impl TrainStep for MlpTrainer {
    type Batch = TrainBatch;

    fn train_step(&mut self, batch: &TrainBatch) -> Result<TrainStepMetrics> {
        let cond = conditioning_vector(&batch.conditioning, self.cond_dim)?;
        // The target is a `Latent<Continuous>`: continuous by type, rank-2 and finite by
        // `FrameSeq` construction — the old `AudioLatent` destructure and the non-finite
        // scan die with the enum.
        let target = batch.target.repr();
        let frames = target.frames();
        let latent_dim = target.dim();
        if latent_dim != self.latent_dim {
            return Err(Error::shape(vec![self.latent_dim], vec![latent_dim]));
        }
        let input = time_conditioned_input(&cond, frames)?;
        let x = Tensor::<2>::from_data(
            TensorData::new(input, [frames, self.cond_dim + 1]),
            &self.device,
        );
        let target = Tensor::<2>::from_data(
            TensorData::new(target.values().to_vec(), [frames, latent_dim]),
            &self.device,
        );

        let pred = self.model.get().forward(x)?;

        let diff = pred - target;
        let loss = diff.clone().mul(diff).mean();
        let loss_value = loss.clone().into_scalar::<f32>();
        let metrics = TrainStepMetrics::new(loss_value)?;

        let grads = loss.backward();
        let grads = GradientsParams::from_grads(grads, self.model.get());

        let learning_rate = self.learning_rate;
        let optimizer = &mut self.optimizer;
        self.model
            .step(|model| optimizer.step(learning_rate, model, grads));

        Ok(metrics)
    }
}

impl SynchronizedTrainStep for MlpTrainer {
    fn synchronize(&self) -> Result<()> {
        synchronize_backend(&self.device)
    }
}

impl SaveCheckpoint for MlpTrainer {
    fn save_checkpoint(
        &self,
        dir: &Path,
        run_id: &str,
        step: u64,
        recipe: &RecipeFingerprint,
    ) -> Result<CheckpointMeta> {
        CheckpointMeta::save_model(dir, &self.trained_model(), run_id, step, *recipe)
    }
}
