use burn::prelude::*;
use burn::tensor::{FloatDType, TensorData};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};

use helena::{
    Conditioning, Continuous, Error, FrameSeq, GenerationParams, Latent, LatentGenerator, Result,
    TimeBase,
};

use super::super::Mlp;
use super::input::{
    conditioning_vector, frame_count, guidance_scale, seed_and_temperature, time_conditioned_input,
};

pub(super) fn require_f32_defaults(dtype: FloatDType) -> Result<()> {
    if dtype != FloatDType::F32 {
        return Err(Error::validation(
            "MLP generation requires F32 device defaults",
        ));
    }
    Ok(())
}

// A fresh generator can be entirely lazy. Pin the dtype its first input will use.
pub(super) fn lock_f32_defaults(device: &Device) -> Result<()> {
    let settings =
        burn::backend::get_or_init_device_settings::<burn::backend::Dispatch>(device.as_dispatch());
    require_f32_defaults(settings.float_dtype)
}

/// The baseline continuous-latent generator.
pub struct MlpGenerator {
    pub(super) mlp: Mlp,
    pub(super) device: Device,
    pub(super) cond_dim: usize,
    pub(super) latent_dim: usize,
    pub(super) time_base: TimeBase,
}

impl MlpGenerator {
    /// The wrapped Burn module, for training and checkpointing.
    pub fn model(&self) -> &Mlp {
        &self.mlp
    }

    /// The latent clock this generator emits on.
    pub fn time_base(&self) -> TimeBase {
        self.time_base
    }

    /// Wrap an already-trained [`Mlp`] as a runnable generator on `time_base`.
    ///
    /// The latent rate is the clock's frames-per-second, derived from the codec
    /// side (`sample_rate / stride`), so the generator's frame count and the
    /// decoder's clock cannot disagree.
    pub fn from_model(model: Mlp, time_base: TimeBase) -> Result<Self> {
        model.validate_widths()?;
        let (in_features, latent_dim) = model.io_dims();
        let cond_dim = in_features.checked_sub(1).ok_or_else(|| {
            Error::validation("model input width must be cond_dim + 1 (at least 1)")
        })?;
        require_f32_defaults(model.device().settings().float_dtype)?;
        model.materialize_checked()?;
        let model = model.valid();
        let device = model.device();
        crate::validate_module_placement(&model, &device, burn::tensor::DType::F32)?;
        lock_f32_defaults(&device)?;
        Ok(Self {
            mlp: model,
            device,
            cond_dim,
            latent_dim,
            time_base,
        })
    }

    fn frame_count(&self, duration_seconds: f32) -> Result<usize> {
        frame_count(duration_seconds, self.time_base.frames_per_second() as f32)
    }
}

impl LatentGenerator<Continuous> for MlpGenerator {
    fn generate(
        &self,
        conditioning: &Conditioning,
        params: &GenerationParams,
    ) -> Result<Latent<Continuous>> {
        require_f32_defaults(self.device.settings().float_dtype)?;
        let mut cond = conditioning_vector(conditioning, self.cond_dim)?;
        let guidance = guidance_scale(params.guidance);
        // `is_neutral()` replaces the old `== 1.0` check: neutral guidance leaves
        // the conditioning untouched.
        if !params.guidance.is_neutral() {
            for c in &mut cond {
                *c *= guidance;
            }
            if let Some(pos) = cond.iter().position(|c| !c.is_finite()) {
                return Err(Error::validation(format!(
                    "conditioning became non-finite at index {pos} after scaling by \
                     guidance ({guidance}); reduce guidance"
                )));
            }
        }
        let frames = self.frame_count(params.duration.seconds())?;
        let (seed, temperature) = seed_and_temperature(&params.seed);
        let input = time_conditioned_input(&cond, frames)?;
        let x = Tensor::<2>::from_data(
            TensorData::new(input, [frames, self.cond_dim + 1]),
            &self.device,
        );
        let y = self.mlp.forward(x)?;
        debug_assert_eq!(y.dims(), [frames, self.latent_dim]);

        let mut values = y
            .try_into_data()
            .map_err(|e| Error::validation(format!("cannot read MlpGenerator output: {e}")))?
            .try_into_vec::<f32>()
            .map_err(|e| Error::validation(format!("MlpGenerator requires F32 output: {e}")))?;
        perturb(&mut values, temperature, seed)?;

        // `FrameSeq::new` re-proves rank-2-ness, dim ≥ 1, and finiteness, so a
        // divergent (non-finite) latent fails closed here rather than at a consumer.
        let repr = FrameSeq::new(frames, self.latent_dim, values).map_err(|e| match e {
            Error::NonFinite { .. } => Error::validation(format!(
                "generated latent is non-finite; reduce temperature ({temperature})"
            )),
            other => other,
        })?;
        Ok(Latent::new(repr, self.time_base))
    }
}

fn perturb(values: &mut [f32], temperature: f32, seed: Option<u64>) -> Result<()> {
    if temperature == 0.0 {
        return Ok(());
    }
    // `Temperature` guarantees finite and positive, but the *sampling range*
    // `[-t, t)` has width `2t`, which overflows to non-finite for a temperature
    // near `f32::MAX`; sampling such a range would panic in `rand`. Reject it as a
    // validation error (the caller should lower the temperature) rather than trip a
    // panic — the fail-closed discipline the old `checked_temperature` applied.
    if !(temperature + temperature).is_finite() {
        return Err(Error::validation(format!(
            "temperature {temperature} yields a non-finite sampling range; reduce it"
        )));
    }
    let mut rng = match seed {
        Some(seed) => StdRng::seed_from_u64(seed),
        None => StdRng::try_from_os_rng().map_err(|e| {
            Error::Io(std::io::Error::other(format!(
                "OS entropy unavailable for unseeded generation: {e}"
            )))
        })?,
    };
    for value in values.iter_mut() {
        *value += rng.random_range(-temperature..temperature);
    }
    Ok(())
}
