use burn::module::Param;
use burn::prelude::Module;
use burn::tensor::{Device, Tensor, TensorData};
use helena::{Error, Result};
use helena_model::{WaveformFrameCoordinate, WaveformMlp};
use rand::SeedableRng;
use rand::rngs::StdRng;
use rand_distr::{Distribution, StandardNormal};

const MAX_AUTO_DECODER_LATENTS: usize = 4096;
const MAX_AUTO_DECODER_LATENT_DIM: usize = 256;
const MAX_LATENT_ASSIGNMENT_ELEMENTS: usize = 128 << 20;

pub(super) fn validate_latent_table_shape(latent_count: usize, latent_dim: usize) -> Result<()> {
    if latent_count == 0 || latent_count > MAX_AUTO_DECODER_LATENTS {
        return Err(Error::validation(format!(
            "waveform_auto_decoder latent_count must be in 1..={MAX_AUTO_DECODER_LATENTS}"
        )));
    }
    if latent_dim == 0 || latent_dim > MAX_AUTO_DECODER_LATENT_DIM {
        return Err(Error::validation(format!(
            "waveform_auto_decoder latent_dim must be in 1..={MAX_AUTO_DECODER_LATENT_DIM}"
        )));
    }
    Ok(())
}

pub(super) fn validate_latent_init_scale(scale: f32) -> Result<()> {
    if !scale.is_finite() || scale < 0.0 {
        return Err(Error::validation(format!(
            "waveform_auto_decoder latent_init_scale must be finite and non-negative, got {scale}"
        )));
    }
    Ok(())
}

/// A learned latent table indexed by frame context.
#[derive(Module, Debug)]
pub struct WaveformLatentTable {
    latents: Param<Tensor<2>>,
    #[module(skip)]
    latent_count: usize,
    #[module(skip)]
    latent_dim: usize,
}

impl WaveformLatentTable {
    pub(super) fn new(
        latent_count: usize,
        latent_dim: usize,
        init_scale: f32,
        seed: u64,
        device: &Device,
    ) -> Result<Self> {
        validate_latent_table_shape(latent_count, latent_dim)?;
        validate_latent_init_scale(init_scale)?;
        // Commit F32 before either trainer starts generating latents on the host.
        crate::runtime::lock_training_defaults(device)?;
        let mut rng = StdRng::seed_from_u64(seed);
        let values = (0..latent_count * latent_dim)
            .map(|_| {
                if init_scale == 0.0 {
                    0.0
                } else {
                    let sample: f32 = StandardNormal.sample(&mut rng);
                    sample * init_scale
                }
            })
            .collect::<Vec<_>>();
        Ok(Self {
            latents: Param::from_tensor(Tensor::<2>::from_data(
                TensorData::new(values, [latent_count, latent_dim]),
                device,
            )),
            latent_count,
            latent_dim,
        })
    }

    /// Latent row count.
    pub fn latent_count(&self) -> usize {
        self.latent_count
    }

    /// Latent row width.
    pub fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    pub(super) fn frame_latents(&self, latent_indices: &[usize]) -> Result<Tensor<2>> {
        if latent_indices.is_empty() {
            return Err(Error::validation(
                "waveform_auto_decoder latent index batch must not be empty",
            ));
        }
        if let Some((position, &index)) = latent_indices
            .iter()
            .enumerate()
            .find(|&(_, &index)| index >= self.latent_count)
        {
            return Err(Error::validation(format!(
                "waveform_auto_decoder latent index {index} at position {position} \
                 exceeds latent_count {}",
                self.latent_count
            )));
        }
        let rows = latent_indices.len();
        let capacity = rows
            .checked_mul(self.latent_count)
            .filter(|&n| n <= MAX_LATENT_ASSIGNMENT_ELEMENTS)
            .ok_or_else(|| {
                Error::validation(format!(
                    "waveform_auto_decoder latent assignment ({rows} x {}) exceeds \
                     {MAX_LATENT_ASSIGNMENT_ELEMENTS} elements",
                    self.latent_count
                ))
            })?;
        let mut assignment = vec![0.0f32; capacity];
        for (row, &index) in latent_indices.iter().enumerate() {
            assignment[row * self.latent_count + index] = 1.0;
        }
        let one_hot = Tensor::<2>::from_data(
            TensorData::new(assignment, [rows, self.latent_count]),
            &self.latents.val().device(),
        );
        Ok(one_hot.matmul(self.latents.val()))
    }
}

/// A shared coordinate decoder plus trainable per-window latent table.
#[derive(Module, Debug)]
pub struct WaveformAutoDecoder {
    decoder: WaveformMlp,
    latents: WaveformLatentTable,
}

impl WaveformAutoDecoder {
    pub(super) fn new(decoder: WaveformMlp, latents: WaveformLatentTable) -> Self {
        Self { decoder, latents }
    }

    /// Shared coordinate+latent decoder.
    pub fn decoder(&self) -> &WaveformMlp {
        &self.decoder
    }

    /// Learned latent table.
    pub fn latents(&self) -> &WaveformLatentTable {
        &self.latents
    }

    pub(crate) fn forward_context(
        &self,
        coordinates: &[WaveformFrameCoordinate],
        latent_indices: &[usize],
    ) -> Result<Tensor<2>> {
        let latents = self.latents.frame_latents(latent_indices)?;
        self.decoder
            .forward_coordinate_latents(coordinates, latents)
    }
}
