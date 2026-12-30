use burn::prelude::*;
use helena::{Error, Result};

use super::super::{FineDetailReconstruction, VaeReconstructionLoss, VaeReconstructionObjective};

/// Reconstruction loss for a frozen-carrier residual probe.
pub struct ResidualProbeObjective {
    reconstruction: VaeReconstructionObjective,
}

/// Decomposed residual-probe loss.
pub struct ResidualProbeLoss {
    /// Weighted sum optimized by the probe.
    pub total: Tensor<1>,
    /// Existing reconstruction vocabulary over carrier plus residual and the
    /// carrier-detached residual target.
    pub reconstruction: VaeReconstructionLoss,
}

impl ResidualProbeObjective {
    /// Use the same reconstruction vocabulary as VAE training, without KL terms.
    pub fn new(reconstruction: VaeReconstructionObjective) -> Result<Self> {
        let fine_detail = reconstruction.fine_detail_waveform_l1();
        if fine_detail.latent_skip_correction_l1().is_enabled()
            || fine_detail
                .frame_centered_latent_skip_correction_l1()
                .is_enabled()
        {
            return Err(Error::validation(
                "a residual probe objective cannot use latent-skip correction policies",
            ));
        }
        Ok(Self { reconstruction })
    }

    pub(super) fn validate_training_device(&self, device: &Device) -> Result<()> {
        self.reconstruction.validate_training_device(device)
    }

    /// Minimum waveform length accepted by every active spectral term.
    pub fn min_signal_len(&self) -> usize {
        self.reconstruction.min_signal_len()
    }

    /// Score the additive reconstruction and, when enabled, the residual itself.
    pub fn forward(
        &self,
        residual: Tensor<3>,
        carrier: Tensor<3>,
        target: Tensor<3>,
    ) -> Result<ResidualProbeLoss> {
        let target_dims = target.dims();
        let carrier_dims = carrier.dims();
        if carrier_dims != target_dims {
            return Err(Error::shape(target_dims.to_vec(), carrier_dims.to_vec()));
        }
        let residual_dims = residual.dims();
        if residual_dims != target_dims {
            return Err(Error::shape(target_dims.to_vec(), residual_dims.to_vec()));
        }
        let device = target.device();
        for (tensor, name) in [(&residual, "probe residual"), (&carrier, "probe carrier")] {
            helena_model::validate_tensor_placement(tensor, &device, target.dtype(), name)?;
        }
        self.reconstruction.validate_signal(&target)?;
        let fine_detail = self
            .reconstruction
            .fine_detail_waveform_l1()
            .is_enabled()
            .then(|| {
                FineDetailReconstruction::new(residual.clone(), target.clone() - carrier.clone())
            })
            .transpose()?;
        let reconstruction =
            self.reconstruction
                .forward_channels(carrier + residual, fine_detail, target)?;
        Ok(ResidualProbeLoss {
            total: reconstruction.total.clone(),
            reconstruction,
        })
    }
}
