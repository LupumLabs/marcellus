use super::VaeRunConfig;
use crate::reports::{
    FineDetailLossReport, FrameEnergyVariationLossReport, FreeBitsReport, LatentSpreadReport,
    PhaseLossReport, SmoothnessReport, StftResolutionReport, TimeDomainLossReport,
    VaeArchitectureReport,
};

impl VaeRunConfig {
    pub(in crate::commands::train_vae) fn resolution_reports(&self) -> Vec<StftResolutionReport> {
        self.reconstruction_resolutions
            .iter()
            .map(|r| StftResolutionReport {
                window: r.window(),
                hop: r.hop(),
            })
            .collect()
    }

    pub(in crate::commands::train_vae) fn smoothness_report(&self) -> Option<SmoothnessReport> {
        self.smoothness.map(|s| SmoothnessReport {
            weight: s.weight(),
            perturbation: s.perturbation(),
        })
    }

    pub(in crate::commands::train_vae) fn time_domain_loss_report(
        &self,
    ) -> Option<TimeDomainLossReport> {
        let loss = self.time_domain_loss;
        loss.is_enabled().then_some(TimeDomainLossReport {
            waveform_l1_weight: loss.waveform_l1_weight(),
        })
    }

    pub(in crate::commands::train_vae) fn phase_loss_report(&self) -> Option<PhaseLossReport> {
        let loss = self.phase_loss;
        loss.is_enabled().then_some(PhaseLossReport {
            complex_stft_weight: loss.complex_stft_weight(),
        })
    }

    pub(in crate::commands::train_vae) fn fine_detail_loss_report(
        &self,
    ) -> Option<FineDetailLossReport> {
        let loss = self.fine_detail_loss;
        loss.is_enabled().then_some(FineDetailLossReport {
            waveform_l1_weight: loss.waveform_l1_weight(),
            latent_skip_correction_l1_weight: loss.latent_skip_correction_l1_weight(),
            latent_skip_frame_centered_correction_l1_weight: loss
                .latent_skip_frame_centered_correction_l1_weight(),
        })
    }

    pub(in crate::commands::train_vae) fn frame_energy_variation_loss_report(
        &self,
    ) -> Option<FrameEnergyVariationLossReport> {
        let loss = self.frame_energy_variation_loss;
        loss.is_enabled().then_some(FrameEnergyVariationLossReport {
            weight: loss.weight(),
            rms_floor: loss.rms_floor(),
        })
    }

    pub(in crate::commands::train_vae) fn latent_spread_report(
        &self,
    ) -> Option<LatentSpreadReport> {
        self.latent_spread.map(|policy| LatentSpreadReport {
            min_std: policy.min_std(),
            weight: policy.weight(),
            covariance_weight: policy.covariance_weight(),
        })
    }

    pub(in crate::commands::train_vae) fn free_bits_report(&self) -> Option<FreeBitsReport> {
        self.free_bits.map(|policy| FreeBitsReport {
            nats_per_dim: policy.nats_per_dim(),
        })
    }

    pub(in crate::commands::train_vae) fn architecture_report(&self) -> VaeArchitectureReport {
        VaeArchitectureReport {
            latent_dim: self.vae.encoder.latent_dim,
            latent_layout: self.vae.encoder.latent_layout,
            encoder_stride: self.vae.encoder.total_stride(),
            encoder_downsample_kernels: self
                .vae
                .encoder
                .stages
                .iter()
                .map(|stage| stage.downsample_kernel_size)
                .collect(),
            decoder_upsample: self.vae.decoder.total_upsample(),
            decoder_bands: self.vae.decoder.bands,
            decoder_amplitude_activation: self.vae.decoder.amplitude_activation,
            decoder_carrier: self.vae.decoder.carrier,
            decoder_fine_detail: self.vae.decoder.fine_detail,
            decoder_fine_detail_head: self.vae.decoder.fine_detail_head.clone(),
            decoder_energy_envelope: self.vae.decoder.energy_envelope,
            decoder_noise_band_gain: self.vae.decoder.noise_band_gain,
            conditioning: self.vae.conditioning,
            causal_weight_normalization: self.vae.encoder.weight_normalization,
            synth_bands: self.vae.synth.bands,
            synth_hop: self.vae.synth.hop,
            synth_filter_taps: self.vae.synth.filter_taps,
            synth_noise_len: self.vae.synth.noise_len,
            synth_low_hz: self.vae.synth.low_hz,
            synth_seed: self.vae.synth.seed,
            synth_excitation: self.vae.synth.excitation,
        }
    }
}
