use helena::{Error, Result};

use super::validation::{finite_metric, mean, validate_nonnegative};

/// KL shift between an in-domain reference set and a probe set.
///
/// The VAE encoder owns KL computation. This report only checks the resulting
/// non-negative samples and summarizes how far the probe set moved from the
/// reference geometry.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct OodKlProbe {
    in_domain_count: usize,
    probe_count: usize,
    in_domain_mean_kl: f64,
    probe_mean_kl: f64,
    mean_delta_kl: f64,
    mean_ratio_to_in_domain: Option<f64>,
}

impl OodKlProbe {
    /// Compare per-clip, per-window, or per-frame KL samples.
    pub fn compare(in_domain_kl: &[f64], probe_kl: &[f64]) -> Result<Self> {
        if in_domain_kl.is_empty() {
            return Err(Error::validation(
                "OOD-KL probe needs at least one in-domain KL sample",
            ));
        }
        if probe_kl.is_empty() {
            return Err(Error::validation(
                "OOD-KL probe needs at least one probe KL sample",
            ));
        }
        validate_nonnegative(in_domain_kl, "OOD-KL in-domain")?;
        validate_nonnegative(probe_kl, "OOD-KL probe")?;

        let in_domain_mean_kl = finite_metric(mean(in_domain_kl), "OOD-KL in-domain mean")?;
        let probe_mean_kl = finite_metric(mean(probe_kl), "OOD-KL probe mean")?;
        let mean_ratio_to_in_domain = if in_domain_mean_kl > 0.0 {
            Some(finite_metric(
                probe_mean_kl / in_domain_mean_kl,
                "OOD-KL mean ratio",
            )?)
        } else {
            None
        };
        let mean_delta_kl = finite_metric(probe_mean_kl - in_domain_mean_kl, "OOD-KL mean delta")?;
        Ok(Self {
            in_domain_count: in_domain_kl.len(),
            probe_count: probe_kl.len(),
            in_domain_mean_kl,
            probe_mean_kl,
            mean_delta_kl,
            mean_ratio_to_in_domain,
        })
    }

    /// Reference sample count.
    pub fn in_domain_count(&self) -> usize {
        self.in_domain_count
    }

    /// Probe sample count.
    pub fn probe_count(&self) -> usize {
        self.probe_count
    }

    /// Mean in-domain KL.
    pub fn in_domain_mean_kl(&self) -> f64 {
        self.in_domain_mean_kl
    }

    /// Mean probe KL.
    pub fn probe_mean_kl(&self) -> f64 {
        self.probe_mean_kl
    }

    /// `probe_mean_kl - in_domain_mean_kl`.
    pub fn mean_delta_kl(&self) -> f64 {
        self.mean_delta_kl
    }

    /// `probe_mean_kl / in_domain_mean_kl`, or `None` for a zero reference mean.
    pub fn mean_ratio_to_in_domain(&self) -> Option<f64> {
        self.mean_ratio_to_in_domain
    }
}
