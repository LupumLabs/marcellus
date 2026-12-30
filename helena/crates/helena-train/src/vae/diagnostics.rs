use std::num::NonZeroU64;

/// When an expensive VAE diagnostic should read scalar data back from the backend.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VaeDiagnosticProbe {
    every_steps: Option<NonZeroU64>,
    loss_spikes: bool,
}

impl VaeDiagnosticProbe {
    /// Never run this diagnostic.
    pub const fn disabled() -> Self {
        Self {
            every_steps: None,
            loss_spikes: false,
        }
    }

    /// Run this diagnostic every completed step.
    pub const fn every_step() -> Self {
        Self {
            every_steps: NonZeroU64::new(1),
            loss_spikes: false,
        }
    }

    /// Run this diagnostic every `steps` completed optimizer steps.
    pub const fn every(steps: NonZeroU64) -> Self {
        Self {
            every_steps: Some(steps),
            loss_spikes: false,
        }
    }

    /// Also run this diagnostic on loss spikes.
    pub const fn with_loss_spikes(mut self, enabled: bool) -> Self {
        self.loss_spikes = enabled;
        self
    }

    /// Whether this diagnostic can ever run.
    pub const fn is_enabled(self) -> bool {
        self.every_steps.is_some() || self.loss_spikes
    }

    pub(super) fn should_run(self, completed_steps: u64, loss_spike: bool) -> bool {
        self.every_steps
            .is_some_and(|steps| completed_steps.is_multiple_of(steps.get()))
            || (self.loss_spikes && loss_spike)
    }
}

impl Default for VaeDiagnosticProbe {
    fn default() -> Self {
        Self::disabled()
    }
}

/// Optional VAE step diagnostics whose tensor reductions can synchronize WGPU.
///
/// Diagnostic scalar extraction is fail-closed: a non-finite diagnostic aborts the
/// step before the optimizer update, matching the total-loss invariant.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct VaeStepDiagnostics {
    objective_components: VaeDiagnosticProbe,
    posterior_stats: VaeDiagnosticProbe,
    gradient_l2_norm: VaeDiagnosticProbe,
}

impl VaeStepDiagnostics {
    /// No extra tensor diagnostics beyond total loss and host-side input stats.
    pub const fn none() -> Self {
        Self {
            objective_components: VaeDiagnosticProbe::disabled(),
            posterior_stats: VaeDiagnosticProbe::disabled(),
            gradient_l2_norm: VaeDiagnosticProbe::disabled(),
        }
    }

    /// Include reconstruction/KL/regularizer scalar components.
    pub const fn with_objective_components(mut self, enabled: bool) -> Self {
        self.objective_components = if enabled {
            VaeDiagnosticProbe::every_step()
        } else {
            VaeDiagnosticProbe::disabled()
        };
        self
    }

    /// Configure reconstruction/KL/regularizer scalar extraction.
    pub const fn with_objective_component_probe(mut self, probe: VaeDiagnosticProbe) -> Self {
        self.objective_components = probe;
        self
    }

    /// Include posterior `mu` and `logvar` summaries.
    pub const fn with_posterior_stats(mut self, enabled: bool) -> Self {
        self.posterior_stats = if enabled {
            VaeDiagnosticProbe::every_step()
        } else {
            VaeDiagnosticProbe::disabled()
        };
        self
    }

    /// Configure posterior `mu` and `logvar` summary extraction.
    pub const fn with_posterior_stats_probe(mut self, probe: VaeDiagnosticProbe) -> Self {
        self.posterior_stats = probe;
        self
    }

    /// Include a full parameter-gradient L2 norm.
    pub const fn with_gradient_l2_norm(mut self, enabled: bool) -> Self {
        self.gradient_l2_norm = if enabled {
            VaeDiagnosticProbe::every_step()
        } else {
            VaeDiagnosticProbe::disabled()
        };
        self
    }

    /// Configure full parameter-gradient L2 norm extraction.
    pub const fn with_gradient_l2_norm_probe(mut self, probe: VaeDiagnosticProbe) -> Self {
        self.gradient_l2_norm = probe;
        self
    }

    pub fn objective_components(self) -> bool {
        self.objective_components.is_enabled()
    }

    pub fn objective_component_probe(self) -> VaeDiagnosticProbe {
        self.objective_components
    }

    pub fn posterior_stats(self) -> bool {
        self.posterior_stats.is_enabled()
    }

    pub fn posterior_stats_probe(self) -> VaeDiagnosticProbe {
        self.posterior_stats
    }

    pub fn gradient_l2_norm(self) -> bool {
        self.gradient_l2_norm.is_enabled()
    }

    pub fn gradient_l2_norm_probe(self) -> VaeDiagnosticProbe {
        self.gradient_l2_norm
    }

    pub(super) fn decide(self, completed_steps: u64, loss_spike: bool) -> VaeDiagnosticDecision {
        VaeDiagnosticDecision {
            objective_components: self
                .objective_components
                .should_run(completed_steps, loss_spike),
            posterior_stats: self.posterior_stats.should_run(completed_steps, loss_spike),
            gradient_l2_norm: self
                .gradient_l2_norm
                .should_run(completed_steps, loss_spike),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct VaeDiagnosticDecision {
    pub(super) objective_components: bool,
    pub(super) posterior_stats: bool,
    pub(super) gradient_l2_norm: bool,
}

impl VaeDiagnosticDecision {
    pub(super) fn any(self) -> bool {
        self.objective_components || self.posterior_stats || self.gradient_l2_norm
    }
}
