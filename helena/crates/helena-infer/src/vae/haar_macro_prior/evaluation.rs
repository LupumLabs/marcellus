use helena::{Error, Pcm, Result};
use helena_model::HaarMacroPriorTokenDiagnostics;

const MAX_ROLLOUT_TOKENS: usize = 32;

/// Bounded autoregressive horizon supported by the non-incremental evaluator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HaarMacroPriorRolloutTokens(usize);

impl HaarMacroPriorRolloutTokens {
    /// Validate a positive rollout no longer than the accepted experiment suffix.
    pub fn new(tokens: usize) -> Result<Self> {
        if !(1..=MAX_ROLLOUT_TOKENS).contains(&tokens) {
            return Err(Error::validation(format!(
                "macro prior rollout tokens must be in 1..={MAX_ROLLOUT_TOKENS}, got {tokens}"
            )));
        }
        Ok(Self(tokens))
    }

    /// Validated rollout length.
    pub const fn get(self) -> usize {
        self.0
    }
}

/// One explicit-seed stochastic continuation.
pub struct HaarMacroPriorSample {
    pub(super) seed: u64,
    pub(super) residual: Pcm,
    pub(super) token_diagnostics: Vec<HaarMacroPriorTokenDiagnostics>,
}

impl HaarMacroPriorSample {
    /// Seed that deterministically generated this continuation.
    pub const fn seed(&self) -> u64 {
        self.seed
    }

    /// Context-corrected decoded residual.
    pub const fn residual(&self) -> &Pcm {
        &self.residual
    }

    /// Code-space calibration and prediction error at each generated position.
    pub fn token_diagnostics(&self) -> &[HaarMacroPriorTokenDiagnostics] {
        &self.token_diagnostics
    }
}

/// Matched true-code controls and prior continuations for one excerpt.
pub struct HaarMacroPriorEvaluation {
    pub(super) teacher_identity: Pcm,
    pub(super) macro_context: Pcm,
    pub(super) teacher_forced_mean: Pcm,
    pub(super) deterministic_mean: Pcm,
    pub(super) teacher_forced_token_diagnostics: Vec<HaarMacroPriorTokenDiagnostics>,
    pub(super) deterministic_mean_token_diagnostics: Vec<HaarMacroPriorTokenDiagnostics>,
    pub(super) samples: Vec<HaarMacroPriorSample>,
}

impl HaarMacroPriorEvaluation {
    /// Frozen four-channel teacher output over the true codes.
    pub const fn teacher_identity(&self) -> &Pcm {
        &self.teacher_identity
    }

    /// Frozen macro-attention output over the true codes.
    pub const fn macro_context(&self) -> &Pcm {
        &self.macro_context
    }

    /// One-step prior means synthesized by the topology-selected path from true prefixes.
    pub const fn teacher_forced_mean(&self) -> &Pcm {
        &self.teacher_forced_mean
    }

    /// Autoregressive continuation using the distribution mean at every step.
    pub const fn deterministic_mean(&self) -> &Pcm {
        &self.deterministic_mean
    }

    /// One-step diagnostics under the true prefix at every held-out position.
    pub fn teacher_forced_token_diagnostics(&self) -> &[HaarMacroPriorTokenDiagnostics] {
        &self.teacher_forced_token_diagnostics
    }

    /// Diagnostics under the prior's own deterministic prefixes.
    pub fn deterministic_mean_token_diagnostics(&self) -> &[HaarMacroPriorTokenDiagnostics] {
        &self.deterministic_mean_token_diagnostics
    }

    /// Explicit-seed stochastic autoregressive continuations.
    pub fn samples(&self) -> &[HaarMacroPriorSample] {
        &self.samples
    }
}

/// Unbiased ensemble energy-score components for one generated token.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HaarMacroPriorPhysicalEnergyToken {
    pub(super) target_distance: f32,
    pub(super) repulsive_distance: f32,
    pub(super) score: f32,
    pub(super) direct_baseline_distance: f32,
}

impl HaarMacroPriorPhysicalEnergyToken {
    /// Mean sample-to-target distance.
    pub const fn target_distance(self) -> f32 {
        self.target_distance
    }

    /// Half the unbiased distinct-sample pairwise distance.
    pub const fn repulsive_distance(self) -> f32 {
        self.repulsive_distance
    }

    /// Target distance minus repulsive distance.
    pub const fn score(self) -> f32 {
        self.score
    }

    /// Degenerate-ensemble score of the frozen direct-physical baseline.
    pub const fn direct_baseline_distance(self) -> f32 {
        self.direct_baseline_distance
    }
}

/// Paired true-prefix and autoregressive outputs from one innovation seed.
pub struct HaarMacroPriorPhysicalSample {
    pub(super) seed: u64,
    pub(super) teacher_forced: Pcm,
    pub(super) autoregressive: Pcm,
    pub(super) teacher_forced_token_diagnostics: Vec<HaarMacroPriorTokenDiagnostics>,
    pub(super) autoregressive_token_diagnostics: Vec<HaarMacroPriorTokenDiagnostics>,
}

impl HaarMacroPriorPhysicalSample {
    /// Seed expanded by the versioned innovation policy.
    pub const fn seed(&self) -> u64 {
        self.seed
    }

    /// One physical sample per target under every true raw-code prefix.
    pub const fn teacher_forced(&self) -> &Pcm {
        &self.teacher_forced
    }

    /// Physical autoregression using this seed's generated feedback.
    pub const fn autoregressive(&self) -> &Pcm {
        &self.autoregressive
    }

    /// True-prefix normalized physical error by target position.
    pub fn teacher_forced_token_diagnostics(&self) -> &[HaarMacroPriorTokenDiagnostics] {
        &self.teacher_forced_token_diagnostics
    }

    /// Autoregressive normalized physical error by target position.
    pub fn autoregressive_token_diagnostics(&self) -> &[HaarMacroPriorTokenDiagnostics] {
        &self.autoregressive_token_diagnostics
    }
}

/// Sample-only evaluation for a stochastic physical checkpoint and direct baseline.
pub struct HaarMacroPriorPhysicalEvaluation {
    pub(super) teacher_identity: Pcm,
    pub(super) macro_context: Pcm,
    pub(super) direct_baseline_teacher_forced: Pcm,
    pub(super) direct_baseline_autoregressive: Pcm,
    pub(super) samples: Vec<HaarMacroPriorPhysicalSample>,
    pub(super) teacher_forced_energy: Vec<HaarMacroPriorPhysicalEnergyToken>,
    pub(super) autoregressive_energy: Vec<HaarMacroPriorPhysicalEnergyToken>,
}

impl HaarMacroPriorPhysicalEvaluation {
    /// Frozen four-channel teacher output over the true codes.
    pub const fn teacher_identity(&self) -> &Pcm {
        &self.teacher_identity
    }

    /// Frozen macro-attention output over the true codes.
    pub const fn macro_context(&self) -> &Pcm {
        &self.macro_context
    }

    /// Frozen direct-physical one-step baseline under true prefixes.
    pub const fn direct_baseline_teacher_forced(&self) -> &Pcm {
        &self.direct_baseline_teacher_forced
    }

    /// Frozen direct-physical autoregressive baseline.
    pub const fn direct_baseline_autoregressive(&self) -> &Pcm {
        &self.direct_baseline_autoregressive
    }

    /// Paired seeded true-prefix and autoregressive physical samples.
    pub fn samples(&self) -> &[HaarMacroPriorPhysicalSample] {
        &self.samples
    }

    /// Unbiased true-prefix ensemble score at each target position.
    pub fn teacher_forced_energy(&self) -> &[HaarMacroPriorPhysicalEnergyToken] {
        &self.teacher_forced_energy
    }

    /// Unbiased autoregressive ensemble score at each target position.
    pub fn autoregressive_energy(&self) -> &[HaarMacroPriorPhysicalEnergyToken] {
        &self.autoregressive_energy
    }
}
