//! Verifiable reward schemes, anti-reward-hacking invariants, and GRPO/RLOO group scoring.
//!
//! Translates [`EpisodeVerdict`] and [`StepOutcome`] records into bounded scalar rewards
//! and zero-`NaN` group-relative advantages while preserving a strict separation between
//! verified episodes (`reward >= 1.0`) and unverified episodes (`reward <= 0.5`).

use std::cmp::Ordering;

use super::{EpisodeVerdict, RlvrError, StepOutcome, VerdictKind, json::JsonWriter};

/// Maximum number of episodes admitted in a single group-scoring batch.
pub const MAX_REWARD_GROUP_SIZE: usize = 1024;

/// Maximum unverified shaping reward permitted by [`RewardScheme::ShapedWithStrictGap`].
pub const MAX_UNVERIFIED_SHAPING_REWARD: f64 = 0.5;

/// Verifiable scalar reward mapping preserving strict dominance of verified episodes.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum RewardScheme {
    /// Strict binary RLVR reward: `1.0` iff verified, `0.0` otherwise.
    BinaryVerified,
    /// Zero for unverified episodes; `1.0 + efficiency_bonus + margin_bonus` in `[1.0, 2.0]`
    /// for verified episodes, rewarding lower work-credit usage and wider certificate margin.
    GatedEfficiency {
        /// Weight in `[0.0, 1.0]` applied to credit-budget savings `1 - credits / budget`.
        efficiency_weight: f64,
        /// Weight in `[0.0, 1.0]` applied to normalized certificate margin `m / (1 + m)`.
        margin_weight: f64,
    },
    /// Bounded partial credit in `[0.0, 0.5]` on unverified episodes with accepted certified
    /// steps, combined with `[1.0, 2.0]` verified rewards so every verified episode strictly
    /// dominates every unverified episode by at least `0.5`.
    ShapedWithStrictGap {
        /// Weight in `[0.0, 0.5]` applied to `progress * (steps_accepted / steps_attempted)`.
        progress_weight: f64,
        /// Weight in `[0.0, 1.0]` applied to verified credit-budget savings.
        efficiency_weight: f64,
        /// Weight in `[0.0, 1.0]` applied to verified normalized certificate margin.
        margin_weight: f64,
    },
}

impl RewardScheme {
    /// Construct a strict binary verified reward scheme.
    pub const fn binary() -> Self {
        Self::BinaryVerified
    }

    /// Construct a validated [`Self::GatedEfficiency`] reward scheme.
    pub fn gated_efficiency(efficiency_weight: f64, margin_weight: f64) -> Result<Self, RlvrError> {
        let scheme = Self::GatedEfficiency {
            efficiency_weight,
            margin_weight,
        };
        scheme.validate()?;
        Ok(scheme)
    }

    /// Construct a validated [`Self::ShapedWithStrictGap`] reward scheme.
    pub fn shaped_with_strict_gap(
        progress_weight: f64,
        efficiency_weight: f64,
        margin_weight: f64,
    ) -> Result<Self, RlvrError> {
        let scheme = Self::ShapedWithStrictGap {
            progress_weight,
            efficiency_weight,
            margin_weight,
        };
        scheme.validate()?;
        Ok(scheme)
    }

    /// Validate all weights for finiteness, non-negativity, and anti-reward-hacking bounds.
    pub fn validate(self) -> Result<(), RlvrError> {
        match self {
            Self::BinaryVerified => Ok(()),
            Self::GatedEfficiency {
                efficiency_weight,
                margin_weight,
            } => validate_bonus_weights(efficiency_weight, margin_weight),
            Self::ShapedWithStrictGap {
                progress_weight,
                efficiency_weight,
                margin_weight,
            } => {
                if !progress_weight.is_finite()
                    || !(0.0..=MAX_UNVERIFIED_SHAPING_REWARD).contains(&progress_weight)
                {
                    return Err(RlvrError::InvalidTask);
                }
                validate_bonus_weights(efficiency_weight, margin_weight)
            }
        }
    }

    pub(crate) const fn kind_str(self) -> &'static str {
        match self {
            Self::BinaryVerified => "binary_verified",
            Self::GatedEfficiency { .. } => "gated_efficiency",
            Self::ShapedWithStrictGap { .. } => "shaped_with_strict_gap",
        }
    }
}

/// Group-relative advantage estimator over a sibling rollout batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdvantageMode {
    /// Group Relative Policy Optimization standardized advantage: `(r_i - mean) / std`.
    Grpo,
    /// REINFORCE Leave-One-Out centered advantage: `r_i - mean(r_{j != i})`.
    Rloo,
}

impl AdvantageMode {
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Grpo => "grpo",
            Self::Rloo => "rloo",
        }
    }
}

/// Deterministic reward, advantage, and pass-rate summary for a rollout group.
#[derive(Clone, Debug, PartialEq)]
pub struct GroupScoreSummary {
    /// Reward scheme used to map each verdict to a scalar reward.
    pub scheme: RewardScheme,
    /// Group-relative advantage estimator applied to the reward vector.
    pub advantage_mode: AdvantageMode,
    /// Number of episodes in the group (`1..=MAX_REWARD_GROUP_SIZE`).
    pub group_size: usize,
    /// Number of verified episodes in the group.
    pub verified_count: usize,
    /// Fraction of episodes verified (`verified_count / group_size`).
    pub pass_at_1: f64,
    /// Arithmetic mean of `rewards`.
    pub mean_reward: f64,
    /// Population standard deviation of `rewards` (`0.0` when all rewards are equal).
    pub std_reward: f64,
    /// Deterministic index of the best verified episode, or `None` if zero verified.
    pub best_verified_index: Option<usize>,
    /// Per-episode bounded scalar rewards in input order.
    pub rewards: Vec<f64>,
    /// Per-episode group-relative advantages in input order (always finite, exact `0.0` on ties).
    pub advantages: Vec<f64>,
}

impl GroupScoreSummary {
    /// Compute the unbiased combinatorial `pass@k` estimator `1 - C(n - c, k) / C(n, k)`.
    ///
    /// Returns `None` if `k == 0` or `k > self.group_size`.
    pub fn pass_at_k(&self, k: usize) -> Option<f64> {
        pass_at_k(self.group_size, self.verified_count, k)
    }

    /// Serialize this group score summary into strict RFC 8259 JSON.
    pub fn to_json(&self) -> Result<String, RlvrError> {
        let cap = 256usize.saturating_add(self.group_size.saturating_mul(48));
        let mut w = JsonWriter::new(cap)?;
        write_group_score_summary(&mut w, self)?;
        Ok(w.finish())
    }
}

/// Compute the unbiased combinatorial `pass@k` estimator `1 - C(n - c, k) / C(n, k)`.
///
/// Enforces `1 <= n <= MAX_REWARD_GROUP_SIZE`, `c <= n`, and `1 <= k <= n` so work is
/// bounded and all integer counts remain exact in IEEE-754 `f64`. Returns `None` outside
/// those bounds. Guaranteed finite in `[0.0, 1.0]`.
pub fn pass_at_k(n: usize, c: usize, k: usize) -> Option<f64> {
    if n == 0 || n > MAX_REWARD_GROUP_SIZE || k == 0 || k > n || c > n {
        return None;
    }
    if c == 0 {
        return Some(0.0);
    }
    if c == 1 {
        return Some(((k as f64) / (n as f64)).clamp(0.0, 1.0));
    }
    let failures = n - c;
    if failures < k {
        return Some(1.0);
    }
    let mut fail_prob = 1.0_f64;
    for i in 0..k {
        fail_prob *= ((failures - i) as f64) / ((n - i) as f64);
    }
    Some((1.0 - fail_prob).clamp(0.0, 1.0))
}

/// Map a single episode verdict and its task `budget_credits` into a bounded scalar reward.
///
/// Rejects cancelled episodes with [`RlvrError::CancelledTranscript`], and rejects zero
/// budgets, invalid scheme weights, or inconsistent/nonfinite verdicts with
/// [`RlvrError::InvalidTask`].
pub fn score_episode(
    verdict: &EpisodeVerdict,
    budget_credits: u64,
    scheme: RewardScheme,
) -> Result<f64, RlvrError> {
    scheme.validate()?;
    validate_verdict(verdict, budget_credits)?;
    Ok(compute_verified_or_unverified_reward(
        verdict,
        budget_credits,
        scheme,
    ))
}

/// Compute a certified-only step shaping reward from one [`StepOutcome`].
///
/// Returns positive progress gain `(progress - prev_progress).max(0.0)` only when the step
/// is [`VerdictKind::Certified`] and every hard gate in `outcome.gates` passed; returns
/// `-refusal_penalty` on any non-cancelled refusal. Rejects cancelled outcomes with
/// [`RlvrError::CancelledTranscript`].
pub fn score_step(
    outcome: &StepOutcome,
    prev_progress: f64,
    refusal_penalty: f64,
) -> Result<f64, RlvrError> {
    if matches!(outcome.verdict, VerdictKind::Cancelled) {
        return Err(RlvrError::CancelledTranscript);
    }
    if !prev_progress.is_finite() || !(0.0..=1.0).contains(&prev_progress) {
        return Err(RlvrError::InvalidTask);
    }
    if !refusal_penalty.is_finite() || !(0.0..=1.0).contains(&refusal_penalty) {
        return Err(RlvrError::InvalidTask);
    }
    if !outcome.objective.progress.is_finite() {
        return Err(RlvrError::InvalidTask);
    }
    if matches!(outcome.verdict, VerdictKind::Certified) {
        if !outcome.gates.all_passed() {
            return Err(RlvrError::InvalidTask);
        }
        let cur = outcome.objective.progress.clamp(0.0, 1.0);
        Ok(canon_zero((cur - prev_progress).max(0.0)))
    } else {
        Ok(canon_zero(-refusal_penalty))
    }
}

/// Score a homogeneous-budget sibling rollout group and compute GRPO or RLOO advantages.
pub fn score_group(
    verdicts: &[EpisodeVerdict],
    budget_credits: u64,
    scheme: RewardScheme,
    mode: AdvantageMode,
) -> Result<GroupScoreSummary, RlvrError> {
    scheme.validate()?;
    if budget_credits == 0 {
        return Err(RlvrError::InvalidTask);
    }
    let n = verdicts.len();
    if n == 0 || n > MAX_REWARD_GROUP_SIZE {
        return Err(RlvrError::BatchSize {
            count: n,
            max: MAX_REWARD_GROUP_SIZE,
        });
    }
    let mut entries = Vec::new();
    entries
        .try_reserve_exact(n)
        .map_err(|_| RlvrError::Allocation)?;
    for &verdict in verdicts {
        entries.push((verdict, budget_credits));
    }
    score_group_with_budgets(&entries, scheme, mode)
}

/// Score a rollout group where each episode carries its own task `budget_credits`.
pub fn score_group_with_budgets(
    entries: &[(EpisodeVerdict, u64)],
    scheme: RewardScheme,
    mode: AdvantageMode,
) -> Result<GroupScoreSummary, RlvrError> {
    scheme.validate()?;
    let n = entries.len();
    if n == 0 || n > MAX_REWARD_GROUP_SIZE {
        return Err(RlvrError::BatchSize {
            count: n,
            max: MAX_REWARD_GROUP_SIZE,
        });
    }

    let mut rewards = Vec::new();
    rewards
        .try_reserve_exact(n)
        .map_err(|_| RlvrError::Allocation)?;
    let mut verified_count = 0usize;
    let mut best_verified: Option<(usize, f64, EpisodeVerdict)> = None;

    for (idx, &(verdict, budget_credits)) in entries.iter().enumerate() {
        validate_verdict(&verdict, budget_credits)?;
        let reward = compute_verified_or_unverified_reward(&verdict, budget_credits, scheme);
        rewards.push(reward);
        if verdict.verified {
            verified_count += 1;
            let is_better = match best_verified {
                None => true,
                Some((b_idx, b_rew, b_verdict)) => {
                    compare_verified_candidates(idx, reward, &verdict, b_idx, b_rew, &b_verdict)
                        == Ordering::Less
                }
            };
            if is_better {
                best_verified = Some((idx, reward, verdict));
            }
        }
    }

    let (mean_reward, std_reward, advantages) = compute_group_advantages(&rewards, mode)?;
    Ok(GroupScoreSummary {
        scheme,
        advantage_mode: mode,
        group_size: n,
        verified_count,
        pass_at_1: (verified_count as f64) / (n as f64),
        mean_reward,
        std_reward,
        best_verified_index: best_verified.map(|(i, _, _)| i),
        rewards,
        advantages,
    })
}

/// Return indices of verified episodes sorted deterministically from best to worst.
///
/// An empty `verdicts` slice returns an empty `Vec` after validating `scheme` and
/// `budget_credits > 0`. Ties break by higher scalar reward, lower `total_work_credits`,
/// lower `worst_certified_error`, lexicographically smaller `transcript_digest`, and finally
/// smaller input index.
pub fn rank_verified_indices(
    verdicts: &[EpisodeVerdict],
    budget_credits: u64,
    scheme: RewardScheme,
) -> Result<Vec<usize>, RlvrError> {
    scheme.validate()?;
    if budget_credits == 0 {
        return Err(RlvrError::InvalidTask);
    }
    let n = verdicts.len();
    if n > MAX_REWARD_GROUP_SIZE {
        return Err(RlvrError::BatchSize {
            count: n,
            max: MAX_REWARD_GROUP_SIZE,
        });
    }
    let mut scored: Vec<(usize, f64, EpisodeVerdict)> = Vec::new();
    scored
        .try_reserve_exact(n)
        .map_err(|_| RlvrError::Allocation)?;
    for (idx, &verdict) in verdicts.iter().enumerate() {
        validate_verdict(&verdict, budget_credits)?;
        if verdict.verified {
            let reward = compute_verified_or_unverified_reward(&verdict, budget_credits, scheme);
            scored.push((idx, reward, verdict));
        }
    }
    scored.sort_by(|&(ia, ra, ref va), &(ib, rb, ref vb)| {
        compare_verified_candidates(ia, ra, va, ib, rb, vb)
    });
    let mut out = Vec::new();
    out.try_reserve_exact(scored.len())
        .map_err(|_| RlvrError::Allocation)?;
    for (idx, _, _) in scored {
        out.push(idx);
    }
    Ok(out)
}

pub(super) fn write_group_score_summary(
    w: &mut JsonWriter,
    summary: &GroupScoreSummary,
) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "scheme")?;
    w.write_str(summary.scheme.kind_str())?;
    w.write_key(&mut first, "scheme_params")?;
    w.push_char('{')?;
    let mut pf = true;
    match summary.scheme {
        RewardScheme::BinaryVerified => {}
        RewardScheme::GatedEfficiency {
            efficiency_weight,
            margin_weight,
        } => {
            w.write_key(&mut pf, "efficiency_weight")?;
            w.write_f64(efficiency_weight)?;
            w.write_key(&mut pf, "margin_weight")?;
            w.write_f64(margin_weight)?;
        }
        RewardScheme::ShapedWithStrictGap {
            progress_weight,
            efficiency_weight,
            margin_weight,
        } => {
            w.write_key(&mut pf, "progress_weight")?;
            w.write_f64(progress_weight)?;
            w.write_key(&mut pf, "efficiency_weight")?;
            w.write_f64(efficiency_weight)?;
            w.write_key(&mut pf, "margin_weight")?;
            w.write_f64(margin_weight)?;
        }
    }
    w.push_char('}')?;
    w.write_key(&mut first, "advantage_mode")?;
    w.write_str(summary.advantage_mode.as_str())?;
    w.write_key(&mut first, "group_size")?;
    w.write_u64(summary.group_size as u64)?;
    w.write_key(&mut first, "verified_count")?;
    w.write_u64(summary.verified_count as u64)?;
    w.write_key(&mut first, "pass_at_1")?;
    w.write_f64(summary.pass_at_1)?;
    w.write_key(&mut first, "mean_reward")?;
    w.write_f64(summary.mean_reward)?;
    w.write_key(&mut first, "std_reward")?;
    w.write_f64(summary.std_reward)?;
    w.write_key(&mut first, "best_verified_index")?;
    match summary.best_verified_index {
        Some(idx) => w.write_u64(idx as u64)?,
        None => w.write_null()?,
    }
    w.write_key(&mut first, "rewards")?;
    w.write_f64_slice(&summary.rewards)?;
    w.write_key(&mut first, "advantages")?;
    w.write_f64_slice(&summary.advantages)?;
    w.push_char('}')
}

fn validate_bonus_weights(efficiency_weight: f64, margin_weight: f64) -> Result<(), RlvrError> {
    if !efficiency_weight.is_finite()
        || !margin_weight.is_finite()
        || efficiency_weight < 0.0
        || margin_weight < 0.0
        || efficiency_weight + margin_weight > 1.0
    {
        return Err(RlvrError::InvalidTask);
    }
    Ok(())
}

fn validate_verdict(verdict: &EpisodeVerdict, budget_credits: u64) -> Result<(), RlvrError> {
    if matches!(verdict.verdict, VerdictKind::Cancelled) {
        return Err(RlvrError::CancelledTranscript);
    }
    if budget_credits == 0 {
        return Err(RlvrError::InvalidTask);
    }
    if verdict.verified
        && (!matches!(verdict.verdict, VerdictKind::Certified) || verdict.steps_accepted == 0)
    {
        return Err(RlvrError::InvalidTask);
    }
    if verdict.steps_accepted.checked_add(verdict.steps_refused) != Some(verdict.steps_attempted) {
        return Err(RlvrError::InvalidTask);
    }
    if !verdict.terminal_objective.progress.is_finite()
        || !verdict.terminal_objective.target_error.is_finite()
        || !verdict.terminal_objective.certificate_margin.is_finite()
        || !verdict.worst_certified_error.is_finite()
        || verdict.worst_certified_error < 0.0
    {
        return Err(RlvrError::InvalidTask);
    }
    Ok(())
}

fn compute_verified_or_unverified_reward(
    verdict: &EpisodeVerdict,
    budget_credits: u64,
    scheme: RewardScheme,
) -> f64 {
    if verdict.verified {
        match scheme {
            RewardScheme::BinaryVerified => 1.0,
            RewardScheme::GatedEfficiency {
                efficiency_weight,
                margin_weight,
            }
            | RewardScheme::ShapedWithStrictGap {
                efficiency_weight,
                margin_weight,
                ..
            } => {
                let eff = efficiency_score(verdict.total_work_credits, budget_credits);
                let margin = margin_score(verdict.terminal_objective.certificate_margin);
                (1.0 + efficiency_weight * eff + margin_weight * margin).clamp(1.0, 2.0)
            }
        }
    } else {
        match scheme {
            RewardScheme::BinaryVerified | RewardScheme::GatedEfficiency { .. } => 0.0,
            RewardScheme::ShapedWithStrictGap {
                progress_weight, ..
            } => {
                if verdict.steps_accepted == 0 || verdict.steps_attempted == 0 {
                    return 0.0;
                }
                let progress = verdict.terminal_objective.progress.clamp(0.0, 1.0);
                let accept_ratio =
                    (verdict.steps_accepted as f64) / (verdict.steps_attempted as f64);
                (progress_weight * progress * accept_ratio)
                    .clamp(0.0, MAX_UNVERIFIED_SHAPING_REWARD)
            }
        }
    }
}

fn efficiency_score(total_work_credits: u64, budget_credits: u64) -> f64 {
    let used = total_work_credits.min(budget_credits) as f64;
    (1.0 - used / (budget_credits as f64)).clamp(0.0, 1.0)
}

fn margin_score(certificate_margin: f64) -> f64 {
    if certificate_margin <= 0.0 {
        return 0.0;
    }
    (certificate_margin / (1.0 + certificate_margin)).clamp(0.0, 1.0)
}

fn compute_group_advantages(
    rewards: &[f64],
    mode: AdvantageMode,
) -> Result<(f64, f64, Vec<f64>), RlvrError> {
    let n = rewards.len();
    let mut advantages = Vec::new();
    advantages
        .try_reserve_exact(n)
        .map_err(|_| RlvrError::Allocation)?;

    let first = rewards[0];
    let mut min_r = first;
    let mut max_r = first;
    for &r in rewards {
        min_r = min_r.min(r);
        max_r = max_r.max(r);
    }
    if n < 2 || min_r == max_r {
        advantages.resize(n, 0.0);
        return Ok((canon_zero(first), 0.0, advantages));
    }

    // Shift by `min_r` and normalize by `range = max_r - min_r` into `[0.0, 1.0]` before
    // averaging so both adjacent floats (`[1.0, 1.0 + f64::EPSILON]`) and minimum-subnormal
    // spreads (`[0.0, f64::from_bits(1)]`) preserve exact zero-sum centering without underflow.
    let origin = min_r;
    let range = max_r - origin;
    if !range.is_finite() || range == 0.0 {
        advantages.resize(n, 0.0);
        return Ok((canon_zero(origin), 0.0, advantages));
    }

    let n_f = n as f64;
    let mut normalized = Vec::new();
    normalized
        .try_reserve_exact(n)
        .map_err(|_| RlvrError::Allocation)?;
    let mut sum_z = 0.0_f64;
    for &r in rewards {
        let z = ((r - origin) / range).clamp(0.0, 1.0);
        sum_z += z;
        normalized.push(z);
    }
    let mean_z = sum_z / n_f;
    let mean_reward = canon_zero(origin + mean_z * range);

    let mut centered_z = Vec::new();
    centered_z
        .try_reserve_exact(n)
        .map_err(|_| RlvrError::Allocation)?;
    let mut sq_sum_z = 0.0_f64;
    for &z in &normalized {
        let c = z - mean_z;
        sq_sum_z += c * c;
        centered_z.push(c);
    }
    let std_z = (sq_sum_z / n_f).sqrt();
    let std_raw = std_z * range;
    let canon_std = if std_raw.is_finite() {
        canon_zero(std_raw)
    } else {
        0.0
    };

    match mode {
        AdvantageMode::Grpo => {
            if !std_z.is_finite() || std_z == 0.0 {
                advantages.resize(n, 0.0);
            } else {
                for &c in &centered_z {
                    advantages.push(canon_zero(c / std_z));
                }
            }
        }
        AdvantageMode::Rloo => {
            let scale = n_f / ((n - 1) as f64);
            for &c in &centered_z {
                advantages.push(canon_zero((scale * c) * range));
            }
        }
    }
    Ok((mean_reward, canon_std, advantages))
}

pub(super) fn compare_verified_candidates(
    idx_a: usize,
    rew_a: f64,
    verdict_a: &EpisodeVerdict,
    idx_b: usize,
    rew_b: f64,
    verdict_b: &EpisodeVerdict,
) -> Ordering {
    rew_b
        .total_cmp(&rew_a)
        .then_with(|| {
            verdict_a
                .total_work_credits
                .cmp(&verdict_b.total_work_credits)
        })
        .then_with(|| {
            verdict_a
                .worst_certified_error
                .total_cmp(&verdict_b.worst_certified_error)
        })
        .then_with(|| {
            verdict_a
                .transcript_digest
                .as_bytes()
                .cmp(verdict_b.transcript_digest.as_bytes())
        })
        .then_with(|| idx_a.cmp(&idx_b))
}

fn canon_zero(v: f64) -> f64 {
    if v == 0.0 { 0.0 } else { v }
}
