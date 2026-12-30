use std::collections::VecDeque;

use burn::prelude::*;
use helena::{Error, Result, TimeBase};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use rand_distr::{Distribution, StandardNormal};

use super::model::TemporalPrior;

/// Upper bound on scalars drawn in one [`PriorRngState::draw_standard_normal`] call.
pub const MAX_PRIOR_RNG_DRAW_ELEMENTS: usize = 64 << 20;

/// Owned deterministic RNG state for stochastic prior proposals.
///
/// Cloning is a small host-side state copy (no backend-global randomness), so a
/// staged proposal can draw noise without advancing committed session entropy
/// until [`PriorProposal::commit`] succeeds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PriorRngState {
    rng: ChaCha20Rng,
}

impl PriorRngState {
    /// Construct a deterministic ChaCha20 stream from a caller-owned seed.
    pub fn from_seed(seed: u64) -> Self {
        Self {
            rng: ChaCha20Rng::seed_from_u64(seed),
        }
    }

    /// Draw `len` independent standard-normal `f32` scalars from this owned stream.
    ///
    /// Fails closed without advancing RNG state if `len` exceeds
    /// [`MAX_PRIOR_RNG_DRAW_ELEMENTS`].
    pub fn draw_standard_normal(&mut self, len: usize) -> Result<Vec<f32>> {
        if len > MAX_PRIOR_RNG_DRAW_ELEMENTS {
            return Err(Error::validation(format!(
                "RNG draw length ({len}) exceeds ceiling {MAX_PRIOR_RNG_DRAW_ELEMENTS}"
            )));
        }
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            let sample: f32 = StandardNormal.sample(&mut self.rng);
            out.push(sample);
        }
        Ok(out)
    }
}

/// Unverified candidate block produced by a temporal prior step.
///
/// Distinct from [`AcceptedBlock`]: a `ProposedBlock` cannot enter committed
/// history except through [`PriorProposal::commit`] or
/// [`PriorProposal::commit_with_bound`], which enforce shape, clock, block
/// index, finiteness, and the originating prior's latent magnitude ceiling.
#[derive(Clone, Debug, PartialEq)]
pub struct ProposedBlock {
    time_base: TimeBase,
    block_index: u64,
    frames: usize,
    latent_dim: usize,
    values: Vec<f32>,
    origin_max_abs_latent: Option<f32>,
}

impl ProposedBlock {
    pub(super) fn new(
        time_base: TimeBase,
        block_index: u64,
        frames: usize,
        latent_dim: usize,
        values: Vec<f32>,
        origin_max_abs_latent: Option<f32>,
    ) -> Self {
        Self {
            time_base,
            block_index,
            frames,
            latent_dim,
            values,
            origin_max_abs_latent,
        }
    }

    pub const fn time_base(&self) -> TimeBase {
        self.time_base
    }

    pub const fn block_index(&self) -> u64 {
        self.block_index
    }

    pub const fn frames(&self) -> usize {
        self.frames
    }

    pub const fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    pub fn values(&self) -> &[f32] {
        &self.values
    }

    /// Validate this proposal into an [`AcceptedBlock`]. Module-private so
    /// external callers always commit through [`PriorProposal::commit`] or
    /// [`PriorProposal::commit_with_bound`] without bypassing the session's
    /// configured magnitude ceiling.
    pub(super) fn accept(
        self,
        expected_time_base: TimeBase,
        expected_block_index: u64,
        expected_frames: usize,
        expected_latent_dim: usize,
        max_abs_latent: Option<f32>,
    ) -> Result<AcceptedBlock> {
        helena::time::require_same_clock(expected_time_base, self.time_base)?;
        if self.block_index != expected_block_index {
            return Err(Error::validation(format!(
                "proposed block index {} does not match expected {}",
                self.block_index, expected_block_index
            )));
        }
        if self.frames != expected_frames || self.latent_dim != expected_latent_dim {
            return Err(Error::shape(
                vec![expected_frames, expected_latent_dim],
                vec![self.frames, self.latent_dim],
            ));
        }
        validate_bound(max_abs_latent)?;
        let effective_bound = match (self.origin_max_abs_latent, max_abs_latent) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        AcceptedBlock::from_parts(
            self.time_base,
            self.block_index,
            self.frames,
            self.latent_dim,
            self.values,
            effective_bound,
        )
    }
}

/// Validated continuous-latent block eligible to enter committed history.
///
/// Private fields prove positive `[frames, latent_dim]`, finiteness, and any
/// configured latent bound at construction.
#[derive(Clone, Debug, PartialEq)]
pub struct AcceptedBlock {
    time_base: TimeBase,
    block_index: u64,
    frames: usize,
    latent_dim: usize,
    values: Vec<f32>,
}

impl AcceptedBlock {
    /// Validate an externally supplied prefix block (e.g. encoded from live audio).
    pub fn from_parts(
        time_base: TimeBase,
        block_index: u64,
        frames: usize,
        latent_dim: usize,
        values: Vec<f32>,
        max_abs_latent: Option<f32>,
    ) -> Result<Self> {
        if frames == 0 || latent_dim == 0 {
            return Err(Error::validation(format!(
                "latent block requires positive frames and latent_dim, got [{frames}, {latent_dim}]"
            )));
        }
        let expected_len = frames
            .checked_mul(latent_dim)
            .ok_or_else(|| Error::validation("latent block element count overflow"))?;
        if values.len() != expected_len {
            return Err(Error::shape(vec![expected_len], vec![values.len()]));
        }
        validate_bound(max_abs_latent)?;
        for (idx, &v) in values.iter().enumerate() {
            if !v.is_finite() {
                return Err(Error::NonFinite {
                    context: "temporal prior latent block",
                });
            }
            if let Some(bound) = max_abs_latent
                && v.abs() > bound
            {
                return Err(Error::validation(format!(
                    "latent magnitude {} exceeds configured bound {bound} at block {} scalar {idx}",
                    v.abs(),
                    block_index
                )));
            }
        }
        Ok(Self {
            time_base,
            block_index,
            frames,
            latent_dim,
            values,
        })
    }

    pub const fn time_base(&self) -> TimeBase {
        self.time_base
    }

    pub const fn block_index(&self) -> u64 {
        self.block_index
    }

    pub const fn frames(&self) -> usize {
        self.frames
    }

    pub const fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    pub fn values(&self) -> &[f32] {
        &self.values
    }
}

fn validate_bound(max_abs_latent: Option<f32>) -> Result<()> {
    if let Some(bound) = max_abs_latent
        && (!bound.is_finite() || bound <= 0.0)
    {
        return Err(Error::validation(format!(
            "invalid max_abs_latent bound ({bound}): must be finite and positive"
        )));
    }
    Ok(())
}

#[derive(Clone, Debug)]
pub(super) struct KvRecord {
    pub(super) key: Tensor<4>,
    pub(super) value: Tensor<4>,
}

/// Bounded per-stream committed state bound to one immutable [`TemporalPrior`].
///
/// Borrowing `&'p TemporalPrior` makes weight replacement (via `load_weights`,
/// `load_record`, or optimizer steps) and cross-instance session misuse
/// unrepresentable at compile time:
///
/// ```compile_fail,E0505
/// use std::num::NonZeroU32;
/// use burn::tensor::Device;
/// use helena::{SampleRate, TimeBase};
/// use helena_model::{TemporalPrior, TemporalPriorConfig, TemporalPriorHead};
///
/// fn cannot_replace_weights_while_session_is_live() {
///     let dev = Device::default();
///     let cfg = TemporalPriorConfig::new(4, 2, 2, TemporalPriorHead::DeterministicHuber)
///         .with_local_channels(4)
///         .with_model_channels(8)
///         .with_heads(2)
///         .with_mlp_channels(8);
///     let prior = TemporalPrior::try_init(cfg, &dev).unwrap();
///     let clock = TimeBase::new(
///         SampleRate::try_from(48_000).unwrap(),
///         NonZeroU32::new(32).unwrap(),
///     );
///     let mut session = prior.open_session(clock, 1).unwrap();
///     let _moved = prior;
///     let _ = session.propose_next_block();
/// }
/// ```
///
/// Memory is strictly bounded by `history_blocks` after warmup via FIFO
/// eviction, all committed cache tensors are detached from autodiff graphs, and
/// state advances only on explicit commit or prefix ingestion.
#[derive(Clone, Debug)]
pub struct TemporalPriorSession<'p> {
    pub(super) prior: &'p TemporalPrior,
    pub(super) time_base: TimeBase,
    pub(super) committed_blocks: u64,
    pub(super) current_embed: Tensor<3>,
    pub(super) memory: VecDeque<KvRecord>,
    pub(super) rng: PriorRngState,
}

impl<'p> TemporalPriorSession<'p> {
    pub const fn time_base(&self) -> TimeBase {
        self.time_base
    }

    pub const fn committed_blocks(&self) -> u64 {
        self.committed_blocks
    }

    /// Number of KV entries currently resident in the bounded causal window.
    /// Always in `1..=history_capacity()`.
    pub fn resident_history_len(&self) -> usize {
        self.memory.len()
    }

    pub fn history_capacity(&self) -> usize {
        self.prior.config().history_blocks
    }

    /// Current committed RNG state (read-only snapshot for transactional tests).
    pub fn rng_state(&self) -> &PriorRngState {
        &self.rng
    }

    /// Ingest an externally validated prefix block into committed history.
    pub fn ingest_committed_block(&mut self, block: &AcceptedBlock) -> Result<()> {
        self.prior.ingest_committed_block_inner(self, block)
    }

    /// Transactionally propose the next block without mutating committed state or RNG.
    pub fn propose_next_block<'s>(&'s mut self) -> Result<PriorProposal<'s, 'p>> {
        self.prior.propose_next_block_inner(self)
    }

    pub(super) fn push_committed_embed(
        &mut self,
        embed: Tensor<3>,
        record: KvRecord,
    ) -> Result<()> {
        ensure_finite_cache_state(&embed, &record)?;
        let next_blocks = self
            .committed_blocks
            .checked_add(1)
            .ok_or_else(|| Error::validation("committed block counter overflow"))?;
        if self.memory.len() == self.history_capacity() {
            self.memory.pop_front();
        }
        self.memory.push_back(KvRecord {
            key: record.key.detach(),
            value: record.value.detach(),
        });
        self.current_embed = embed.detach();
        self.committed_blocks = next_blocks;
        Ok(())
    }
}

pub(super) fn ensure_finite_cache_state(embed: &Tensor<3>, record: &KvRecord) -> Result<()> {
    // Float counts avoid overflowing the device's narrow integer dtype in `bool_all`.
    let bad = embed.clone().detach().is_finite().bool_not().float().sum()
        + record
            .key
            .clone()
            .detach()
            .is_finite()
            .bool_not()
            .float()
            .sum()
        + record
            .value
            .clone()
            .detach()
            .is_finite()
            .bool_not()
            .float()
            .sum();
    let total = bad
        .try_into_scalar::<f64>()
        .map_err(|e| Error::validation(format!("prior cache finiteness check failed: {e}")))?;
    if total != 0.0 {
        return Err(Error::NonFinite {
            context: "temporal prior cache state",
        });
    }
    Ok(())
}

/// Staged, uncommitted transition produced by [`TemporalPriorSession::propose_next_block`].
///
/// Dropping without calling [`commit`](Self::commit) discards the proposed
/// block, staged model embedding/KV record, and staged RNG state, leaving the
/// borrowed [`TemporalPriorSession`] bit-identical.
pub struct PriorProposal<'s, 'p> {
    session: &'s mut TemporalPriorSession<'p>,
    proposed: ProposedBlock,
    staged_embed: Tensor<3>,
    staged_record: KvRecord,
    staged_rng: PriorRngState,
}

impl<'s, 'p> PriorProposal<'s, 'p> {
    pub(super) fn new(
        session: &'s mut TemporalPriorSession<'p>,
        proposed: ProposedBlock,
        staged_embed: Tensor<3>,
        staged_record: KvRecord,
        staged_rng: PriorRngState,
    ) -> Self {
        Self {
            session,
            proposed,
            staged_embed,
            staged_record,
            staged_rng,
        }
    }

    /// Inspect the unverified proposed block before deciding whether to commit or discard.
    pub fn proposed(&self) -> &ProposedBlock {
        &self.proposed
    }

    /// Validate the proposal against the configured session ceiling and
    /// atomically commit block history and owned RNG.
    pub fn commit(self) -> Result<AcceptedBlock> {
        self.commit_with_bound(None)
    }

    /// Validate with an optional stricter runtime ceiling and atomically commit
    /// model history and RNG only on success.
    ///
    /// A runtime override can only tighten the configured session ceiling, never
    /// weaken or clear it.
    pub fn commit_with_bound(self, runtime_max_abs_latent: Option<f32>) -> Result<AcceptedBlock> {
        validate_bound(runtime_max_abs_latent)?;
        let cfg = self.session.prior.config();
        let effective_bound = match (cfg.max_abs_latent, runtime_max_abs_latent) {
            (Some(session_bound), Some(override_bound)) => Some(session_bound.min(override_bound)),
            (Some(session_bound), None) => Some(session_bound),
            (None, Some(override_bound)) => Some(override_bound),
            (None, None) => None,
        };
        let accepted = self.proposed.accept(
            self.session.time_base,
            self.session.committed_blocks,
            cfg.block_frames,
            cfg.latent_dim,
            effective_bound,
        )?;
        self.session
            .push_committed_embed(self.staged_embed, self.staged_record)?;
        self.session.rng = self.staged_rng;
        Ok(accepted)
    }

    /// Explicitly discard the proposal without touching committed state.
    pub fn discard(self) {}
}
