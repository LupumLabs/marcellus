//! Interactive RLVR environment, procedural task generator, and parallel batch
//! verifier for exact unit-interval polynomial sign certification and refutation
//! (`navier_arith::unit_sign`).
//!
//! Every episode binds its problem specification to a canonical [`CanonicalId`],
//! meters every attempted proof, refutation, or leaf-bisection probe through
//! [`navier_core::Owner`], and preserves exact typed refusal diagnostics so
//! multi-turn policies can refine failed certificates without reward leakage.

use std::io;
use std::sync::Arc;

use navier_arith::unit_sign::{
    DyadicLeaf, LeafProposalFailure, UNIT_SIGN_COEFFICIENTS, UNIT_SIGN_MAX_DEGREE,
    UNIT_SIGN_MAX_DEPTH, UNIT_SIGN_MAX_LEAVES, UNIT_SIGN_MAX_TERMS, UnitBracketClaim,
    UnitBracketRefusal, UnitMultiplier, UnitPoint, UnitRefutationRefusal, UnitSignBracket,
    UnitSignCertificate, UnitSignClaim, UnitSignRefusal, UnitSquareTerm, UnitWeightedCertificate,
    UnitWeightedRefusal, propose_leaves_with_checkpoint, refute_unit_sign,
    refute_unit_sign_bracket, verify_unit_sign, verify_weighted_unit_sign,
};
use navier_core::{
    BudgetExceeded, CanonicalId, FrameError, FrameWriter, Owner, OwnerCounters, PrepareError,
    Verdict, WorkBudget, WorkUsage,
};
use thiserror::Error;

use crate::protocol::{
    Difficulty, Environment, EpisodeStatus, SplitMix64, StepOutcome, eval_batch_parallel,
};

/// Canonical framing tag for [`UnitSignTask`] identities.
pub const UNIT_SIGN_TASK_ID_TAG: &str = "navier.env.unit-sign.task.v1";

/// Maximum encoded canonical identity size for a [`UnitSignTask`].
pub const MAX_UNIT_SIGN_TASK_ID_BYTES: usize = 1024;

/// Default work budget for single-episode `unit_sign` rollouts.
pub const DEFAULT_UNIT_SIGN_BUDGET: WorkBudget = WorkBudget::new(250_000, 16_384, 16);

/// Errors constructing a [`UnitSignTask`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum UnitSignTaskError {
    /// Coefficient slice exceeds `UNIT_SIGN_COEFFICIENTS` (degree > 32).
    #[error("polynomial has {actual} coefficients; maximum is {UNIT_SIGN_COEFFICIENTS}")]
    DegreeCap {
        /// Number of supplied coefficients.
        actual: usize,
    },
    /// Canonical identity framing failed.
    #[error("failed to frame canonical task identity: {0}")]
    Frame(#[from] FrameError),
}

/// Validated, canonically identified unit-interval polynomial sign task.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitSignTask {
    claim: UnitSignClaim,
    coeffs: Vec<i128>,
    task_id: CanonicalId,
}

impl UnitSignTask {
    /// Constructs and validates a `unit_sign` task with its canonical identity.
    pub fn new(claim: UnitSignClaim, coeffs: Vec<i128>) -> Result<Self, UnitSignTaskError> {
        if coeffs.len() > UNIT_SIGN_COEFFICIENTS {
            return Err(UnitSignTaskError::DegreeCap {
                actual: coeffs.len(),
            });
        }
        let task_id = frame_unit_sign_task(claim, &coeffs)?;
        Ok(Self {
            claim,
            coeffs,
            task_id,
        })
    }

    /// Claim the policy must either prove or refute on `[0, 1]`.
    pub const fn claim(&self) -> UnitSignClaim {
        self.claim
    }

    /// Ascending integer polynomial coefficients `[c_0, ..., c_d]`.
    pub fn coeffs(&self) -> &[i128] {
        &self.coeffs
    }

    /// Formal degree of the stored coefficient vector.
    pub fn formal_degree(&self) -> usize {
        self.coeffs.len().saturating_sub(1)
    }

    /// Canonical domain-tagged byte identity binding this exact task.
    pub fn task_id(&self) -> &CanonicalId {
        &self.task_id
    }
}

fn claim_tag_byte(claim: UnitSignClaim) -> u8 {
    match claim {
        UnitSignClaim::Nonnegative => 0,
        UnitSignClaim::Positive => 1,
        UnitSignClaim::FirstContact => 2,
    }
}

fn frame_unit_sign_task(claim: UnitSignClaim, coeffs: &[i128]) -> Result<CanonicalId, FrameError> {
    let mut writer = FrameWriter::new(UNIT_SIGN_TASK_ID_TAG, MAX_UNIT_SIGN_TASK_ID_BYTES)?;
    writer.write_u8(claim_tag_byte(claim))?;
    writer.write_u32(u32::try_from(coeffs.len()).map_err(|_| FrameError::LengthOverflow)?)?;
    for &c in coeffs {
        writer.write_i128(c)?;
    }
    Ok(writer.finish())
}

/// Owned untrusted input for one weighted sum-of-squares term
/// `weight * multiplier * square(u)^2`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitSquareTermInput {
    /// Nonnegative multiplier on `[0, 1]` (`1`, `u`, `1 - u`, or `u(1 - u)`).
    pub multiplier: UnitMultiplier,
    /// Nonnegative integer weight.
    pub weight: i128,
    /// Ascending coefficients of `F(u)` (validated to `<= UNIT_SIGN_COEFFICIENTS`).
    pub square: Vec<i128>,
}

/// Policy action submitted on one turn of a [`UnitSignEnv`] episode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnitSignAction {
    /// Submit a dyadic Bernstein subdivision certificate `k p = u^a (1 - u)^b s^2 h`.
    SubmitSubdivision {
        scale: u64,
        left_order: usize,
        right_order: usize,
        root: Vec<i128>,
        factor: Vec<i128>,
        leaves: Vec<DyadicLeaf>,
    },
    /// Submit a weighted sum-of-squares certificate
    /// `K p = u^a (1 - u)^b S^2 (E + sum w_i m_i F_i^2)`.
    SubmitWeighted {
        scale: i128,
        left_order: usize,
        right_order: usize,
        root: Vec<i128>,
        offset: i128,
        terms: Vec<UnitSquareTermInput>,
    },
    /// Submit an exact rational counterexample `numerator / denominator in [0, 1]`.
    SubmitPointRefutation { numerator: u64, denominator: u64 },
    /// Submit an algebraic divisor sign-change bracket `k p = f g` with opposite signs
    /// of `f` at `low < high` in `[0, 1]` (valid for `Positive` and `FirstContact`).
    SubmitBracketRefutation {
        scale: u64,
        divisor: Vec<i128>,
        cofactor: Vec<i128>,
        low: UnitPoint,
        high: UnitPoint,
    },
    /// Invoke the metered untrusted dyadic leaf-proposal helper on `factor`.
    /// Requires [`UnitSignEnvConfig::allow_leaf_probe`] to be `true`.
    ProbeLeaves {
        factor: Vec<i128>,
        max_depth: u32,
        max_leaves: usize,
    },
}

/// Which proof mechanism certified the claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnitSignProofMethod {
    /// Dyadic Bernstein leaf cover with `leaf_count` leaves.
    Subdivision { leaf_count: usize },
    /// Weighted sum-of-squares decomposition with `term_count` square terms.
    Weighted { term_count: usize },
}

/// Exact certified proof receipt bound to the assigned task's [`CanonicalId`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitSignProofReceipt {
    task_id: CanonicalId,
    claim: UnitSignClaim,
    method: UnitSignProofMethod,
}

impl UnitSignProofReceipt {
    /// Canonical identity of the certified [`UnitSignTask`].
    pub fn task_id(&self) -> &CanonicalId {
        &self.task_id
    }

    /// Claim certified by the kernel.
    pub const fn claim(&self) -> UnitSignClaim {
        self.claim
    }

    /// Verification method accepted by the kernel.
    pub const fn method(&self) -> UnitSignProofMethod {
        self.method
    }
}

/// Which refutation witness disproved the claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnitSignRefutationWitness {
    /// Direct rational point violation `p(point)`.
    Point(UnitPoint),
    /// Strict interior root bracketed between `low` and `high`.
    Bracket { low: UnitPoint, high: UnitPoint },
}

/// Exact certified refutation receipt bound to the assigned task's [`CanonicalId`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitSignRefutationReceipt {
    task_id: CanonicalId,
    claim: UnitSignClaim,
    witness: UnitSignRefutationWitness,
}

impl UnitSignRefutationReceipt {
    /// Canonical identity of the refuted [`UnitSignTask`].
    pub fn task_id(&self) -> &CanonicalId {
        &self.task_id
    }

    /// Claim disproved by the kernel.
    pub const fn claim(&self) -> UnitSignClaim {
        self.claim
    }

    /// Exact witness accepted by the kernel.
    pub const fn witness(&self) -> UnitSignRefutationWitness {
        self.witness
    }
}

/// Inconclusive diagnostic output from a budgeted helper probe (never settles the task).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitSignProbeSummary {
    /// Proposed dyadic leaves tiling `[0, 1]` for the probed factor.
    pub leaves: Vec<DyadicLeaf>,
}

/// Typed, structured refusal reason for one [`UnitSignEnv`] step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum UnitSignRefusalReason {
    /// The episode is already settled or truncated.
    #[error("episode is already closed")]
    EpisodeClosed,
    /// `ProbeLeaves` was called while leaf probing is disabled by environment policy.
    #[error("leaf proposal probe is disabled for this episode")]
    ProbeDisabled,
    /// Resource budget exceeded prior to or during verification.
    #[error("work budget exceeded: {0}")]
    Budget(#[from] BudgetExceeded),
    /// Input exceeded preflight structural caps before invoking the kernel.
    #[error("invalid untrusted input: {0}")]
    InvalidInput(&'static str),
    /// Dyadic subdivision certificate rejected by `verify_unit_sign`.
    #[error("subdivision certificate refused: {0:?}")]
    Subdivision(UnitSignRefusal),
    /// Weighted sum-of-squares certificate rejected by `verify_weighted_unit_sign`.
    #[error("weighted certificate refused: {0:?}")]
    Weighted(UnitWeightedRefusal),
    /// Point refutation rejected by `refute_unit_sign`.
    #[error("point refutation refused: {0:?}")]
    PointRefutation(UnitRefutationRefusal),
    /// Bracket refutation is undefined for `UnitSignClaim::Nonnegative`.
    #[error("bracket refutation is only valid for Positive or FirstContact claims")]
    BracketNotApplicable,
    /// Bracket refutation rejected by `refute_unit_sign_bracket`.
    #[error("bracket refutation refused: {0:?}")]
    BracketRefutation(UnitBracketRefusal),
    /// Budgeted leaf proposal failed to find a cover within caps.
    #[error("leaf probe failed: {0:?}")]
    LeafProbeFailed(LeafProposalFailure),
}

/// Four-outcome verification verdict emitted by [`UnitSignEnv::step`].
pub type UnitSignVerdict = Verdict<
    UnitSignProofReceipt,
    UnitSignRefutationReceipt,
    UnitSignProbeSummary,
    UnitSignRefusalReason,
>;

/// Configuration knobs for [`UnitSignEnv`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnitSignEnvConfig {
    /// Resource ceilings enforced by the episode's [`navier_core::WorkMeter`].
    pub budget: WorkBudget,
    /// Whether the policy may invoke [`UnitSignAction::ProbeLeaves`].
    pub allow_leaf_probe: bool,
}

impl Default for UnitSignEnvConfig {
    fn default() -> Self {
        Self {
            budget: DEFAULT_UNIT_SIGN_BUDGET,
            allow_leaf_probe: true,
        }
    }
}

/// Structured observation visible to a policy before or after a step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitSignObservation {
    /// Canonical identity of the assigned task.
    pub task_id: CanonicalId,
    /// Claim to certify or refute.
    pub claim: UnitSignClaim,
    /// Ascending polynomial coefficients.
    pub coeffs: Vec<i128>,
    /// Current episode lifecycle status.
    pub status: EpisodeStatus,
    /// Whether `ProbeLeaves` is permitted in this episode.
    pub allow_leaf_probe: bool,
    /// Most recent successful leaf probe output, if any.
    pub last_probe: Option<UnitSignProbeSummary>,
    /// Most recent refusal diagnostic for multi-turn refinement, if the last
    /// action was refused.
    pub last_refusal: Option<UnitSignRefusalReason>,
    /// Remaining work budget.
    pub remaining: WorkUsage,
    /// Monotonic owner lifecycle counters.
    pub counters: OwnerCounters,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SettledOutcome {
    Proof(UnitSignProofReceipt),
    Refutation(UnitSignRefutationReceipt),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct UnitSignState {
    settled: Option<SettledOutcome>,
    last_probe: Option<UnitSignProbeSummary>,
}

/// Interactive, forkable, work-metered RLVR environment for `unit_sign`.
///
/// The immutable [`UnitSignTask`] is shared via [`Arc`] so [`Environment::fork`]
/// clones only the compact episode state and work meter.
///
/// Note on stack depth: `navier_arith::unit_sign` uses up to ~460 KiB of stack
/// on maximal-degree inputs in unoptimized builds. Callers on small-stack
/// threads should invoke steps through [`crate::protocol::run_on_worker_stack`]
/// or [`verify_unit_sign_batch`].
#[derive(Clone, Debug)]
pub struct UnitSignEnv {
    task: Arc<UnitSignTask>,
    allow_leaf_probe: bool,
    owner: Owner<UnitSignState>,
    last_refusal: Option<UnitSignRefusalReason>,
}

impl UnitSignEnv {
    /// Creates a fresh episode for `task` under `config`.
    pub fn new(task: UnitSignTask, config: UnitSignEnvConfig) -> Self {
        Self {
            task: Arc::new(task),
            allow_leaf_probe: config.allow_leaf_probe,
            owner: Owner::new(UnitSignState::default(), config.budget),
            last_refusal: None,
        }
    }

    /// Creates a fresh episode sharing an `Arc<UnitSignTask>`.
    pub fn from_shared(task: Arc<UnitSignTask>, config: UnitSignEnvConfig) -> Self {
        Self {
            task,
            allow_leaf_probe: config.allow_leaf_probe,
            owner: Owner::new(UnitSignState::default(), config.budget),
            last_refusal: None,
        }
    }

    /// Whether [`UnitSignAction::ProbeLeaves`] is enabled.
    pub const fn allow_leaf_probe(&self) -> bool {
        self.allow_leaf_probe
    }

    /// Returns the settled proof receipt if the episode ended in `Certified`.
    pub fn settled_proof(&self) -> Option<&UnitSignProofReceipt> {
        match &self.owner.state().settled {
            Some(SettledOutcome::Proof(receipt)) => Some(receipt),
            _ => None,
        }
    }

    /// Returns the settled refutation receipt if the episode ended in `Refuted`.
    pub fn settled_refutation(&self) -> Option<&UnitSignRefutationReceipt> {
        match &self.owner.state().settled {
            Some(SettledOutcome::Refutation(receipt)) => Some(receipt),
            _ => None,
        }
    }

    /// Executes one metered step from a borrowed [`UnitSignAction`] without
    /// cloning untrusted payloads prior to structural validation and budget
    /// reservation.
    pub fn step_ref(
        &mut self,
        action: &UnitSignAction,
    ) -> StepOutcome<UnitSignObservation, UnitSignVerdict> {
        if self.status().is_done() {
            let reason = UnitSignRefusalReason::EpisodeClosed;
            self.last_refusal = Some(reason);
            return StepOutcome {
                observation: self.observation(),
                verdict: Verdict::Refused(reason),
                status: self.status(),
                step_usage: WorkUsage::ZERO,
                total_usage: self.usage(),
                remaining: self.remaining(),
                counters: self.counters(),
            };
        }

        let usage_before = self.owner.meter().used();
        let task = Arc::clone(&self.task);
        let allow_probe = self.allow_leaf_probe;

        let prepared = self.owner.prepare(|state, charge| {
            let coeffs = task.coeffs();
            let claim = task.claim();
            match action {
                UnitSignAction::SubmitSubdivision {
                    scale,
                    left_order,
                    right_order,
                    root,
                    factor,
                    leaves,
                } => {
                    if root.len() > UNIT_SIGN_COEFFICIENTS {
                        return Err(PrepareError::Rejected(UnitSignRefusalReason::InvalidInput(
                            "root exceeds UNIT_SIGN_COEFFICIENTS",
                        )));
                    }
                    if factor.len() > UNIT_SIGN_COEFFICIENTS {
                        return Err(PrepareError::Rejected(UnitSignRefusalReason::InvalidInput(
                            "factor exceeds UNIT_SIGN_COEFFICIENTS",
                        )));
                    }
                    if leaves.len() > UNIT_SIGN_MAX_LEAVES {
                        return Err(PrepareError::Rejected(UnitSignRefusalReason::InvalidInput(
                            "leaves exceed UNIT_SIGN_MAX_LEAVES",
                        )));
                    }
                    let read_words = 3u64
                        .saturating_add(poly_words(coeffs.len()))
                        .saturating_add(poly_words(root.len()))
                        .saturating_add(poly_words(factor.len()))
                        .saturating_add((leaves.len() as u64).saturating_mul(2));
                    let rounds = 1u64.saturating_add(leaves.len() as u64);
                    charge
                        .charge(WorkUsage {
                            read_words,
                            rounds,
                            actions: 0,
                        })
                        .map_err(PrepareError::Budget)?;

                    let cert = UnitSignCertificate {
                        scale: *scale,
                        left_order: *left_order,
                        right_order: *right_order,
                        root,
                        factor,
                        leaves,
                    };
                    match verify_unit_sign(claim, coeffs, &cert) {
                        Ok(proof) => {
                            let receipt = UnitSignProofReceipt {
                                task_id: task.task_id().clone(),
                                claim: proof.claim(),
                                method: UnitSignProofMethod::Subdivision {
                                    leaf_count: leaves.len(),
                                },
                            };
                            let mut next = state.clone();
                            next.settled = Some(SettledOutcome::Proof(receipt.clone()));
                            Ok((next, Verdict::Certified(receipt)))
                        }
                        Err(refusal) => Err(PrepareError::Rejected(
                            UnitSignRefusalReason::Subdivision(refusal),
                        )),
                    }
                }
                UnitSignAction::SubmitWeighted {
                    scale,
                    left_order,
                    right_order,
                    root,
                    offset,
                    terms,
                } => {
                    if root.len() > UNIT_SIGN_COEFFICIENTS {
                        return Err(PrepareError::Rejected(UnitSignRefusalReason::InvalidInput(
                            "root exceeds UNIT_SIGN_COEFFICIENTS",
                        )));
                    }
                    if terms.len() > UNIT_SIGN_MAX_TERMS {
                        return Err(PrepareError::Rejected(UnitSignRefusalReason::InvalidInput(
                            "terms exceed UNIT_SIGN_MAX_TERMS",
                        )));
                    }
                    // Validate lengths and reserve read words purely from slice
                    // lengths BEFORE allocating or copying padded square arrays.
                    let mut term_words: u64 = 0;
                    for term in terms {
                        if term.square.len() > UNIT_SIGN_COEFFICIENTS {
                            return Err(PrepareError::Rejected(
                                UnitSignRefusalReason::InvalidInput(
                                    "term square exceeds UNIT_SIGN_COEFFICIENTS",
                                ),
                            ));
                        }
                        term_words = term_words
                            .saturating_add(3)
                            .saturating_add(poly_words(term.square.len()));
                    }
                    let read_words = 6u64
                        .saturating_add(poly_words(coeffs.len()))
                        .saturating_add(poly_words(root.len()))
                        .saturating_add(term_words);
                    let rounds = 1u64.saturating_add(terms.len() as u64);
                    charge
                        .charge(WorkUsage {
                            read_words,
                            rounds,
                            actions: 0,
                        })
                        .map_err(PrepareError::Budget)?;

                    let mut packed_terms = Vec::with_capacity(terms.len());
                    for term in terms {
                        let packed =
                            UnitSquareTerm::new(term.multiplier, term.weight, &term.square)
                                .expect("square length validated above");
                        packed_terms.push(packed);
                    }

                    let cert = UnitWeightedCertificate {
                        scale: *scale,
                        left_order: *left_order,
                        right_order: *right_order,
                        root,
                        offset: *offset,
                        terms: &packed_terms,
                    };
                    match verify_weighted_unit_sign(claim, coeffs, &cert) {
                        Ok(proof) => {
                            let receipt = UnitSignProofReceipt {
                                task_id: task.task_id().clone(),
                                claim: proof.claim(),
                                method: UnitSignProofMethod::Weighted {
                                    term_count: packed_terms.len(),
                                },
                            };
                            let mut next = state.clone();
                            next.settled = Some(SettledOutcome::Proof(receipt.clone()));
                            Ok((next, Verdict::Certified(receipt)))
                        }
                        Err(refusal) => Err(PrepareError::Rejected(
                            UnitSignRefusalReason::Weighted(refusal),
                        )),
                    }
                }
                UnitSignAction::SubmitPointRefutation {
                    numerator,
                    denominator,
                } => {
                    let read_words = 2u64.saturating_add(poly_words(coeffs.len()));
                    charge
                        .charge(WorkUsage {
                            read_words,
                            rounds: 1,
                            actions: 0,
                        })
                        .map_err(PrepareError::Budget)?;
                    let point = UnitPoint {
                        numerator: *numerator,
                        denominator: *denominator,
                    };
                    match refute_unit_sign(claim, coeffs, point) {
                        Ok(refutation) => {
                            let receipt = UnitSignRefutationReceipt {
                                task_id: task.task_id().clone(),
                                claim: refutation.claim(),
                                witness: UnitSignRefutationWitness::Point(refutation.point()),
                            };
                            let mut next = state.clone();
                            next.settled = Some(SettledOutcome::Refutation(receipt.clone()));
                            Ok((next, Verdict::Refuted(receipt)))
                        }
                        Err(refusal) => Err(PrepareError::Rejected(
                            UnitSignRefusalReason::PointRefutation(refusal),
                        )),
                    }
                }
                UnitSignAction::SubmitBracketRefutation {
                    scale,
                    divisor,
                    cofactor,
                    low,
                    high,
                } => {
                    let bracket_claim = match claim {
                        UnitSignClaim::Nonnegative => {
                            return Err(PrepareError::Rejected(
                                UnitSignRefusalReason::BracketNotApplicable,
                            ));
                        }
                        UnitSignClaim::Positive => UnitBracketClaim::Positive,
                        UnitSignClaim::FirstContact => UnitBracketClaim::FirstContact,
                    };
                    if divisor.len() > UNIT_SIGN_COEFFICIENTS {
                        return Err(PrepareError::Rejected(UnitSignRefusalReason::InvalidInput(
                            "divisor exceeds UNIT_SIGN_COEFFICIENTS",
                        )));
                    }
                    if cofactor.len() > UNIT_SIGN_COEFFICIENTS {
                        return Err(PrepareError::Rejected(UnitSignRefusalReason::InvalidInput(
                            "cofactor exceeds UNIT_SIGN_COEFFICIENTS",
                        )));
                    }
                    let read_words = 5u64
                        .saturating_add(poly_words(coeffs.len()))
                        .saturating_add(poly_words(divisor.len()))
                        .saturating_add(poly_words(cofactor.len()));
                    charge
                        .charge(WorkUsage {
                            read_words,
                            rounds: 2,
                            actions: 0,
                        })
                        .map_err(PrepareError::Budget)?;
                    let bracket = UnitSignBracket {
                        scale: *scale,
                        divisor,
                        cofactor,
                        low: *low,
                        high: *high,
                    };
                    match refute_unit_sign_bracket(bracket_claim, coeffs, &bracket) {
                        Ok(refutation) => {
                            let receipt = UnitSignRefutationReceipt {
                                task_id: task.task_id().clone(),
                                claim: refutation.claim(),
                                witness: UnitSignRefutationWitness::Bracket {
                                    low: refutation.low(),
                                    high: refutation.high(),
                                },
                            };
                            let mut next = state.clone();
                            next.settled = Some(SettledOutcome::Refutation(receipt.clone()));
                            Ok((next, Verdict::Refuted(receipt)))
                        }
                        Err(refusal) => Err(PrepareError::Rejected(
                            UnitSignRefusalReason::BracketRefutation(refusal),
                        )),
                    }
                }
                UnitSignAction::ProbeLeaves {
                    factor,
                    max_depth,
                    max_leaves,
                } => {
                    if !allow_probe {
                        return Err(PrepareError::Rejected(UnitSignRefusalReason::ProbeDisabled));
                    }
                    if factor.len() > UNIT_SIGN_COEFFICIENTS {
                        return Err(PrepareError::Rejected(UnitSignRefusalReason::InvalidInput(
                            "probe factor exceeds UNIT_SIGN_COEFFICIENTS",
                        )));
                    }
                    let capped_leaves = (*max_leaves).min(UNIT_SIGN_MAX_LEAVES);
                    if capped_leaves == 0 {
                        return Err(PrepareError::Rejected(UnitSignRefusalReason::InvalidInput(
                            "probe max_leaves must be > 0",
                        )));
                    }
                    let capped_depth = (*max_depth).min(UNIT_SIGN_MAX_DEPTH);
                    charge
                        .charge_read_words(1u64.saturating_add(poly_words(factor.len())))
                        .map_err(PrepareError::Budget)?;

                    let mut scratch = vec![DyadicLeaf { depth: 0, index: 0 }; capped_leaves];
                    let res =
                        propose_leaves_with_checkpoint(factor, capped_depth, &mut scratch, || {
                            charge.charge_rounds(1)
                        });
                    match res {
                        Err(budget_err) => Err(PrepareError::Budget(budget_err)),
                        Ok(Err(failure)) => Err(PrepareError::Rejected(
                            UnitSignRefusalReason::LeafProbeFailed(failure),
                        )),
                        Ok(Ok(count)) => {
                            // Copy out only the produced leaves so verdicts do not
                            // retain the full scratch capacity.
                            let leaves = scratch[..count].to_vec();
                            let summary = UnitSignProbeSummary { leaves };
                            let mut next = state.clone();
                            next.last_probe = Some(summary.clone());
                            Ok((next, Verdict::Inconclusive(summary)))
                        }
                    }
                }
            }
        });

        let (verdict, step_usage) = match prepared {
            Ok(prep) => {
                let receipt = prep.commit();
                self.last_refusal = None;
                (receipt.metadata, receipt.charged)
            }
            Err(PrepareError::Budget(exceeded)) => {
                let reason = UnitSignRefusalReason::Budget(exceeded);
                self.last_refusal = Some(reason);
                let step_usage = self
                    .owner
                    .meter()
                    .used()
                    .checked_sub(usage_before)
                    .expect("WorkMeter usage is strictly monotonic");
                (Verdict::Refused(reason), step_usage)
            }
            Err(PrepareError::Rejected(reason)) => {
                self.last_refusal = Some(reason);
                let step_usage = self
                    .owner
                    .meter()
                    .used()
                    .checked_sub(usage_before)
                    .expect("WorkMeter usage is strictly monotonic");
                (Verdict::Refused(reason), step_usage)
            }
        };

        StepOutcome {
            observation: self.observation(),
            verdict,
            status: self.status(),
            step_usage,
            total_usage: self.usage(),
            remaining: self.remaining(),
            counters: self.counters(),
        }
    }
}

fn poly_words(len: usize) -> u64 {
    (len as u64).saturating_mul(2)
}

impl Environment for UnitSignEnv {
    type Task = UnitSignTask;
    type Action = UnitSignAction;
    type Observation = UnitSignObservation;
    type Verdict = UnitSignVerdict;

    fn task(&self) -> &Self::Task {
        &self.task
    }

    fn task_id(&self) -> &CanonicalId {
        self.task.task_id()
    }

    fn status(&self) -> EpisodeStatus {
        if self.owner.state().settled.is_some() {
            EpisodeStatus::Settled
        } else if self.owner.meter().remaining().actions == 0 {
            EpisodeStatus::Truncated
        } else {
            EpisodeStatus::Running
        }
    }

    fn budget(&self) -> WorkBudget {
        self.owner.meter().budget()
    }

    fn usage(&self) -> WorkUsage {
        self.owner.meter().used()
    }

    fn remaining(&self) -> WorkUsage {
        self.owner.meter().remaining()
    }

    fn counters(&self) -> OwnerCounters {
        self.owner.counters()
    }

    fn observation(&self) -> Self::Observation {
        let state = self.owner.state();
        UnitSignObservation {
            task_id: self.task.task_id().clone(),
            claim: self.task.claim(),
            coeffs: self.task.coeffs().to_vec(),
            status: self.status(),
            allow_leaf_probe: self.allow_leaf_probe,
            last_probe: state.last_probe.clone(),
            last_refusal: self.last_refusal,
            remaining: self.remaining(),
            counters: self.counters(),
        }
    }

    fn step(&mut self, action: Self::Action) -> StepOutcome<Self::Observation, Self::Verdict> {
        self.step_ref(&action)
    }
}

/// One single-shot verification request for [`verify_unit_sign_batch`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitSignBatchItem {
    /// Assigned task.
    pub task: UnitSignTask,
    /// Untrusted candidate action submitted by the policy.
    pub action: UnitSignAction,
    /// Per-item work budget.
    pub budget: WorkBudget,
    /// Whether `ProbeLeaves` is permitted on this item.
    pub allow_leaf_probe: bool,
}

/// Verifies a batch of `(task, action)` rollouts in parallel across up to
/// `max_workers` scoped threads (each with a 2 MiB stack), preserving input
/// order and validating borrowed actions without cloning untrusted payloads.
pub fn verify_unit_sign_batch(
    items: &[UnitSignBatchItem],
    max_workers: usize,
) -> io::Result<Vec<StepOutcome<UnitSignObservation, UnitSignVerdict>>> {
    eval_batch_parallel(items, max_workers, |item| {
        let mut env = UnitSignEnv::new(
            item.task.clone(),
            UnitSignEnvConfig {
                budget: item.budget,
                allow_leaf_probe: item.allow_leaf_probe,
            },
        );
        env.step_ref(&item.action)
    })
}

/// Structural family of a procedurally generated [`UnitSignTask`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnitSignTaskFamily {
    /// Strictly positive sum-of-squares plus margin (`Positive`, true).
    PositiveMargin,
    /// Grazing interior/boundary square root (`Nonnegative`, true).
    NonnegativeGrazing,
    /// Strict prefix factor `(1 - u)^beta * h(u)` (`FirstContact`, true).
    FirstContactStrict,
    /// Narrow negative dip around an interior rational point (`Nonnegative`/`Positive`, false).
    RefutableRationalDip,
    /// Irrational interior double root `(k u^2 - r)^2` (`Positive`/`FirstContact`, false;
    /// requires algebraic bracket refutation rather than rational point sampling).
    RefutableIrrationalBracket,
}

/// Output of [`generate_unit_sign_task`].
///
/// `task` contains only what the policy should see; `expected_truth` and `family`
/// support curriculum balancing and offline audit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedUnitSignTask {
    /// Public task instance for the policy.
    pub task: UnitSignTask,
    /// Seed that deterministically produced this task.
    pub seed: u64,
    /// Requested difficulty tier.
    pub difficulty: Difficulty,
    /// Ground-truth validity of `task.claim()` on `[0, 1]` by construction.
    pub expected_truth: bool,
    /// Structural generator family.
    pub family: UnitSignTaskFamily,
}

fn poly_mul_checked(a: &[i128], b: &[i128]) -> Option<Vec<i128>> {
    if a.is_empty() || b.is_empty() {
        return Some(Vec::new());
    }
    let out_len = a.len() + b.len() - 1;
    if out_len > UNIT_SIGN_COEFFICIENTS {
        return None;
    }
    let mut out = vec![0i128; out_len];
    for (i, &ai) in a.iter().enumerate() {
        for (j, &bj) in b.iter().enumerate() {
            let prod = ai.checked_mul(bj)?;
            out[i + j] = out[i + j].checked_add(prod)?;
        }
    }
    Some(out)
}

fn poly_add_checked(a: &[i128], b: &[i128]) -> Option<Vec<i128>> {
    let out_len = a.len().max(b.len());
    let mut out = vec![0i128; out_len];
    for (i, slot) in out.iter_mut().enumerate() {
        let av = a.get(i).copied().unwrap_or(0);
        let bv = b.get(i).copied().unwrap_or(0);
        *slot = av.checked_add(bv)?;
    }
    Some(out)
}

fn poly_scale_checked(a: &[i128], k: i128) -> Option<Vec<i128>> {
    a.iter().map(|&c| c.checked_mul(k)).collect()
}

fn trim_trailing_zeros(mut p: Vec<i128>) -> Vec<i128> {
    while p.len() > 1 && *p.last().unwrap_or(&0) == 0 {
        p.pop();
    }
    p
}

/// Builds a strictly positive polynomial on `[0, 1]` of degree `2 * pairs`:
/// `margin + sum_{i=0..pairs} w_i * (a_i * u - b_i)^2`, with `0 < b_i < a_i`.
fn gen_positive_factor(
    rng: &mut SplitMix64,
    pairs: usize,
    max_scale: i128,
    margin: i128,
) -> Vec<i128> {
    let mut acc = vec![margin];
    for _ in 0..pairs {
        let a = rng.gen_range_i128(2, max_scale);
        let b = rng.gen_range_i128(1, a - 1);
        let w = rng.gen_range_i128(1, 4);
        let lin = [-b, a];
        let sq = poly_mul_checked(&lin, &lin).expect("quadratic fits i128");
        let scaled = poly_scale_checked(&sq, w).expect("scaled quadratic fits i128");
        acc = poly_add_checked(&acc, &scaled).expect("sum fits i128");
    }
    trim_trailing_zeros(acc)
}

/// Deterministically generates a calibrated [`UnitSignTask`] from `(seed, difficulty)`.
pub fn generate_unit_sign_task(seed: u64, difficulty: Difficulty) -> GeneratedUnitSignTask {
    let mut rng = SplitMix64::new(seed ^ 0x51A9_CE17_D00D_BEEF);
    let family = match rng.gen_below(5) {
        0 => UnitSignTaskFamily::PositiveMargin,
        1 => UnitSignTaskFamily::NonnegativeGrazing,
        2 => UnitSignTaskFamily::FirstContactStrict,
        3 => UnitSignTaskFamily::RefutableRationalDip,
        _ => UnitSignTaskFamily::RefutableIrrationalBracket,
    };
    generate_unit_sign_task_in_family(seed, difficulty, family)
}

/// Internal generator returning both the public task and an optional constructive
/// witness used only by crate tests to audit curriculum soundness.
fn generate_with_witness(
    seed: u64,
    difficulty: Difficulty,
    family: UnitSignTaskFamily,
) -> (GeneratedUnitSignTask, UnitSignAction) {
    let mut rng = SplitMix64::new(seed ^ 0xA5A5_5A5A_1357_2468);
    let (max_scale, extra_factors, margin) = match difficulty {
        Difficulty::Easy => (5i128, 1usize, rng.gen_range_i128(3, 10)),
        Difficulty::Medium => (10i128, 2usize, rng.gen_range_i128(1, 3)),
        Difficulty::Hard => (18i128, 3usize, 1i128),
    };

    let (claim, coeffs, expected_truth, witness) = match family {
        UnitSignTaskFamily::PositiveMargin => {
            let mut p = gen_positive_factor(&mut rng, 1, max_scale, margin);
            for _ in 0..extra_factors {
                let factor = gen_positive_factor(&mut rng, 1, max_scale.min(8), margin);
                if let Some(prod) = poly_mul_checked(&p, &factor) {
                    p = prod;
                }
            }
            let coeffs = trim_trailing_zeros(p);
            let witness = UnitSignAction::ProbeLeaves {
                factor: coeffs.clone(),
                max_depth: 20,
                max_leaves: 512,
            };
            (UnitSignClaim::Positive, coeffs, true, witness)
        }
        UnitSignTaskFamily::NonnegativeGrazing => {
            let q = rng.gen_range_i128(2, max_scale);
            let r = rng.gen_range_i128(1, q - 1);
            let root = vec![-r, q];
            let mut p = poly_mul_checked(&root, &root).expect("square fits");
            let left_order =
                rng.gen_range_usize(0, if difficulty == Difficulty::Easy { 1 } else { 2 });
            let right_order =
                rng.gen_range_usize(0, if difficulty == Difficulty::Easy { 1 } else { 2 });
            for _ in 0..left_order {
                p = poly_mul_checked(&p, &[0, 1]).expect("u factor fits");
            }
            for _ in 0..right_order {
                p = poly_mul_checked(&p, &[1, -1]).expect("(1-u) factor fits");
            }
            let h = gen_positive_factor(&mut rng, 1, max_scale.min(8), margin);
            let factor = if let Some(prod) = poly_mul_checked(&p, &h) {
                p = prod;
                h
            } else {
                vec![1]
            };
            let witness = UnitSignAction::SubmitSubdivision {
                scale: 1,
                left_order,
                right_order,
                root,
                factor,
                leaves: Vec::new(),
            };
            (
                UnitSignClaim::Nonnegative,
                trim_trailing_zeros(p),
                true,
                witness,
            )
        }
        UnitSignTaskFamily::FirstContactStrict => {
            let beta = rng.gen_range_usize(1, if difficulty == Difficulty::Hard { 3 } else { 2 });
            let mut p = vec![1i128];
            for _ in 0..beta {
                p = poly_mul_checked(&p, &[1, -1]).expect("(1-u) factor fits");
            }
            let mut factor = vec![1i128];
            for _ in 0..extra_factors.min(2) {
                let h = gen_positive_factor(&mut rng, 1, max_scale.min(8), margin);
                if let (Some(prod), Some(next_factor)) =
                    (poly_mul_checked(&p, &h), poly_mul_checked(&factor, &h))
                {
                    p = prod;
                    factor = next_factor;
                }
            }
            let witness = UnitSignAction::SubmitSubdivision {
                scale: 1,
                left_order: 0,
                right_order: beta,
                root: vec![1],
                factor: trim_trailing_zeros(factor),
                leaves: Vec::new(),
            };
            (
                UnitSignClaim::FirstContact,
                trim_trailing_zeros(p),
                true,
                witness,
            )
        }
        UnitSignTaskFamily::RefutableRationalDip => {
            let claim = if rng.gen_bool() {
                UnitSignClaim::Nonnegative
            } else {
                UnitSignClaim::Positive
            };
            let a = rng.gen_range_i128(3, max_scale);
            let b = rng.gen_range_i128(1, a - 1);
            let lin = [-b, a];
            let sq = poly_mul_checked(&lin, &lin).expect("square fits");
            let dip = match difficulty {
                Difficulty::Easy => rng.gen_range_i128(2, 5),
                Difficulty::Medium => rng.gen_range_i128(1, 2),
                Difficulty::Hard => 1,
            };
            let mut p = poly_add_checked(&sq, &[-dip]).expect("dip fits");
            if difficulty != Difficulty::Easy {
                let h = gen_positive_factor(&mut rng, 1, max_scale.min(6), 1);
                if let Some(prod) = poly_mul_checked(&p, &h) {
                    p = prod;
                }
            }
            let witness = UnitSignAction::SubmitPointRefutation {
                numerator: b as u64,
                denominator: a as u64,
            };
            (claim, trim_trailing_zeros(p), false, witness)
        }
        UnitSignTaskFamily::RefutableIrrationalBracket => {
            // Pairs `(k, r)` with `0 < r < k` and `k * r` non-square so `k * u^2 - r`
            // has an irrational root `sqrt(r / k)` strictly inside `(0, 1)`.
            const IRRATIONAL_PAIRS: [(i128, i128); 8] = [
                (2, 1),
                (3, 1),
                (3, 2),
                (5, 2),
                (5, 3),
                (7, 2),
                (7, 3),
                (7, 5),
            ];
            let (k, r) = IRRATIONAL_PAIRS[rng.gen_below(IRRATIONAL_PAIRS.len() as u64) as usize];
            let divisor = vec![-r, 0, k];
            // Squaring `divisor` yields `p(u) >= 0` everywhere with `p(q) > 0` for
            // every rational `q in [0, 1)`, so rational point sampling cannot refute
            // `Positive` or `FirstContact`; only algebraic bracket refutation succeeds.
            let mut cofactor = divisor.clone();
            let mut p = poly_mul_checked(&divisor, &cofactor).expect("quartic fits");
            let claim = if rng.gen_bool() {
                UnitSignClaim::Positive
            } else {
                cofactor = poly_mul_checked(&cofactor, &[1, -1]).expect("(1-u) cofactor fits");
                p = poly_mul_checked(&p, &[1, -1]).expect("(1-u) factor fits");
                UnitSignClaim::FirstContact
            };
            if difficulty == Difficulty::Hard {
                let h = gen_positive_factor(&mut rng, 1, 5, 1);
                if let (Some(prod), Some(next_cof)) =
                    (poly_mul_checked(&p, &h), poly_mul_checked(&cofactor, &h))
                {
                    p = prod;
                    cofactor = next_cof;
                }
            }
            let witness = UnitSignAction::SubmitBracketRefutation {
                scale: 1,
                divisor,
                cofactor: trim_trailing_zeros(cofactor),
                low: UnitPoint {
                    numerator: 0,
                    denominator: 1,
                },
                high: UnitPoint {
                    numerator: 1,
                    denominator: 1,
                },
            };
            (claim, trim_trailing_zeros(p), false, witness)
        }
    };

    debug_assert!(coeffs.len() <= UNIT_SIGN_MAX_DEGREE + 1);
    let task = UnitSignTask::new(claim, coeffs).expect("generated task fits kernel caps");
    (
        GeneratedUnitSignTask {
            task,
            seed,
            difficulty,
            expected_truth,
            family,
        },
        witness,
    )
}

/// Deterministically generates a [`UnitSignTask`] in a specific [`UnitSignTaskFamily`].
pub fn generate_unit_sign_task_in_family(
    seed: u64,
    difficulty: Difficulty,
    family: UnitSignTaskFamily,
) -> GeneratedUnitSignTask {
    generate_with_witness(seed, difficulty, family).0
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grader::BinaryVerdictGrader;
    use crate::protocol::{replay_episode, run_on_worker_stack};
    use navier_arith::unit_sign::UnitSignStage;
    use proptest::prelude::*;

    #[test]
    fn multi_turn_probe_refine_and_certify_flow() {
        run_on_worker_stack(|| {
            // p(u) = (4u - 2)^2 + 1 = 5 - 16u + 16u^2 > 0 on [0, 1].
            let task = UnitSignTask::new(UnitSignClaim::Positive, vec![5, -16, 16]).unwrap();
            let mut env = UnitSignEnv::new(task.clone(), UnitSignEnvConfig::default());
            assert_eq!(env.status(), EpisodeStatus::Running);

            // Turn 1: naive single leaf [0, 1] fails Bernstein positivity -> structured refusal.
            let step1 = env.step(UnitSignAction::SubmitSubdivision {
                scale: 1,
                left_order: 0,
                right_order: 0,
                root: vec![1],
                factor: vec![5, -16, 16],
                leaves: vec![DyadicLeaf { depth: 0, index: 0 }],
            });
            assert_eq!(step1.status, EpisodeStatus::Running);
            assert!(matches!(
                step1.verdict,
                Verdict::Refused(UnitSignRefusalReason::Subdivision(
                    UnitSignRefusal::LeafSign { leaf: 0, .. }
                ))
            ));
            assert!(step1.step_usage.actions == 1 && step1.step_usage.read_words > 0);
            assert_eq!(step1.counters.refused, 1);
            assert_eq!(step1.counters.committed, 0);

            // Fork before probing so we can test independent branches.
            let mut branch_weighted = env.fork();

            // Turn 2 (branch A): probe leaves (metered), then submit certified subdivision.
            let step2 = env.step(UnitSignAction::ProbeLeaves {
                factor: vec![5, -16, 16],
                max_depth: 10,
                max_leaves: 64,
            });
            assert_eq!(step2.status, EpisodeStatus::Running);
            let leaves = match step2.verdict {
                Verdict::Inconclusive(ref summary) => summary.leaves.clone(),
                other => panic!("expected probe summary, got {other:?}"),
            };
            assert!(leaves.len() >= 2);

            let step3 = env.step(UnitSignAction::SubmitSubdivision {
                scale: 1,
                left_order: 0,
                right_order: 0,
                root: vec![1],
                factor: vec![5, -16, 16],
                leaves,
            });
            assert_eq!(step3.status, EpisodeStatus::Settled);
            let proof = step3.verdict.certified().expect("certified");
            assert_eq!(proof.task_id(), task.task_id());
            assert_eq!(proof.claim(), UnitSignClaim::Positive);

            // Further actions on a settled episode are refused cleanly with zero charge.
            let step4 = env.step(UnitSignAction::SubmitPointRefutation {
                numerator: 1,
                denominator: 2,
            });
            assert_eq!(
                step4.verdict,
                Verdict::Refused(UnitSignRefusalReason::EpisodeClosed)
            );
            assert_eq!(step4.step_usage, WorkUsage::ZERO);

            // Branch B settles directly via weighted SOS: 1 * p = 1^2 * (1 + 1 * 1 * (-2 + 4u)^2).
            let step_w = branch_weighted.step(UnitSignAction::SubmitWeighted {
                scale: 1,
                left_order: 0,
                right_order: 0,
                root: vec![1],
                offset: 1,
                terms: vec![UnitSquareTermInput {
                    multiplier: UnitMultiplier::One,
                    weight: 1,
                    square: vec![-2, 4],
                }],
            });
            assert_eq!(step_w.status, EpisodeStatus::Settled);
            assert_eq!(
                step_w.verdict.certified().unwrap().method(),
                UnitSignProofMethod::Weighted { term_count: 1 }
            );
            assert_eq!(step_w.counters.refused, 1);
            assert_eq!(step_w.counters.committed, 1);
        })
        .unwrap();
    }

    #[test]
    fn irrational_bracket_family_cannot_be_point_refuted_but_is_bracket_refuted() {
        run_on_worker_stack(|| {
            // p(u) = (2u^2 - 1)^2 = 1 - 4u^2 + 4u^4: strictly positive at every rational,
            // zero at u = 1/sqrt(2).
            let task = UnitSignTask::new(UnitSignClaim::Positive, vec![1, 0, -4, 0, 4]).unwrap();
            let mut env = UnitSignEnv::new(task.clone(), UnitSignEnvConfig::default());

            // Point refutation at 7/10 fails with NoViolation.
            let s1 = env.step(UnitSignAction::SubmitPointRefutation {
                numerator: 7,
                denominator: 10,
            });
            assert_eq!(
                s1.verdict,
                Verdict::Refused(UnitSignRefusalReason::PointRefutation(
                    UnitRefutationRefusal::NoViolation
                ))
            );
            assert_eq!(s1.status, EpisodeStatus::Running);

            // Algebraic divisor bracket refutation settles the episode.
            let s2 = env.step(UnitSignAction::SubmitBracketRefutation {
                scale: 1,
                divisor: vec![-1, 0, 2],
                cofactor: vec![-1, 0, 2],
                low: UnitPoint {
                    numerator: 0,
                    denominator: 1,
                },
                high: UnitPoint {
                    numerator: 1,
                    denominator: 1,
                },
            });
            assert_eq!(s2.status, EpisodeStatus::Settled);
            let refutation = s2.verdict.refuted().expect("refuted");
            assert_eq!(refutation.task_id(), task.task_id());
            assert_eq!(
                refutation.witness(),
                UnitSignRefutationWitness::Bracket {
                    low: UnitPoint {
                        numerator: 0,
                        denominator: 1,
                    },
                    high: UnitPoint {
                        numerator: 1,
                        denominator: 1,
                    },
                }
            );
        })
        .unwrap();
    }

    #[test]
    fn weighted_preflight_charges_before_packing_and_rejects_late_oversized_square() {
        run_on_worker_stack(|| {
            let task = UnitSignTask::new(UnitSignClaim::Positive, vec![1]).unwrap();

            // 1. Insufficient read budget refuses immediately before packing 256 squares.
            let mut env_zero_reads = UnitSignEnv::new(
                task.clone(),
                UnitSignEnvConfig {
                    budget: WorkBudget::new(0, 1000, 4),
                    allow_leaf_probe: false,
                },
            );
            let full_terms: Vec<UnitSquareTermInput> = (0..UNIT_SIGN_MAX_TERMS)
                .map(|_| UnitSquareTermInput {
                    multiplier: UnitMultiplier::One,
                    weight: 1,
                    square: vec![1; UNIT_SIGN_COEFFICIENTS],
                })
                .collect();
            let s1 = env_zero_reads.step_ref(&UnitSignAction::SubmitWeighted {
                scale: 1,
                left_order: 0,
                right_order: 0,
                root: vec![1],
                offset: 1,
                terms: full_terms,
            });
            assert!(matches!(
                s1.verdict,
                Verdict::Refused(UnitSignRefusalReason::Budget(BudgetExceeded {
                    resource: navier_core::WorkResource::ReadWords,
                    ..
                }))
            ));
            assert_eq!(s1.step_usage.read_words, 0);
            assert_eq!(s1.step_usage.actions, 1);

            // 2. Oversized late square fails preflight cleanly without charging read words.
            let mut env_late = UnitSignEnv::new(task, UnitSignEnvConfig::default());
            let mut terms = vec![
                UnitSquareTermInput {
                    multiplier: UnitMultiplier::One,
                    weight: 1,
                    square: vec![1; UNIT_SIGN_COEFFICIENTS],
                };
                4
            ];
            terms.push(UnitSquareTermInput {
                multiplier: UnitMultiplier::One,
                weight: 1,
                square: vec![1; UNIT_SIGN_COEFFICIENTS + 1],
            });
            let s2 = env_late.step_ref(&UnitSignAction::SubmitWeighted {
                scale: 1,
                left_order: 0,
                right_order: 0,
                root: vec![1],
                offset: 1,
                terms,
            });
            assert_eq!(
                s2.verdict,
                Verdict::Refused(UnitSignRefusalReason::InvalidInput(
                    "term square exceeds UNIT_SIGN_COEFFICIENTS"
                ))
            );
            assert_eq!(s2.step_usage.read_words, 0);
            assert_eq!(s2.step_usage.actions, 1);
        })
        .unwrap();
    }

    #[test]
    fn probe_leaves_compacts_output_capacity_to_actual_leaf_count() {
        run_on_worker_stack(|| {
            let task = UnitSignTask::new(UnitSignClaim::Positive, vec![1]).unwrap();
            let mut env = UnitSignEnv::new(task, UnitSignEnvConfig::default());
            let step = env.step(UnitSignAction::ProbeLeaves {
                factor: vec![1],
                max_depth: UNIT_SIGN_MAX_DEPTH,
                max_leaves: UNIT_SIGN_MAX_LEAVES,
            });
            let summary = step.verdict.inconclusive().expect("probe succeeded");
            assert_eq!(summary.leaves.len(), 1);
            assert_eq!(summary.leaves.capacity(), 1);
        })
        .unwrap();
    }

    #[test]
    fn probe_disabled_and_budget_truncation_are_strictly_enforced() {
        run_on_worker_stack(|| {
            let task = UnitSignTask::new(UnitSignClaim::Positive, vec![1, 0, 1]).unwrap();
            let mut env = UnitSignEnv::new(
                task,
                UnitSignEnvConfig {
                    budget: WorkBudget::new(100, 100, 2),
                    allow_leaf_probe: false,
                },
            );
            let s1 = env.step(UnitSignAction::ProbeLeaves {
                factor: vec![1, 0, 1],
                max_depth: 4,
                max_leaves: 8,
            });
            assert_eq!(
                s1.verdict,
                Verdict::Refused(UnitSignRefusalReason::ProbeDisabled)
            );
            assert_eq!(s1.status, EpisodeStatus::Running);
            assert_eq!(s1.remaining.actions, 1);

            // Second invalid attempt exhausts action budget -> Truncated.
            let s2 = env.step(UnitSignAction::SubmitPointRefutation {
                numerator: 1,
                denominator: 2,
            });
            assert_eq!(s2.status, EpisodeStatus::Truncated);
            assert_eq!(s2.remaining.actions, 0);

            // Further attempts return EpisodeClosed without extra charges.
            let s3 = env.step(UnitSignAction::SubmitPointRefutation {
                numerator: 0,
                denominator: 1,
            });
            assert_eq!(
                s3.verdict,
                Verdict::Refused(UnitSignRefusalReason::EpisodeClosed)
            );
            assert_eq!(s3.step_usage, WorkUsage::ZERO);
        })
        .unwrap();
    }

    #[test]
    fn mid_probe_round_budget_exhaustion_aborts_and_retains_charges() {
        run_on_worker_stack(|| {
            // (16u - 8)^2 + 1 = 65 - 256u + 256u^2 requires multiple bisections.
            let task = UnitSignTask::new(UnitSignClaim::Positive, vec![65, -256, 256]).unwrap();
            let mut env = UnitSignEnv::new(
                task,
                UnitSignEnvConfig {
                    budget: WorkBudget::new(1000, 2, 4),
                    allow_leaf_probe: true,
                },
            );
            let s1 = env.step(UnitSignAction::ProbeLeaves {
                factor: vec![65, -256, 256],
                max_depth: 12,
                max_leaves: 64,
            });
            assert!(matches!(
                s1.verdict,
                Verdict::Refused(UnitSignRefusalReason::Budget(BudgetExceeded {
                    resource: navier_core::WorkResource::Rounds,
                    ..
                }))
            ));
            assert_eq!(s1.step_usage.actions, 1);
            assert_eq!(s1.step_usage.rounds, 2);
            assert_eq!(s1.remaining.rounds, 0);
            assert_eq!(s1.counters.refused, 1);
            assert_eq!(s1.counters.committed, 0);
        })
        .unwrap();
    }

    #[test]
    fn generated_tasks_across_all_families_and_difficulties_are_independently_verified() {
        run_on_worker_stack(|| {
            let families = [
                (UnitSignTaskFamily::PositiveMargin, true),
                (UnitSignTaskFamily::NonnegativeGrazing, true),
                (UnitSignTaskFamily::FirstContactStrict, true),
                (UnitSignTaskFamily::RefutableRationalDip, false),
                (UnitSignTaskFamily::RefutableIrrationalBracket, false),
            ];
            for difficulty in [Difficulty::Easy, Difficulty::Medium, Difficulty::Hard] {
                for seed in 0u64..8 {
                    let g_any = generate_unit_sign_task(seed, difficulty);
                    assert_eq!(g_any, generate_unit_sign_task(seed, difficulty));

                    for (family, expected_truth) in families {
                        let (generated, witness) = generate_with_witness(seed, difficulty, family);
                        assert_eq!(generated.expected_truth, expected_truth);
                        assert!(generated.task.coeffs().len() <= UNIT_SIGN_COEFFICIENTS);

                        let mut env = UnitSignEnv::new(
                            generated.task.clone(),
                            UnitSignEnvConfig {
                                budget: WorkBudget::new(500_000, 65_536, 4),
                                allow_leaf_probe: true,
                            },
                        );

                        match witness {
                            UnitSignAction::ProbeLeaves {
                                factor,
                                max_depth,
                                max_leaves,
                            } => {
                                let probe = env.step(UnitSignAction::ProbeLeaves {
                                    factor: factor.clone(),
                                    max_depth,
                                    max_leaves,
                                });
                                let leaves = probe
                                    .verdict
                                    .inconclusive()
                                    .expect("positive factor leaf cover")
                                    .leaves
                                    .clone();
                                let cert = env.step(UnitSignAction::SubmitSubdivision {
                                    scale: 1,
                                    left_order: 0,
                                    right_order: 0,
                                    root: vec![1],
                                    factor,
                                    leaves,
                                });
                                assert_eq!(cert.status, EpisodeStatus::Settled);
                                assert!(cert.verdict.certified().is_some());
                            }
                            UnitSignAction::SubmitSubdivision {
                                scale,
                                left_order,
                                right_order,
                                root,
                                factor,
                                ..
                            } => {
                                let probe = env.step(UnitSignAction::ProbeLeaves {
                                    factor: factor.clone(),
                                    max_depth: 20,
                                    max_leaves: 512,
                                });
                                let leaves = probe
                                    .verdict
                                    .inconclusive()
                                    .expect("factor leaf cover")
                                    .leaves
                                    .clone();
                                let cert = env.step(UnitSignAction::SubmitSubdivision {
                                    scale,
                                    left_order,
                                    right_order,
                                    root,
                                    factor,
                                    leaves,
                                });
                                assert_eq!(cert.status, EpisodeStatus::Settled);
                                assert!(cert.verdict.certified().is_some());
                            }
                            refutation_action => {
                                let step = env.step(refutation_action);
                                assert_eq!(step.status, EpisodeStatus::Settled);
                                assert!(step.verdict.refuted().is_some());
                            }
                        }
                    }
                }
            }
        })
        .unwrap();
    }

    #[test]
    fn batch_verification_and_replay_are_deterministic_and_graded() {
        let grader = BinaryVerdictGrader::new(1.0, 0.2).unwrap();
        let t_pos = UnitSignTask::new(UnitSignClaim::Positive, vec![1, 1, 2]).unwrap();
        let t_neg = UnitSignTask::new(UnitSignClaim::Nonnegative, vec![1, -4, 3]).unwrap();

        let items = vec![
            UnitSignBatchItem {
                task: t_pos.clone(),
                action: UnitSignAction::SubmitSubdivision {
                    scale: 1,
                    left_order: 0,
                    right_order: 0,
                    root: vec![1],
                    factor: vec![1, 1, 2],
                    leaves: vec![DyadicLeaf { depth: 0, index: 0 }],
                },
                budget: DEFAULT_UNIT_SIGN_BUDGET,
                allow_leaf_probe: false,
            },
            UnitSignBatchItem {
                task: t_neg.clone(),
                action: UnitSignAction::SubmitPointRefutation {
                    numerator: 2,
                    denominator: 3,
                },
                budget: DEFAULT_UNIT_SIGN_BUDGET,
                allow_leaf_probe: false,
            },
            UnitSignBatchItem {
                task: t_pos.clone(),
                action: UnitSignAction::SubmitPointRefutation {
                    numerator: 1,
                    denominator: 2,
                },
                budget: DEFAULT_UNIT_SIGN_BUDGET,
                allow_leaf_probe: false,
            },
        ];

        let results = verify_unit_sign_batch(&items, 4).unwrap();
        assert_eq!(results.len(), 3);
        assert!(results[0].verdict.certified().is_some());
        assert!(results[1].verdict.refuted().is_some());
        assert!(results[2].verdict.refused().is_some());

        let g0 = grader.grade(
            &results[0].verdict,
            results[0].total_usage,
            DEFAULT_UNIT_SIGN_BUDGET,
        );
        let g1 = grader.grade(
            &results[1].verdict,
            results[1].total_usage,
            DEFAULT_UNIT_SIGN_BUDGET,
        );
        let g2 = grader.grade(
            &results[2].verdict,
            results[2].total_usage,
            DEFAULT_UNIT_SIGN_BUDGET,
        );
        assert!(g0.reward >= 0.5 && g1.reward >= 0.5 && g2.reward == 0.0);

        // Deterministic replay check.
        run_on_worker_stack(|| {
            let env = UnitSignEnv::new(t_pos.clone(), UnitSignEnvConfig::default());
            let replay = replay_episode(env, [items[0].action.clone()]);
            assert_eq!(replay.task_id, *t_pos.task_id());
            assert_eq!(replay.final_status, EpisodeStatus::Settled);
            assert_eq!(replay.total_usage, results[0].total_usage);
            assert_eq!(replay.step_verdicts[0], results[0].verdict);
        })
        .unwrap();
    }

    #[test]
    fn canonical_task_id_distinguishes_claim_and_coeffs() {
        let a = UnitSignTask::new(UnitSignClaim::Positive, vec![1, 2]).unwrap();
        let b = UnitSignTask::new(UnitSignClaim::Nonnegative, vec![1, 2]).unwrap();
        let c = UnitSignTask::new(UnitSignClaim::Positive, vec![1, 2, 0]).unwrap();
        assert_ne!(a.task_id(), b.task_id());
        assert_ne!(a.task_id(), c.task_id());
        assert!(matches!(
            UnitSignTask::new(UnitSignClaim::Positive, vec![1; UNIT_SIGN_COEFFICIENTS + 1]),
            Err(UnitSignTaskError::DegreeCap { .. })
        ));
        let _ = UnitSignStage::Scaled;
    }

    proptest! {
        #[test]
        fn task_id_framing_is_injective(
            c1 in 0u8..3,
            c2 in 0u8..3,
            p1 in prop::collection::vec(-1000i128..1000i128, 0..=8),
            p2 in prop::collection::vec(-1000i128..1000i128, 0..=8),
        ) {
            let to_claim = |v: u8| match v {
                0 => UnitSignClaim::Nonnegative,
                1 => UnitSignClaim::Positive,
                _ => UnitSignClaim::FirstContact,
            };
            let t1 = UnitSignTask::new(to_claim(c1), p1.clone()).unwrap();
            let t2 = UnitSignTask::new(to_claim(c2), p2.clone()).unwrap();
            prop_assert_eq!(t1.task_id() == t2.task_id(), c1 == c2 && p1 == p2);
        }
    }
}
