//! Floating-point anchored Hall midpoint branch certification (`BranchVerifier` bridge).

use std::{
    num::{NonZeroU32, NonZeroU64, NonZeroU128},
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

use crate::signed_current_replay::native_ct::helicity::branch::{
    AttachedPointReceipt, BranchError, BranchScale, BranchSubject, BranchVerifier, CenterId,
    MarginPolicy, PointAttachmentEvidence, PointWorkEvidence, QuadraticSlabEvidence,
    ReadoutInterval, SlabReceipt, SubjectId,
};

use super::super::{
    HallCtBudget, HallCtControl, HallCtError, HallCtLimits, HallCtModel, HallCtStage, HallCtState,
    HallCtWorkspace,
    arith::{ScaledPairErr, ScaledVal, midpoint_exact},
    operator::{
        EmfScratch, evaluate_hall_emf_num, forward_curl_exact, max_divergence, model_volume_exact,
    },
};
use super::{
    CertifyError,
    scaled_bounds::{
        alloc_buf, ceil_scaled_u64, ceil_scaled_u128, decompose_positive_f64_exact,
        endpoint_reconstruction_l2_mismatch_up, exact_bigint_direct_readout,
        exact_f64_equals_ratio, fill_scaled_field, hall_emf_bilinear_bound_up, isqrt_ceil_u64,
        max_abs_scaled_val, max_diff_abs_up, one_minus_down, residual_norm_up, scaled_to_f64_up,
        u64_to_scaled_down, u64_to_scaled_pair, u64_to_scaled_up, u128_to_scaled_up,
        validate_field,
    },
};

static NEXT_SUBJECT_ID: AtomicU64 = AtomicU64::new(1);
static NEXT_CENTER_ID: AtomicU64 = AtomicU64::new(1);

fn next_subject_id() -> SubjectId {
    SubjectId(NEXT_SUBJECT_ID.fetch_add(1, Ordering::Relaxed))
}

fn next_center_id() -> CenterId {
    CenterId(NEXT_CENTER_ID.fetch_add(1, Ordering::Relaxed))
}

/// Configuration for push-button anchored branch certification of a pure Hall midpoint step.
#[derive(Clone, Copy, Debug)]
pub struct BranchCertifyConfig {
    /// Positive numerator of the physical step size `h = step_ticks / step_den`.
    pub step_ticks: NonZeroU64,
    /// Positive denominator of the physical step size `h = step_ticks / step_den`.
    pub step_den: NonZeroU64,
    /// Number of uniform continuation slabs subdividing `[0, h]`.
    pub slabs: NonZeroU32,
    /// Coordinate scale denominator converting chart infinity norms to integers.
    pub coord_den: NonZeroU64,
    /// Contraction scale denominator converting `Z_0` and `Z_1 * rho` to integers.
    pub contraction_den: NonZeroU64,
    /// Margin policy (`Strict` or `Closed`) enforced by [`BranchVerifier`].
    pub policy: MarginPolicy,
    /// Solver limits used to compute intermediate slab centers when `slabs > 1`.
    pub solver_limits: HallCtLimits,
}

impl BranchCertifyConfig {
    /// Build a strict certification configuration for an exact rational step `step_ticks / step_den`.
    pub fn strict_rational(
        step_ticks: NonZeroU64,
        step_den: NonZeroU64,
        slabs: NonZeroU32,
        solver_limits: HallCtLimits,
    ) -> Self {
        Self {
            step_ticks,
            step_den,
            slabs,
            coord_den: NonZeroU64::new(1_000_000_000_000).expect("nonzero"),
            contraction_den: NonZeroU64::new(1_000_000_000).expect("nonzero"),
            policy: MarginPolicy::Strict,
            solver_limits,
        }
    }

    /// Build a strict certification configuration whose rational `step_ticks / step_den`
    /// equals the exact binary64 value of `timestep` without rounding.
    ///
    /// Fails with [`CertifyError::TimestepMismatch`] if `timestep` is non-finite,
    /// non-positive, or its exact dyadic rational representation exceeds `u64 / NonZeroU64`.
    pub fn from_exact_f64(
        timestep: f64,
        slabs: NonZeroU32,
        solver_limits: HallCtLimits,
    ) -> Result<Self, CertifyError> {
        let (odd_sig, exp) =
            decompose_positive_f64_exact(timestep).ok_or(CertifyError::TimestepMismatch)?;
        let (num, den) = if exp >= 0 {
            let shift = u32::try_from(exp).map_err(|_| CertifyError::TimestepMismatch)?;
            if shift >= 64 || odd_sig > (u64::MAX >> shift) {
                return Err(CertifyError::TimestepMismatch);
            }
            let num = NonZeroU64::new(odd_sig << shift).ok_or(CertifyError::TimestepMismatch)?;
            (num, NonZeroU64::new(1).expect("nonzero"))
        } else {
            let shift = u32::try_from(-exp).map_err(|_| CertifyError::TimestepMismatch)?;
            if shift >= 64 {
                return Err(CertifyError::TimestepMismatch);
            }
            let num = NonZeroU64::new(odd_sig).ok_or(CertifyError::TimestepMismatch)?;
            let den = NonZeroU64::new(1_u64 << shift).expect("nonzero");
            (num, den)
        };
        Ok(Self::strict_rational(num, den, slabs, solver_limits))
    }
}

/// Live committed unforced pure-Hall step inputs bound into a conditional [`BranchCertification`].
///
/// Derives the model, committed pre-step flux `b_0`, installed endpoint flux `b_1`,
/// committed binary64 timestep `dt`, and unforced-control flag directly from `live_state`,
/// preventing unforced certification of a forced commit or an uncommitted step.
#[derive(Clone, Copy, Debug)]
pub struct LiveBranchStep<'a> {
    /// Live `HallCtState` immediately after committing the step to certify.
    pub live_state: &'a HallCtState,
    /// Midpoint face-flux field `m_cert` attached at the terminal tick (for example from
    /// [`HallCtWorkspace::midpoint_flux`]).
    pub solved_midpoint: &'a [[f64; 3]],
}

/// Conditional producer-level branch continuation and endpoint field-error certificate
/// produced by [`certify_midpoint_branch`].
///
/// All fields (including the underlying Tier-1 [`BranchVerifier`]) are private and exposed
/// only via read-only accessors and certificate-bound readout methods so callers cannot mutate
/// bound subject parameters/fields or inject an [`AttachedPointReceipt`] minted by a separate
/// verifier with matching integer labels. The scalar inequalities and slab linkage in
/// [`Self::final_slab`] and (when attached) [`Self::attached_point`] are checked by the
/// Tier-1 fixed-width [`BranchVerifier`] conditional on the producer's physical anchor,
/// within-slab center-curve continuity, chart lift, slab, and (when attached)
/// point-attachment premises. [`Self::total_endpoint_error_num`] and
/// [`Self::physical_endpoint_l2_error`] include both the certified base endpoint error
/// (`attached_point.point_physical_error()` when attached, or
/// `final_slab.endpoint_physical_error` on slab fallback) and the outward-encoded `l2`
/// reconstruction mismatch `||installed_endpoint - (2 * certified_midpoint - initial_flux)||_2`.
#[derive(Clone, Debug)]
pub struct BranchCertification {
    verifier: BranchVerifier,
    policy: MarginPolicy,
    final_slab: SlabReceipt,
    attached_point: Option<AttachedPointReceipt>,
    model: Arc<HallCtModel>,
    timestep: f64,
    subject_id: SubjectId,
    initial_center: CenterId,
    midpoint_center: CenterId,
    endpoint_center: CenterId,
    initial_flux: Vec<[f64; 3]>,
    certified_midpoint: Vec<[f64; 3]>,
    installed_endpoint: Vec<[f64; 3]>,
    endpoint_mismatch_num: u128,
    total_endpoint_error_num: u128,
    physical_endpoint_l2_error: f64,
}

fn committed_midpoint_at(b0: [f64; 3], b1: [f64; 3]) -> Result<[f64; 3], HallCtError> {
    Ok([
        midpoint_exact(b0[0], b1[0]).to_f64_checked(HallCtStage::Solver)?,
        midpoint_exact(b0[1], b1[1]).to_f64_checked(HallCtStage::Solver)?,
        midpoint_exact(b0[2], b1[2]).to_f64_checked(HallCtStage::Solver)?,
    ])
}

fn fields_equal(a: &[[f64; 3]], b: &[[f64; 3]]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b.iter())
            .all(|(x, y)| x[0] == y[0] && x[1] == y[1] && x[2] == y[2])
}

impl BranchCertification {
    /// Full physical subject declaration bound to the sealed Tier-1 [`BranchVerifier`].
    pub const fn subject_declaration(&self) -> BranchSubject {
        self.verifier.subject_declaration()
    }
    /// Exact integer scales bound to the sealed Tier-1 [`BranchVerifier`].
    pub const fn scale(&self) -> BranchScale {
        self.verifier.scale()
    }
    /// Margin policy (`Strict` or `Closed`) enforced by the sealed Tier-1 [`BranchVerifier`].
    pub const fn policy(&self) -> MarginPolicy {
        self.policy
    }
    /// Certified terminal frontier tick reached by [`Self::final_slab`].
    pub const fn frontier_tick(&self) -> u64 {
        self.verifier.frontier_tick()
    }
    /// Non-reused opaque `CenterId` installed at the final slab frontier.
    pub const fn frontier_center(&self) -> CenterId {
        self.verifier.frontier_center()
    }
    /// Uniqueness tube radius installed at the final slab frontier in `coord_den` units.
    pub const fn frontier_radius(&self) -> u128 {
        self.verifier.frontier_radius()
    }
    /// Number of continuation slabs verified in this branch chain.
    pub const fn slab_count(&self) -> u64 {
        self.final_slab.slab_count
    }
    /// Receipt for the final continuation slab reaching `h`.
    pub const fn final_slab(&self) -> SlabReceipt {
        self.final_slab
    }
    /// High-precision pointwise enclosure centered at `solved_midpoint` when point
    /// attachment succeeded, or `None` when the certificate fell back to [`Self::final_slab`].
    pub const fn attached_point(&self) -> Option<AttachedPointReceipt> {
        self.attached_point
    }
    /// Conditionally enclose the signed guide work `2 h <E_k(m_*), g>` at the exact anchored
    /// branch root `m_*` (and exact branch endpoint `b_1^* = 2 m_* - b_0`) around
    /// [`Self::certified_midpoint`] using exclusively this certificate's own sealed
    /// [`Self::attached_point`] (when attached) or [`Self::final_slab`] frontier (on fallback).
    ///
    /// **Trust boundary:** This method verifies subject, scale, and center label binding
    /// (`work.point_center == self.midpoint_center()`) and performs outward interval arithmetic
    /// using only this certificate's sealed coordinate error (preventing substitution of an
    /// [`AttachedPointReceipt`] minted by a separate verifier). Physical validity of the
    /// returned signed guide-work interval is conditional on caller-supplied trusted
    /// [`PointWorkEvidence`] (`work_center`, `slope_bound`, and `quad_bound`) independently
    /// established for the step's constant guide flux `g` (mean face flux of
    /// [`Self::initial_flux`]) at [`Self::certified_midpoint`]. Interpreting that signed
    /// guide-work interval as a periodic fluctuation helicity increment to the exact branch
    /// endpoint `b_1^*` additionally requires exact zero discrete divergence of
    /// [`Self::initial_flux`] (see [`Self::is_exactly_divergence_free`]); bounding the helicity
    /// change of [`Self::installed_endpoint`] requires separate helicity error propagation from
    /// [`Self::endpoint_mismatch_num`] / [`Self::total_endpoint_error_num`].
    pub fn enclose_midpoint_readout(
        &self,
        work: PointWorkEvidence,
    ) -> Result<ReadoutInterval, CertifyError> {
        match self.attached_point {
            Some(ref attached) => {
                match self.verifier.enclose_attached_point_readout(attached, work) {
                    Ok(interval) => Ok(interval),
                    // `BranchVerifier` checks all subject/scale/policy/center/zero-Hall bindings
                    // before `outward_direct_readout`, so `ArithmeticLimit` here means intermediate
                    // `step_den * coord_den^2` exceeded `i128`; compute the exact outward enclosure
                    // in arbitrary-precision integers.
                    Err(BranchError::ArithmeticLimit) => Ok(exact_bigint_direct_readout(
                        work.work_center,
                        work.slope_bound,
                        work.quad_bound,
                        attached.point_coord_error(),
                        self.verifier.scale().coord_den.get(),
                        attached.tick(),
                        self.verifier.scale().step_den.get(),
                    )?),
                    Err(err) => Err(err.into()),
                }
            }
            None => self.enclose_frontier_readout(work),
        }
    }
    /// Conditionally enclose the signed guide work `2 h <E_k(m_*), g>` at the exact anchored
    /// branch root `m_*` (and exact branch endpoint `b_1^* = 2 m_* - b_0`) around the final slab
    /// frontier ([`Self::frontier_center`]) using the sealed frontier coordinate error.
    ///
    /// **Trust boundary:** Conditional on caller-supplied trusted [`PointWorkEvidence`]
    /// independently established for the step's constant guide flux `g` (mean face flux of
    /// [`Self::initial_flux`]) evaluated at the exact binary64 frontier field returned by
    /// [`Self::frontier_midpoint`] / [`Self::write_frontier_midpoint`] (the componentwise `f64`
    /// rounding of the exact endpoint average `(b_0 + b_1) / 2`, NOT the unrounded real average
    /// and potentially distinct from [`Self::certified_midpoint`] whenever point attachment
    /// succeeded at a different `solved_midpoint`). Interpreting the signed guide-work interval
    /// as a periodic fluctuation helicity increment to the exact branch endpoint `b_1^*`
    /// additionally requires exact zero discrete divergence of [`Self::initial_flux`] (see
    /// [`Self::is_exactly_divergence_free`]); bounding the helicity change of
    /// [`Self::installed_endpoint`] requires separate helicity error propagation from
    /// [`Self::endpoint_mismatch_num`] / [`Self::total_endpoint_error_num`].
    pub fn enclose_frontier_readout(
        &self,
        work: PointWorkEvidence,
    ) -> Result<ReadoutInterval, CertifyError> {
        match self.verifier.enclose_frontier_readout(work) {
            Ok(interval) => Ok(interval),
            Err(BranchError::ArithmeticLimit) => Ok(exact_bigint_direct_readout(
                work.work_center,
                work.slope_bound,
                work.quad_bound,
                self.final_slab.midpoint_coord_error,
                self.verifier.scale().coord_den.get(),
                self.verifier.frontier_tick(),
                self.verifier.scale().step_den.get(),
            )?),
            Err(err) => Err(err.into()),
        }
    }
    /// Write the final slab frontier midpoint field named by [`Self::frontier_center`] into `out`
    /// without allocating.
    ///
    /// Each component is the binary64 (`f64`) rounding of the exact endpoint average
    /// `(b_0 + b_1) / 2` (matching the producer's final-slab center bit-for-bit, including
    /// tie-to-even rounding on adjacent floats such as `1.0` and `1.0_f64.next_up()`). Callers
    /// invoking [`Self::enclose_frontier_readout`] must evaluate [`PointWorkEvidence`] at this
    /// rounded binary64 field rather than at the unrounded real average.
    pub fn write_frontier_midpoint(&self, out: &mut [[f64; 3]]) -> Result<(), CertifyError> {
        let sites = self.initial_flux.len();
        if out.len() != sites {
            return Err(CertifyError::FieldShape {
                expected: sites,
                actual: out.len(),
            });
        }
        for ((dst, &b0), &b1) in out
            .iter_mut()
            .zip(self.initial_flux.iter())
            .zip(self.installed_endpoint.iter())
        {
            *dst = committed_midpoint_at(b0, b1)?;
        }
        Ok(())
    }
    /// Reconstruct and return the final slab frontier midpoint field named by
    /// [`Self::frontier_center`] (the componentwise binary64 rounding of `(b_0 + b_1) / 2`;
    /// see [`Self::write_frontier_midpoint`]).
    pub fn frontier_midpoint(&self) -> Result<Vec<[f64; 3]>, CertifyError> {
        let mut out = alloc_buf(self.initial_flux.len(), [0.0; 3])?;
        self.write_frontier_midpoint(&mut out)?;
        Ok(out)
    }
    /// Return `true` iff `candidate` equals the binary64-rounded final slab frontier midpoint
    /// field named by [`Self::frontier_center`] on every face.
    pub fn matches_frontier_midpoint(&self, candidate: &[[f64; 3]]) -> bool {
        if candidate.len() != self.initial_flux.len() {
            return false;
        }
        self.initial_flux
            .iter()
            .zip(self.installed_endpoint.iter())
            .zip(candidate.iter())
            .all(|((&b0, &b1), &c)| {
                committed_midpoint_at(b0, b1)
                    .is_ok_and(|m| m[0] == c[0] && m[1] == c[1] && m[2] == c[2])
            })
    }
    /// Immutable physical Hall-CT model (geometry, spacing, per-cell Hall coefficient field,
    /// and zero resistivity) bound to this certificate.
    pub const fn model(&self) -> &Arc<HallCtModel> {
        &self.model
    }
    /// Bound grid extents `[nx, ny, nz]`.
    pub fn extents(&self) -> [usize; 3] {
        self.model.extents()
    }
    /// Bound cell lengths `[hx, hy, hz]`.
    pub fn spacing(&self) -> [f64; 3] {
        self.model.spacing()
    }
    /// Bound per-cell Hall coefficient field `k_c`.
    pub fn hall_coefficient(&self) -> &[f64] {
        self.model.hall_coefficient()
    }
    /// Bound binary64 timestep verified strictly equal to `step_ticks / step_den`.
    pub const fn timestep(&self) -> f64 {
        self.timestep
    }
    /// Non-reused opaque `SubjectId` minted for this certified branch chain.
    pub const fn subject_id(&self) -> SubjectId {
        self.subject_id
    }
    /// Non-reused opaque `CenterId` minted for the anchored pre-step field `b_0`.
    pub const fn initial_center(&self) -> CenterId {
        self.initial_center
    }
    /// Non-reused opaque `CenterId` paired with [`Self::certified_midpoint`]:
    /// `attached_point.point_center()` when attached, or `verifier.frontier_center()` on fallback.
    pub const fn midpoint_center(&self) -> CenterId {
        self.midpoint_center
    }
    /// Non-reused opaque `CenterId` label for the installed endpoint; use
    /// [`Self::installed_endpoint`] or [`Self::matches_endpoint`] for exact field verification.
    pub const fn endpoint_center(&self) -> CenterId {
        self.endpoint_center
    }
    /// Exact immutable pre-step initial face-flux field `b_0` bound to this certificate.
    pub fn initial_flux(&self) -> &[[f64; 3]] {
        &self.initial_flux
    }
    /// Exact immutable midpoint face-flux field `m_cert` named by [`Self::midpoint_center`]
    /// (`solved_midpoint` when attached, or the final slab's own center on slab fallback).
    pub fn certified_midpoint(&self) -> &[[f64; 3]] {
        &self.certified_midpoint
    }
    /// Exact immutable installed endpoint face-flux field `b_1` bound to this certificate.
    pub fn installed_endpoint(&self) -> &[[f64; 3]] {
        &self.installed_endpoint
    }
    /// Return `true` iff `candidate` has identical extents, spacing, resistivity, and exact
    /// per-cell Hall coefficient field as the bound model.
    pub fn matches_model(&self, candidate: &HallCtModel) -> bool {
        self.model.extents() == candidate.extents()
            && self.model.spacing() == candidate.spacing()
            && self.model.resistivity() == candidate.resistivity()
            && self.model.hall_coefficient().len() == candidate.hall_coefficient().len()
            && self
                .model
                .hall_coefficient()
                .iter()
                .zip(candidate.hall_coefficient().iter())
                .all(|(&a, &b)| a == b)
    }
    /// Return `true` iff `candidate` equals the bound initial face-flux field `b_0` exactly.
    pub fn matches_initial_flux(&self, candidate: &[[f64; 3]]) -> bool {
        fields_equal(&self.initial_flux, candidate)
    }
    /// Return `true` iff `candidate` equals the bound midpoint face-flux field `m_cert` exactly.
    pub fn matches_certified_midpoint(&self, candidate: &[[f64; 3]]) -> bool {
        fields_equal(&self.certified_midpoint, candidate)
    }
    /// Return `true` iff `candidate` equals the bound installed endpoint field `b_1` exactly
    /// (by finite numeric value on every face, treating `-0.0` and `+0.0` as equal).
    pub fn matches_endpoint(&self, candidate: &[[f64; 3]]) -> bool {
        fields_equal(&self.installed_endpoint, candidate)
    }
    /// Certified base endpoint error in `coord_den` units before adding reconstruction mismatch:
    /// `attached_point.point_physical_error()` when attached, or
    /// `final_slab.endpoint_physical_error` on slab fallback.
    pub const fn base_endpoint_error_num(&self) -> u128 {
        match self.attached_point {
            Some(point) => point.point_physical_error(),
            None => self.final_slab.endpoint_physical_error,
        }
    }
    /// Return `true` iff the bound initial flux field [`Self::initial_flux`] has exact zero
    /// discrete cell divergence (`max_divergence == 0.0`).
    ///
    /// Exact zero discrete divergence is a required premise for interpreting the signed guide-work
    /// intervals from [`Self::enclose_midpoint_readout`] and [`Self::enclose_frontier_readout`]
    /// as periodic fluctuation helicity increments.
    pub fn is_exactly_divergence_free(&self) -> Result<bool, CertifyError> {
        Ok(max_divergence(&self.model, &self.initial_flux)? == 0.0)
    }
    /// Outward upper bound on `ceil(||b_1 - (2 m_cert - b_0)||_2 * coord_den)` in `coord_den`
    /// integer units (computed from the outward-rounded Euclidean `l2` mismatch norm).
    pub const fn endpoint_mismatch_num(&self) -> u128 {
        self.endpoint_mismatch_num
    }
    /// Checked sum `base_endpoint_error_num() + endpoint_mismatch_num()` in `coord_den` units.
    pub const fn total_endpoint_error_num(&self) -> u128 {
        self.total_endpoint_error_num
    }
    /// Outward-rounded physical Euclidean `l2` endpoint error bound for `installed_endpoint` in Wb.
    pub const fn physical_endpoint_l2_error(&self) -> f64 {
        self.physical_endpoint_l2_error
    }
}

struct MidpointRestoreGuard<'a> {
    workspace: &'a mut HallCtWorkspace,
    saved: Option<(bool, Vec<[ScaledPairErr; 3]>)>,
}

impl<'a> MidpointRestoreGuard<'a> {
    /// Borrow `workspace` directly when no intermediate `prepare` calls will touch `midpoint`.
    fn borrow_only(workspace: &'a mut HallCtWorkspace) -> Self {
        Self {
            workspace,
            saved: None,
        }
    }

    /// Preserve `workspace`'s cached midpoint via an O(1) buffer swap with `spare`.
    fn install(workspace: &'a mut HallCtWorkspace, mut spare: Vec<[ScaledPairErr; 3]>) -> Self {
        let mut saved_valid = false;
        workspace.swap_midpoint(&mut saved_valid, &mut spare);
        Self {
            workspace,
            saved: Some((saved_valid, spare)),
        }
    }
}

impl Drop for MidpointRestoreGuard<'_> {
    fn drop(&mut self) {
        if let Some((ref mut saved_valid, ref mut saved_midpoint)) = self.saved {
            self.workspace.swap_midpoint(saved_valid, saved_midpoint);
        }
    }
}

/// Synthesize and verify a conditional anchored Hall midpoint branch certificate for a live
/// committed unforced pure-Hall step on `step.live_state`.
///
/// Checks cancellation on entry before allocating or billing work, polls cancellation across
/// slab and frontier phases and immediately before returning, bills all mesh scans through
/// `budget`, preserves `workspace.midpoint_flux()` via an `O(1)` buffer swap on every return
/// path, derives model, pre-step flux `b_0`, installed endpoint `b_1`, unforced-control flag,
/// and committed timestep directly from `step.live_state`, verifies exact mathematical equality
/// with `config.step_ticks / config.step_den`, verifies every slab and frontier enclosure
/// through [`BranchVerifier`] using non-reused opaque IDs, and adds the outward-encoded `l2`
/// reconstruction mismatch `||b_1 - (2 * m_cert - b_0)||_2` in `coord_den` units.
pub fn certify_midpoint_branch(
    step: LiveBranchStep<'_>,
    config: BranchCertifyConfig,
    workspace: &mut HallCtWorkspace,
    budget: &mut HallCtBudget,
) -> Result<BranchCertification, CertifyError> {
    budget.check_cancellation()?;

    let live = step.live_state;
    let model = live.model();
    if model.resistivity() != 0.0 {
        return Err(CertifyError::NonzeroResistivity);
    }
    let Some(live_dt) = live.last_step_duration() else {
        return Err(CertifyError::UncommittedStep);
    };
    let Some(initial_flux) = live.previous_flux() else {
        return Err(CertifyError::UncommittedStep);
    };
    if !live.last_step_unforced() {
        return Err(CertifyError::NonzeroExternalEmf);
    }
    if workspace.extents() != model.extents() {
        return Err(CertifyError::Solver(HallCtError::ModelMismatch {
            expected: model.extents(),
            actual: workspace.extents(),
        }));
    }
    if !exact_f64_equals_ratio(live_dt, config.step_ticks.get(), config.step_den.get()) {
        return Err(CertifyError::TimestepMismatch);
    }

    let sites = model.site_count();
    let installed_endpoint = live.flux();
    let site_cost = u64::try_from(sites).map_err(|_| CertifyError::QuantizationOverflow)?;
    let charge_passes = |budget: &mut HallCtBudget, passes: u64| -> Result<(), CertifyError> {
        let cost = site_cost
            .checked_mul(passes)
            .ok_or(CertifyError::QuantizationOverflow)?;
        budget.charge(cost)?;
        Ok(())
    };

    // O(1) length check before charging or scanning `solved_midpoint`.
    if step.solved_midpoint.len() != sites {
        return Err(CertifyError::FieldShape {
            expected: sites,
            actual: step.solved_midpoint.len(),
        });
    }

    let k_slabs = u64::from(config.slabs.get());
    let total_step_den = config
        .step_den
        .get()
        .checked_mul(k_slabs)
        .and_then(NonZeroU64::new)
        .ok_or(CertifyError::QuantizationOverflow)?;
    let tick_per_slab = config.step_ticks.get();
    let total_ticks = tick_per_slab
        .checked_mul(k_slabs)
        .ok_or(CertifyError::QuantizationOverflow)?;

    // Bill `solved_midpoint` finiteness validation (1 pass) before scanning any mesh elements.
    // `initial_flux` and `installed_endpoint` are already validated inside `HallCtState`.
    charge_passes(budget, 1)?;
    validate_field(step.solved_midpoint, sites)?;

    let coord_den_u64 = config.coord_den.get();
    let contraction_den_u64 = config.contraction_den.get();
    let coord_den_f64 = coord_den_u64 as f64;
    let total_den_pair = u64_to_scaled_pair(total_step_den.get());
    let total_den_down = u64_to_scaled_down(total_step_den.get());
    let coord_den_down = u64_to_scaled_down(coord_den_u64);

    // Metric lift ||v||_2 <= sqrt(3 * sites) * ||v||_inf for the identity chart P = I.
    let lift_arg = u64::try_from(sites)
        .ok()
        .and_then(|s| s.checked_mul(3))
        .ok_or(CertifyError::QuantizationOverflow)?;
    let lift_num =
        NonZeroU64::new(isqrt_ceil_u64(lift_arg)).ok_or(CertifyError::QuantizationOverflow)?;
    let lift_den = NonZeroU64::new(1).expect("nonzero");

    let scale = BranchScale {
        step_den: total_step_den,
        coord_den: config.coord_den,
        contraction_den: config.contraction_den,
        lift_num,
        lift_den,
    };

    // Mint non-reused opaque identities so distinct verifiers cannot cross-admit receipts.
    let subject_id = next_subject_id();
    let hall_coeff_sup = if model.hall_coeff_sup() == 0.0 {
        0
    } else {
        ceil_scaled_u128(ScaledVal::from_f64(model.hall_coeff_sup()), coord_den_u64)?
    };
    let subject = BranchSubject {
        id: subject_id,
        hall_coeff_sup,
    };

    let anchor_center = next_center_id();
    let anchor_radius = NonZeroU128::new(1).expect("nonzero");
    let mut verifier = BranchVerifier::anchor(
        subject,
        scale,
        config.policy,
        anchor_center,
        0,
        anchor_radius,
    )?;

    // Bill setup: 2 [f64; 3] center buffers (which become retained certificate fields) +
    // prev_center_vec copy (1) + initial norm (1) = 4, plus when slabs > 1:
    // initial_flux divergence scan (1) + O(1)-swap midpoint backup buffer (1).
    // All 7 compensated ScaledPairErr operator buffers are reused from `workspace` directly.
    let multi_slab = config.slabs.get() > 1;
    let hall_emf_passes: u64 = if model.hall_coeff_sup() == 0.0 { 2 } else { 5 };
    charge_passes(budget, 4 + 2 * u64::from(multi_slab))?;

    let initial_div = if multi_slab {
        let div_lim = config.solver_limits.divergence;
        if !div_lim.is_finite() || div_lim < 0.0 {
            return Err(CertifyError::Solver(HallCtError::InvalidLimits));
        }
        let d = max_divergence(model, initial_flux)?;
        if d > div_lim {
            return Err(CertifyError::Solver(HallCtError::DivergenceExceeded {
                actual: d,
                limit: div_lim,
            }));
        }
        d
    } else {
        0.0
    };

    // Preserve caller's cached workspace midpoint via O(1) swap when multi-slab solves run;
    // single-slab certification never modifies `workspace.midpoint`.
    let ws_guard = if multi_slab {
        let spare = alloc_buf(sites, [ScaledPairErr::ZERO; 3])?;
        MidpointRestoreGuard::install(workspace, spare)
    } else {
        MidpointRestoreGuard::borrow_only(workspace)
    };

    // Outward-rounded bilinear operator norm bound C_E and exact volume squared V^2.
    let c_e_up = hall_emf_bilinear_bound_up(model);
    let v_ex = model_volume_exact(model);
    let v2_ex = v_ex.mul_exact(v_ex);

    let mut prev_center_vec = alloc_buf(sites, [0.0; 3])?;
    prev_center_vec.copy_from_slice(initial_flux);
    let mut prev_norm_sv = max_abs_scaled_val(&prev_center_vec);
    let mut prev_r_end_up = ScaledVal::ZERO;
    let mut center_vec = alloc_buf(sites, [0.0; 3])?;
    let mut prev_center_id = anchor_center;
    let mut prev_endpoint_err_f64 = 0.0_f64;

    let mut final_slab = None;

    for slab_idx in 0..config.slabs.get() {
        let start_tick = u64::from(slab_idx) * tick_per_slab;
        let end_tick = u64::from(slab_idx + 1) * tick_per_slab;
        let h_end_f64 = (end_tick as f64) / (total_step_den.get() as f64);
        let is_final_slab = slab_idx + 1 == config.slabs.get();

        // Build the right endpoint `center_vec` of the continuous piecewise-linear center curve
        // `c(s) = (1 - s) prev_center_vec + s center_vec` over `[h_start, h_end]`. The final slab
        // always ends at the committed live midpoint `0.5 * (b_0 + b_1)`.
        let center_id = if is_final_slab {
            charge_passes(budget, 1)?;
            for ((dst, &b0), &b1) in center_vec
                .iter_mut()
                .zip(initial_flux.iter())
                .zip(installed_endpoint.iter())
            {
                *dst = committed_midpoint_at(b0, b1)?;
            }
            next_center_id()
        } else if h_end_f64 > 0.0 && h_end_f64.is_finite() {
            // Bill init_copy alloc (1) + copy (1) + state previous_flux alloc (1) before prepare,
            // then midpoint export (1) after commit.
            charge_passes(budget, 3)?;
            let mut init_copy = alloc_buf(sites, [0.0; 3])?;
            init_copy.copy_from_slice(initial_flux);
            let mut state =
                HallCtState::from_validated(Arc::clone(model), init_copy, 0.0, 0, initial_div)
                    .map_err(|_| CertifyError::Allocation)?;
            let prepared = state.prepare(
                h_end_f64,
                HallCtControl::default(),
                config.solver_limits,
                ws_guard.workspace,
                budget,
            )?;
            // Final cancellation poll immediately before committing intermediate candidate.
            budget.check_cancellation()?;
            let _ = prepared.commit();
            charge_passes(budget, 1)?;
            let wrote = ws_guard.workspace.write_midpoint_flux(&mut center_vec)?;
            debug_assert!(wrote);
            next_center_id()
        } else {
            charge_passes(budget, 1)?;
            center_vec.copy_from_slice(initial_flux);
            next_center_id()
        };

        // Charge slab scale-fill (1) + Hall EMF (2 or 5) + curl (1) + end residual (1)
        // + right-endpoint norm (1) + curve chord norm (1).
        charge_passes(budget, 5 + hall_emf_passes)?;

        // Evaluate V^2 * curl(E_Hall(b)) reusing `workspace`'s compensated scratch buffers.
        let r_end_up = {
            let scratch = ws_guard.workspace.certify_scratch_mut();
            fill_scaled_field(&center_vec, scratch.center_scaled);
            let mut emf_scratch = EmfScratch {
                current: scratch.current,
                face_gather: scratch.face_gather,
                pairing: scratch.pairing,
                cell_emf: scratch.cell_emf,
                edge_emf: scratch.edge_emf,
            };
            evaluate_hall_emf_num(model, scratch.center_scaled, &mut emf_scratch);
            forward_curl_exact(model, scratch.edge_emf, scratch.curl_emf);
            residual_norm_up(
                initial_flux,
                scratch.center_scaled,
                scratch.curl_emf,
                end_tick,
                total_den_pair,
                v2_ex,
            )
        };
        let b_norm_sv = max_abs_scaled_val(&center_vec);
        let diff_norm_up = max_diff_abs_up(&center_vec, &prev_center_vec);

        // Along c(s) = (1 - s) a + s b, t(s) = h_start + s * dh (s in [0, 1]), the linear part
        // of F_{t(s)}(c(s)) is affine in s while the nonlinear cubic deviation from linear
        // endpoint interpolation satisfies:
        //   ||g(s) - ((1 - s) g(0) + s g(1))||_inf
        //     <= C_E ||d||_inf (((h_end + dh) / 2) ||d||_inf + dh ||a||_inf),  d = b - a.
        let h_end_up = u64_to_scaled_up(end_tick).div_abs_up(total_den_down);
        let dh_up = u64_to_scaled_up(end_tick - start_tick).div_abs_up(total_den_down);
        let quad_coeff_up = h_end_up.add_abs_up(dh_up).scale_exp(-1);
        let curve_slack_up = c_e_up.mul_abs_up(diff_norm_up).mul_abs_up(
            quad_coeff_up
                .mul_abs_up(diff_norm_up)
                .add_abs_up(dh_up.mul_abs_up(prev_norm_sv)),
        );
        let beta_up = prev_r_end_up.max_abs(r_end_up).add_abs_up(curve_slack_up);

        // Uniform derivative bound along c(s): ||c(s)||_inf <= max(||a||_inf, ||b||_inf).
        let c_curve_norm_sv = prev_norm_sv.max_abs(b_norm_sv);
        let z1_up = h_end_up.scale_exp(2).mul_abs_up(c_e_up);
        let z0_up = z1_up.mul_abs_up(c_curve_norm_sv);

        let z0_f64 = scaled_to_f64_up(z0_up)?;
        if z0_f64 >= 1.0 {
            return Err(CertifyError::ContractionBoundFailed {
                slab: slab_idx,
                bound: z0_f64,
            });
        }

        let beta_f64 = scaled_to_f64_up(beta_up)?;
        let z1_f64 = scaled_to_f64_up(z1_up)?;

        let seam_margin = 4.0 / coord_den_f64;
        let seam_min = prev_endpoint_err_f64 + seam_margin;
        let beta_num = ceil_scaled_u128(beta_up, coord_den_u64)?;
        let endpoint_residual_num = ceil_scaled_u128(r_end_up, coord_den_u64)?;
        let z0_num = ceil_scaled_u64(z0_up, contraction_den_u64)?;

        // Verify the slab with a radius chosen for a residual of `beta`.
        let mut push = |beta: f64| -> Result<SlabReceipt, CertifyError> {
            let base_rho = if z1_up.m == 0.0 {
                (2.0 * beta).max(seam_min).max(16.0 / coord_den_f64)
            } else {
                let max_contractive_rho = 0.85 * (1.0 - z0_f64) / z1_f64;
                let ideal_rho = (2.5 * beta / (1.0 - z0_f64))
                    .max(seam_min)
                    .max(16.0 / coord_den_f64);
                let candidate = ideal_rho.min(max_contractive_rho);
                if candidate <= prev_endpoint_err_f64 {
                    return Err(CertifyError::SlabRadiusSelectionFailed {
                        slab: slab_idx,
                        proposed_radius: candidate,
                        previous_endpoint_error: prev_endpoint_err_f64,
                    });
                }
                candidate
            };
            if !base_rho.is_finite() || base_rho < 0.0 {
                return Err(CertifyError::QuantizationOverflow);
            }
            let radius_num = NonZeroU128::new(
                ceil_scaled_u128(ScaledVal::from_f64(base_rho), coord_den_u64)?.max(1),
            )
            .ok_or(CertifyError::QuantizationOverflow)?;
            let rho_exact_up = u128_to_scaled_up(radius_num.get()).div_abs_up(coord_den_down);
            let z1_rho_num = ceil_scaled_u64(z1_up.mul_abs_up(rho_exact_up), contraction_den_u64)?;
            Ok(verifier.push_quadratic_slab(QuadraticSlabEvidence {
                subject: subject_id,
                scale,
                start_tick,
                end_tick,
                prev_center: prev_center_id,
                end_center: center_id,
                beta_num,
                z0_num,
                z1_rho_num,
                radius_num,
                endpoint_residual_num,
                seam_center_gap_num: 0,
            })?)
        };
        // The verifier counts a residual below one unit as a whole unit, which can need a larger
        // radius. A larger radius costs contraction, so it is only the second choice.
        let unit = 1.0 / coord_den_f64;
        let receipt = match push(beta_f64) {
            Err(refused @ CertifyError::Branch(BranchError::InclusionMarginFailed))
                if beta_f64 < unit =>
            {
                push(unit).map_err(|_| refused)?
            }
            first => first?,
        };
        let receipt_err_up =
            u128_to_scaled_up(receipt.midpoint_coord_error).div_abs_up(coord_den_down);
        prev_endpoint_err_f64 = scaled_to_f64_up(receipt_err_up)?;
        std::mem::swap(&mut prev_center_vec, &mut center_vec);
        prev_center_id = center_id;
        prev_norm_sv = b_norm_sv;
        prev_r_end_up = r_end_up;
        final_slab = Some(receipt);
    }

    let final_slab = final_slab.expect("slabs is nonzero");

    // Frontier Phase A: attempt high-precision point attachment at `solved_midpoint`.
    // Charge scale-fill (1) + Hall EMF (2 or 5) + curl (1) + residual (1) + norm (1).
    charge_passes(budget, 4 + hall_emf_passes)?;

    let pt_res_up = {
        let scratch = ws_guard.workspace.certify_scratch_mut();
        fill_scaled_field(step.solved_midpoint, scratch.center_scaled);
        let mut emf_scratch = EmfScratch {
            current: scratch.current,
            face_gather: scratch.face_gather,
            pairing: scratch.pairing,
            cell_emf: scratch.cell_emf,
            edge_emf: scratch.edge_emf,
        };
        evaluate_hall_emf_num(model, scratch.center_scaled, &mut emf_scratch);
        budget.check_cancellation()?;
        forward_curl_exact(model, scratch.edge_emf, scratch.curl_emf);
        residual_norm_up(
            initial_flux,
            scratch.center_scaled,
            scratch.curl_emf,
            total_ticks,
            total_den_pair,
            v2_ex,
        )
    };
    let h_total_up = u64_to_scaled_up(total_ticks).div_abs_up(total_den_down);
    let pt_norm_sv = max_abs_scaled_val(step.solved_midpoint);
    let pt_z1_up = h_total_up.scale_exp(2).mul_abs_up(c_e_up);
    let pt_z0_up = pt_z1_up.mul_abs_up(pt_norm_sv);

    // Point-specific refusals fall back to the already-verified `final_slab` bound
    // paired with its own center (`prev_center_vec`); budget and cancellation errors still propagate.
    let attached_point = match scaled_to_f64_up(pt_z0_up) {
        Ok(pt_z0_f64) if pt_z0_f64 < 1.0 => {
            // Charge center-gap scan (1 pass) before scanning `solved_midpoint - prev_center_vec`.
            charge_passes(budget, 1)?;
            let center_gap_up = max_diff_abs_up(step.solved_midpoint, &prev_center_vec);
            let try_attach = || -> Option<AttachedPointReceipt> {
                let pt_res_f64 = scaled_to_f64_up(pt_res_up).ok()?;
                let pt_z1_f64 = scaled_to_f64_up(pt_z1_up).ok()?;
                let center_gap_f64 = scaled_to_f64_up(center_gap_up).ok()?;

                let pt_gamma_target = pt_z0_f64 + 0.5 * (1.0 - pt_z0_f64);
                let pt_rho = if pt_z1_up.m == 0.0 {
                    (center_gap_f64 + prev_endpoint_err_f64 + 8.0 / coord_den_f64)
                        .max(2.0 * pt_res_f64)
                        .max(16.0 / coord_den_f64)
                } else {
                    let max_pt_rho = (pt_gamma_target - pt_z0_f64) / pt_z1_f64;
                    let needed = (2.0 * pt_res_f64 / (1.0 - pt_gamma_target))
                        .max(center_gap_f64 + prev_endpoint_err_f64 + 8.0 / coord_den_f64)
                        .min(max_pt_rho);
                    needed.max(2.0 * pt_res_f64 / (1.0 - pt_gamma_target))
                };
                if !pt_rho.is_finite() || pt_rho < 0.0 {
                    return None;
                }

                // Quantize rho_pt first, then compute gamma_pt and coord_err_pt outward for that rho_pt.
                let raw_rho_num = ceil_scaled_u128(ScaledVal::from_f64(pt_rho), coord_den_u64)
                    .ok()?
                    .max(1);
                let rho_pt_up = u128_to_scaled_up(raw_rho_num).div_abs_up(coord_den_down);
                let pt_gamma_up = pt_z0_up.add_abs_up(pt_z1_up.mul_abs_up(rho_pt_up));
                let pt_gamma_f64 = scaled_to_f64_up(pt_gamma_up).ok()?;
                if pt_gamma_f64 >= 1.0 {
                    return None;
                }
                let one_minus_gamma_lo = one_minus_down(pt_gamma_f64).ok()?;
                let pt_coord_err_up = pt_res_up.div_abs_up(ScaledVal::from_f64(one_minus_gamma_lo));
                let point_coord_error_num =
                    ceil_scaled_u128(pt_coord_err_up, coord_den_u64).ok()?;
                if point_coord_error_num > raw_rho_num {
                    return None;
                }
                let point_uniqueness_radius_num = NonZeroU128::new(raw_rho_num)?;
                let center_gap_num = ceil_scaled_u128(center_gap_up, coord_den_u64).ok()?;
                let point_center = next_center_id();
                verifier
                    .attach_frontier_point(PointAttachmentEvidence {
                        subject: subject_id,
                        scale,
                        tick: total_ticks,
                        frontier_center: prev_center_id,
                        point_center,
                        center_gap_num,
                        point_coord_error_num,
                        point_uniqueness_radius_num,
                    })
                    .ok()
            };
            try_attach()
        }
        _ => None,
    };

    budget.check_cancellation()?;

    // Frontier Phase B: charge endpoint mismatch (1) + retained endpoint alloc/copy (2)
    // + retained initial_flux copy into `center_vec` (1) + optional certified midpoint copy (1).
    charge_passes(budget, 4 + u64::from(attached_point.is_some()))?;

    let (midpoint_center, base_endpoint_error_num) = match attached_point {
        Some(point) => {
            prev_center_vec.copy_from_slice(step.solved_midpoint);
            (point.point_center(), point.point_physical_error())
        }
        None => (
            verifier.frontier_center(),
            final_slab.endpoint_physical_error,
        ),
    };
    let endpoint_center = next_center_id();

    // Outward-encode the Euclidean l2 mismatch ||b_1 - (2 m_cert - b_0)||_2 into coord_den units
    // against the exact midpoint paired with `midpoint_center` (either `solved_midpoint` or the
    // final slab's own center) and combine with `base_endpoint_error_num` via checked arithmetic.
    let mismatch_l2_up =
        endpoint_reconstruction_l2_mismatch_up(initial_flux, &prev_center_vec, installed_endpoint);
    let endpoint_mismatch_num = ceil_scaled_u128(mismatch_l2_up, coord_den_u64)?;
    let total_endpoint_error_num = base_endpoint_error_num
        .checked_add(endpoint_mismatch_num)
        .ok_or(CertifyError::QuantizationOverflow)?;
    let total_err_up = u128_to_scaled_up(total_endpoint_error_num).div_abs_up(coord_den_down);
    let physical_endpoint_l2_error = scaled_to_f64_up(total_err_up)?;

    center_vec.copy_from_slice(initial_flux);
    let mut retained_endpoint = alloc_buf(sites, [0.0; 3])?;
    retained_endpoint.copy_from_slice(installed_endpoint);

    finalize_branch_certification(
        budget,
        BranchCertification {
            verifier,
            policy: config.policy,
            final_slab,
            attached_point,
            model: Arc::clone(model),
            timestep: live_dt,
            subject_id,
            initial_center: anchor_center,
            midpoint_center,
            endpoint_center,
            initial_flux: center_vec,
            certified_midpoint: prev_center_vec,
            installed_endpoint: retained_endpoint,
            endpoint_mismatch_num,
            total_endpoint_error_num,
            physical_endpoint_l2_error,
        },
    )
}

/// Final cancellation cutoff immediately before returning a completed [`BranchCertification`].
pub(super) fn finalize_branch_certification(
    budget: &HallCtBudget,
    cert: BranchCertification,
) -> Result<BranchCertification, CertifyError> {
    budget.check_cancellation()?;
    Ok(cert)
}
