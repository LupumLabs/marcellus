mod anderson;
mod jacobian;
#[cfg(test)]
mod layer_tests;
mod newton;
mod whistler;
mod workspace;

pub use newton::MAX_KRYLOV_DIMENSION;
pub use workspace::HallCtWorkspace;

use std::{num::NonZeroU32, sync::Arc};

#[cfg(any(test, feature = "cert"))]
use super::certify::{
    LayerCertificate, LayerError, LayerWitness, MaterialCertificate, MaterialError, check_layered,
    check_material,
};
use super::try_vec_filled;

use super::{
    HallCtBudget, HallCtControl, HallCtError, HallCtModel, HallCtStage,
    arith::{ScaledPairErr, ScaledVal, exact_mul_pair, midpoint_exact},
    certify::{
        CertifyError, DirectionalCertificate, DirectionalError, FrozenCertificate, FrozenCriterion,
        FrozenError, ResistiveCoercivityCertificate, TemporalCertificate, TemporalError,
        TemporalInput, TemporalScratch, check_directional, check_frozen,
        check_resistive_coercivity,
    },
    check_finite,
    energy_replay::{EnergyCheck, TrialEnergy},
    operator::{
        EmfScratch, evaluate_hall_emf_num, evaluate_resistive_curl_dt, exact_guide_flux,
        external_work, forward_curl_exact, forward_curl_f64_terms, magnetic_energy, max_abs_scaled,
        max_divergence, model_volume_exact,
    },
};

/// Maximum Anderson acceleration history depth supported by [`HallCtWorkspace`].
pub const MAX_ANDERSON_DEPTH: usize = 8;

/// Accuracy, iteration, and damping limits for one implicit midpoint Hall-CT step.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HallCtLimits {
    /// Maximum nonlinear midpoint iterations per step.
    pub max_iterations: NonZeroU32,
    /// Maximum allowed absolute Faraday residual `|b_1 - b_0 + dt * curl(E(m))|` in Wb.
    pub faraday_residual: f64,
    /// Maximum allowed absolute cell magnetic flux divergence in Wb.
    pub divergence: f64,
    /// Maximum allowed absolute discrete magnetic energy balance defect.
    pub energy_balance: f64,
    /// Newton damping or fixed-point relaxation factor in `(0.0, 1.0]`; Picard retries undamped
    /// if rounding leaves every damped component unchanged.
    pub relaxation: f64,
}

impl HallCtLimits {
    /// Validate that all tolerances are finite and nonnegative and relaxation is in `(0, 1]`.
    pub fn validate(self) -> Result<(), HallCtError> {
        let ok = [self.faraday_residual, self.divergence, self.energy_balance]
            .into_iter()
            .all(|v| v.is_finite() && v >= 0.0);
        if ok && self.relaxation.is_finite() && self.relaxation > 0.0 && self.relaxation <= 1.0 {
            Ok(())
        } else {
            Err(HallCtError::InvalidLimits)
        }
    }
}

/// Measurements for a Hall-CT midpoint step that passed acceptance checks.
///
/// A prepared step can still be cancelled. Only [`PreparedHallStep::commit`]
/// installs its endpoint.
///
/// ```compile_fail,E0616
/// fn rewrite_energy_defect(receipt: &mut mhd::hall_ct::HallCtReceipt) {
///     receipt.energy_defect = 0.0;
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HallCtReceipt {
    source_time: f64,
    endpoint_time: f64,
    duration: f64,
    step: u64,
    iterations: u32,
    max_faraday_residual: f64,
    max_divergence: f64,
    magnetic_energy_before: f64,
    magnetic_energy_after: f64,
    ohmic_dissipation: f64,
    external_work: f64,
    energy_defect: f64,
    guide_flux: [f64; 3],
    midpoint_norm_inf: f64,
}

impl HallCtReceipt {
    /// Time before the step in seconds.
    pub const fn source_time(&self) -> f64 {
        self.source_time
    }

    /// Endpoint time in seconds.
    pub const fn endpoint_time(&self) -> f64 {
        self.endpoint_time
    }

    /// Timestep duration in seconds.
    pub const fn duration(&self) -> f64 {
        self.duration
    }

    /// Endpoint step number, starting at one.
    pub const fn step(&self) -> u64 {
        self.step
    }

    /// Nonlinear midpoint iterations needed to accept the step.
    pub const fn iterations(&self) -> u32 {
        self.iterations
    }

    /// Maximum absolute Faraday residual `|b_1 - b_0 + dt * curl(E(m))|` in Wb.
    pub const fn max_faraday_residual(&self) -> f64 {
        self.max_faraday_residual
    }

    /// Maximum absolute cell flux divergence at the endpoint in Wb.
    pub const fn max_divergence(&self) -> f64 {
        self.max_divergence
    }

    /// Discrete Hodge magnetic energy before the step.
    pub const fn magnetic_energy_before(&self) -> f64 {
        self.magnetic_energy_before
    }

    /// Discrete Hodge magnetic energy after the step.
    pub const fn magnetic_energy_after(&self) -> f64 {
        self.magnetic_energy_after
    }

    /// Integrated discrete Ohmic dissipation `dt * P_ohmic(m) >= 0`.
    pub const fn ohmic_dissipation(&self) -> f64 {
        self.ohmic_dissipation
    }

    /// Signed work injected by external edge EMF `dt * P_ext(m)`.
    pub const fn external_work(&self) -> f64 {
        self.external_work
    }

    /// Signed discrete energy balance residual `(E_1 - E_0) + dt * P_ohmic - dt * P_ext`.
    pub const fn energy_defect(&self) -> f64 {
        self.energy_defect
    }

    /// Rounded endpoint means of the face-integrated fluxes `[gx, gy, gz]`.
    ///
    /// An exact Faraday solve preserves each mean. The residual limit bounds
    /// the drift of each exact mean. Separately rounded means can differ by more.
    pub const fn guide_flux(&self) -> [f64; 3] {
        self.guide_flux
    }

    /// Infinity norm `||m||_inf` of the converged midpoint flux.
    pub const fn midpoint_norm_inf(&self) -> f64 {
        self.midpoint_norm_inf
    }
}

/// Only a committed step of this run can supply replay evidence.
#[cfg(any(test, feature = "cert"))]
#[derive(Debug)]
struct ReplayHistory {
    run_id: u64,
    previous_flux: Vec<[f64; 3]>,
    last: Option<CommittedStep>,
}

#[cfg(any(test, feature = "cert"))]
#[derive(Debug)]
struct CommittedStep {
    duration: f64,
    unforced: bool,
}

#[cfg(any(test, feature = "cert"))]
impl ReplayHistory {
    fn fresh(previous_flux: Vec<[f64; 3]>) -> Self {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT_RUN_ID: AtomicU64 = AtomicU64::new(1);
        Self {
            run_id: NEXT_RUN_ID.fetch_add(1, Ordering::Relaxed),
            previous_flux,
            last: None,
        }
    }
}

/// Evolving `'static` Hall-CT state owning a shared `Arc<HallCtModel>`.
#[derive(Debug)]
pub struct HallCtState {
    model: Arc<HallCtModel>,
    flux: Vec<[f64; 3]>,
    time: f64,
    step: u64,
    divergence: f64,
    #[cfg(any(test, feature = "cert"))]
    history: ReplayHistory,
}

impl Clone for HallCtState {
    fn clone(&self) -> Self {
        Self {
            model: Arc::clone(&self.model),
            flux: self.flux.clone(),
            time: self.time,
            step: self.step,
            divergence: self.divergence,
            #[cfg(any(test, feature = "cert"))]
            history: ReplayHistory::fresh(vec![[0.0; 3]; self.history.previous_flux.len()]),
        }
    }
}

/// Linear-style prepared transition; [`Self::commit`] installs atomically in `O(1)`, drop rolls back.
pub struct PreparedHallStep<'s, 'w> {
    state: &'s mut HallCtState,
    candidate_flux: &'w mut Vec<[f64; 3]>,
    // Native adjoint curl at the accepted midpoint. Unused for zero Hall coefficient.
    current: &'w [[ScaledPairErr; 3]],
    faraday: &'w [[ScaledPairErr; 3]],
    scratch: TemporalScratch<'w>,
    has_valid_midpoint: &'w mut bool,
    unforced: bool,
    receipt: HallCtReceipt,
}

impl std::fmt::Debug for PreparedHallStep<'_, '_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PreparedHallStep")
            .field("unforced", &self.unforced)
            .field("receipt", &self.receipt)
            .finish_non_exhaustive()
    }
}

impl<'s, 'w> PreparedHallStep<'s, 'w> {
    /// Inspect the verified receipt before committing.
    pub const fn receipt(&self) -> &HallCtReceipt {
        &self.receipt
    }
    #[cfg(any(test, feature = "cert"))]
    pub(in crate::hall_ct) fn source_flux(&self) -> &[[f64; 3]] {
        self.state.flux()
    }
    /// Borrow the verified candidate endpoint flux before committing.
    pub fn candidate_flux(&self) -> &[[f64; 3]] {
        self.candidate_flux.as_slice()
    }
    /// Check uniqueness and endpoint error for this unforced, pure-Hall step.
    /// Refusal drops the candidate without installing it. Success returns
    /// the same transition for inspection and explicit commit or cancellation.
    ///
    /// The bound concerns the discrete equations. The floating-point current,
    /// residual and enclosure calculations are trusted.
    pub fn certify_frozen(
        self,
        criterion: FrozenCriterion,
        budget: &mut HallCtBudget,
    ) -> Result<(Self, FrozenCertificate), FrozenError> {
        let certificate = check_frozen(
            &self.state.model,
            &self.state.flux,
            self.current,
            self.unforced,
            &self.receipt,
            criterion,
            budget,
        )?;
        Ok((self, certificate))
    }

    #[cfg(any(test, feature = "cert"))]
    /// Check a periodic x-line witness against this unforced, pure Hall transition.
    ///
    /// Bills one line pass and one grid pass. The installed field and material
    /// must match exactly. Candidate deviations are charged to endpoint error.
    /// Cancellation is polled before each pass, every 1024 grid sites and
    /// after the grid scan. The O(nx) line scan runs uninterrupted.
    /// Refusal drops the transition and retains billed work. Success leaves
    /// commit or cancellation to the caller.
    pub fn certify_layered(
        self,
        witness: LayerWitness<'_>,
        budget: &mut HallCtBudget,
    ) -> Result<(Self, LayerCertificate), LayerError> {
        let certificate = check_layered(
            self.state,
            self.candidate_flux,
            self.receipt.duration,
            self.unforced,
            witness,
            budget,
        )?;
        Ok((self, certificate))
    }

    #[cfg(any(test, feature = "cert"))]
    /// Compare this unforced pure Hall model with a registered periodic
    /// reciprocal profile. Each chain must fit `max_prefix` in units of
    /// `2 dx / sampling.scale()`, including input and rounding uncertainty.
    ///
    /// The scan retains 32 fractional bits and rounds each cumulative
    /// difference outwards. A zero limit requires exact agreement at every
    /// link. Matching non-singleton enclosures alone cannot establish it.
    ///
    /// Charges one grid pass before checking all material sites, polling
    /// cancellation at most 1024 sites apart within each traversal. No
    /// allocation or material substitution occurs. Failure drops the step.
    /// This checks only spatial material agreement. Use [`Self::certify_layered`]
    /// separately on the same transition for a discrete endpoint bound.
    pub fn certify_material(
        self,
        sampling: crate::certs::hall::primitive::Sampling<'_>,
        max_prefix: u128,
        budget: &mut HallCtBudget,
    ) -> Result<(Self, MaterialCertificate), MaterialError> {
        let certificate = check_material(
            &self.state.model,
            self.unforced,
            sampling,
            max_prefix,
            budget,
        )?;
        Ok((self, certificate))
    }

    /// Bound error and prove uniqueness at this duration using current variation.
    ///
    /// The unforced pure-Hall test takes two billed site passes. It allows
    /// a trial outside the exact affine curl range. Refusal drops the trial.
    /// It establishes neither branch continuation nor time accuracy.
    pub fn certify_directional(
        self,
        budget: &mut HallCtBudget,
    ) -> Result<(Self, DirectionalCertificate), DirectionalError> {
        let certificate = check_directional(
            &self.state.model,
            self.receipt.duration,
            self.unforced,
            self.current,
            self.faraday,
            self.scratch.start,
            budget,
        )?;
        Ok((self, certificate))
    }

    /// Certify local time accuracy against the unforced pure-Hall grid ODE.
    ///
    /// The finite nonnegative limit is an unweighted Euclidean density
    /// error in tesla. The comparison starts at the installed field and
    /// spans the requested duration. It excludes prior error and spatial
    /// discretization error. The native stencils and outward rounding are
    /// trusted. A refusal drops the transition and retains billed work.
    pub fn certify_temporal(
        mut self,
        max_error_tesla: f64,
        budget: &mut HallCtBudget,
    ) -> Result<(Self, TemporalCertificate), TemporalError> {
        let input = TemporalInput {
            state: self.state,
            candidate: self.candidate_flux,
            faraday: self.faraday,
            duration: self.receipt.duration,
            unforced: self.unforced,
        };
        let certificate = self.scratch.check(input, max_error_tesla, budget)?;
        Ok((self, certificate))
    }

    /// Certify mesh-uniform nonsingularity and inverse-norm bounds of the
    /// resistive Hall midpoint Jacobian before commit.
    ///
    /// Applies to both unforced and externally forced steps with `resistivity > 0`
    /// because step-constant external EMF drops out of `dF(m)`. Reuses the exact
    /// midpoint current already assembled during preparation with zero heap
    /// allocation, billing one grid pass when `hall_coeff_sup > 0`. Refusal drops
    /// the candidate while retaining billed credits. Success does not establish
    /// time accuracy.
    pub fn certify_resistive_coercivity(
        self,
        budget: &mut HallCtBudget,
    ) -> Result<(Self, ResistiveCoercivityCertificate), CertifyError> {
        let certificate = check_resistive_coercivity(
            &self.state.model,
            self.current,
            self.receipt.duration,
            budget,
        )?;
        Ok((self, certificate))
    }

    /// Atomically install the prepared flux (by O(1) buffer swap), time, step counter, and divergence.
    ///
    /// In the split `prepare` / `commit` flow, the caller owns any final
    /// [`super::CancelToken`] poll immediately before calling `commit`;
    /// dropping `PreparedHallStep` without committing leaves the installed
    /// state untouched while retaining charged budget credits.
    pub fn commit(self) -> HallCtReceipt {
        #[cfg(any(test, feature = "cert"))]
        {
            let history = &mut self.state.history;
            if !history.previous_flux.is_empty() {
                std::mem::swap(&mut history.previous_flux, &mut self.state.flux);
            }
            history.last = Some(CommittedStep {
                duration: self.receipt.duration,
                unforced: self.unforced,
            });
        }
        std::mem::swap(&mut self.state.flux, self.candidate_flux);
        self.state.time = self.receipt.endpoint_time;
        self.state.step = self.receipt.step;
        self.state.divergence = self.receipt.max_divergence;
        *self.has_valid_midpoint = true;
        self.receipt
    }
    /// Explicitly cancel the prepared transition, leaving the installed state untouched.
    pub fn cancel(self) {}
}

pub(crate) fn validate_state_inputs(
    expected_sites: usize,
    flux: &[[f64; 3]],
    time: f64,
    divergence_limit: f64,
) -> Result<(), HallCtError> {
    if flux.len() != expected_sites {
        return Err(HallCtError::FieldShape {
            expected: expected_sites,
            actual: flux.len(),
        });
    }
    if !time.is_finite() {
        return Err(HallCtError::InvalidTimestep);
    }
    if !divergence_limit.is_finite() || divergence_limit < 0.0 {
        return Err(HallCtError::InvalidLimits);
    }
    for &v in flux.iter().flatten() {
        check_finite(v, HallCtStage::Input)?;
    }
    Ok(())
}

impl HallCtState {
    /// Admit an initial lower-face magnetic flux field at `time` (see [`crate::hall_ct`]).
    pub fn new(
        model: Arc<HallCtModel>,
        flux: Vec<[f64; 3]>,
        time: f64,
        divergence_limit: f64,
    ) -> Result<Self, HallCtError> {
        Self::admit_at(model, flux, time, 0, divergence_limit)
    }

    pub(crate) fn admit_at(
        model: Arc<HallCtModel>,
        flux: Vec<[f64; 3]>,
        time: f64,
        step: u64,
        divergence_limit: f64,
    ) -> Result<Self, HallCtError> {
        validate_state_inputs(model.site_count(), &flux, time, divergence_limit)?;
        let divergence = max_divergence(&model, &flux)?;
        if divergence > divergence_limit {
            return Err(HallCtError::DivergenceExceeded {
                actual: divergence,
                limit: divergence_limit,
            });
        }
        Self::from_validated(model, flux, time, step, divergence)
    }

    /// Shared immutable model.
    pub fn model(&self) -> &Arc<HallCtModel> {
        &self.model
    }
    /// Current simulation time in seconds.
    pub const fn time(&self) -> f64 {
        self.time
    }
    /// Number of committed steps.
    pub const fn step(&self) -> u64 {
        self.step
    }
    /// Current lower-face magnetic flux in x-fastest order (see [`crate::hall_ct`]).
    pub fn flux(&self) -> &[[f64; 3]] {
        &self.flux
    }
    /// Maximum absolute cell flux divergence of the installed state in Wb.
    pub const fn divergence(&self) -> f64 {
        self.divergence
    }
    #[cfg(any(test, feature = "cert"))]
    pub(super) fn previous_flux(&self) -> Option<&[[f64; 3]]> {
        let history = &self.history;
        history.last.as_ref()?;
        (!history.previous_flux.is_empty()).then_some(history.previous_flux.as_slice())
    }
    #[cfg(any(test, feature = "cert"))]
    pub(super) const fn run_id(&self) -> u64 {
        self.history.run_id
    }
    #[cfg(any(test, feature = "cert"))]
    pub(super) fn last_step_duration(&self) -> Option<f64> {
        self.history.last.as_ref().map(|step| step.duration)
    }
    #[cfg(any(test, feature = "cert"))]
    pub(super) fn last_step_unforced(&self) -> bool {
        self.history.last.as_ref().is_some_and(|step| step.unforced)
    }
    pub(crate) fn restore_validated_in_place(
        &mut self,
        flux: &[[f64; 3]],
        time: f64,
        step: u64,
        divergence: f64,
    ) {
        self.flux.copy_from_slice(flux);
        self.time = time;
        self.step = step;
        self.divergence = divergence;
        #[cfg(any(test, feature = "cert"))]
        {
            let storage = std::mem::take(&mut self.history.previous_flux);
            self.history = ReplayHistory::fresh(storage);
        }
    }

    pub(crate) fn from_validated(
        model: Arc<HallCtModel>,
        flux: Vec<[f64; 3]>,
        time: f64,
        step: u64,
        divergence: f64,
    ) -> Result<Self, HallCtError> {
        #[cfg(any(test, feature = "cert"))]
        let previous_flux = if model.resistivity() == 0.0 {
            try_vec_filled(model.site_count(), [0.0; 3])?
        } else {
            Vec::new()
        };
        Ok(Self {
            model,
            flux,
            time,
            step,
            divergence,
            #[cfg(any(test, feature = "cert"))]
            history: ReplayHistory::fresh(previous_flux),
        })
    }

    /// Prepare one implicit midpoint step without mutating the installed state.
    ///
    /// Checks cancellation on entry before billing any work (returning
    /// [`HallCtError::Cancelled`] with zero spent credits if already cancelled),
    /// polls cancellation on each iteration, and performs zero heap allocations
    /// using `workspace`. Call [`PreparedHallStep::commit`] to install the step,
    /// or drop it to leave `self` untouched while retaining billed credits on
    /// `budget`.
    pub fn prepare<'s, 'w>(
        &'s mut self,
        timestep: f64,
        control: HallCtControl<'_>,
        limits: HallCtLimits,
        workspace: &'w mut HallCtWorkspace,
        budget: &mut HallCtBudget,
    ) -> Result<PreparedHallStep<'s, 'w>, HallCtError> {
        const RECEIPT_FIELD_PASSES: u64 = 2;

        workspace.has_valid_midpoint = false;
        if let Some(newton) = &mut workspace.newton {
            newton.reset();
        }
        budget.check_cancellation()?;
        limits.validate()?;
        if workspace.extents != self.model.extents() {
            return Err(HallCtError::ModelMismatch {
                expected: self.model.extents(),
                actual: workspace.extents,
            });
        }
        let (source_time, endpoint_time) = (self.time, self.time + timestep);
        if !timestep.is_finite()
            || timestep <= 0.0
            || !endpoint_time.is_finite()
            || endpoint_time <= source_time
        {
            return Err(HallCtError::InvalidTimestep);
        }
        if self.divergence > limits.divergence {
            return Err(HallCtError::DivergenceExceeded {
                actual: self.divergence,
                limit: limits.divergence,
            });
        }
        let sites = self.model.site_count();
        if let Some(ext) = control.external_emf
            && ext.len() != sites
        {
            return Err(HallCtError::FieldShape {
                expected: sites,
                actual: ext.len(),
            });
        }
        let site_cost = u64::try_from(sites).map_err(|_| HallCtError::SiteCountOverflow)?;
        let next_step = self
            .step
            .checked_add(1)
            .ok_or(HallCtError::InvalidTimestep)?;
        let (has_ext, has_hall, has_res) = (
            control.external_emf.is_some(),
            self.model.hall_coeff_sup() > 0.0,
            self.model.resistivity() > 0.0,
        );
        let iter_passes = 2 + if has_hall { 6 } else { 0 } + u64::from(has_res);
        let charge_passes = |budget: &mut HallCtBudget, passes: u64| -> Result<(), HallCtError> {
            let cost = site_cost
                .checked_mul(passes)
                .ok_or(HallCtError::SiteCountOverflow)?;
            budget.charge(cost)
        };
        let mut unforced = true;
        if let Some(ext) = control.external_emf {
            charge_passes(budget, 2u64)?;
            for &v in ext.iter().flatten() {
                check_finite(v, HallCtStage::Input)?;
                unforced &= v == 0.0;
            }
            forward_curl_f64_terms(&self.model, ext, &mut workspace.external_curl);
        }
        let energy_before =
            magnetic_energy(&self.model, &self.flux, &mut || budget.charge(site_cost))?;
        charge_passes(budget, 1u64)?;
        workspace.next_trial.copy_from_slice(&self.flux);
        workspace.anderson.reset_step();
        enum GateOutcome {
            Faraday,
            Divergence(f64),
            Energy { divergence: f64, check: EnergyCheck },
        }
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum StepKind {
            Anderson,
            RelaxedPicard,
            UndampedPicard,
        }
        let (omega_s, dt_s) = (
            ScaledVal::from_f64(limits.relaxation),
            ScaledVal::from_f64(timestep),
        );
        let v_ex = model_volume_exact(&self.model);
        let v2_ex = v_ex.mul_exact(v_ex);
        let (mut last_gate, mut last_faraday_scaled, mut done_iters) =
            (GateOutcome::Faraday, ScaledVal::ZERO, 0u32);
        let mut prev_step: Option<StepKind> = None;
        let mut prev_returned = false;
        for iter in 1..=limits.max_iterations.get() {
            done_iters = iter;
            charge_passes(budget, iter_passes)?;
            std::mem::swap(&mut workspace.trial_flux, &mut workspace.next_trial);
            for site in 0..sites {
                let (b0, b1) = (self.flux[site], workspace.trial_flux[site]);
                workspace.midpoint[site] = [
                    midpoint_exact(b0[0], b1[0]),
                    midpoint_exact(b0[1], b1[1]),
                    midpoint_exact(b0[2], b1[2]),
                ];
            }
            if has_hall {
                let mut scratch = EmfScratch {
                    current: &mut workspace.current,
                    face_gather: &mut workspace.face_gather,
                    pairing: &mut workspace.pairing,
                    cell_emf: &mut workspace.cell_emf,
                    edge_emf: &mut workspace.edge_emf,
                };
                evaluate_hall_emf_num(&self.model, &workspace.midpoint, &mut scratch);
                forward_curl_exact(&self.model, &workspace.edge_emf, &mut workspace.curl_emf);
            }
            if has_res {
                let (m, p) = (&workspace.midpoint, &mut workspace.pairing);
                evaluate_resistive_curl_dt(&self.model, m, timestep, p);
            }

            // Combine flux change with external and resistive curls directly; only touch V^2 for Hall.
            let sum_ext = |terms: &[ScaledPairErr], ext4: Option<[f64; 4]>, neg_ext: bool| {
                let mut vals = [ScaledVal::ZERO; 14];
                let (mut n, mut err) = (0usize, ScaledVal::ZERO);
                for &t in terms {
                    err = err.add_abs_up(t.err);
                    vals[n] = t.hi;
                    vals[n + 1] = t.lo;
                    n += 2;
                }
                if let Some(e4) = ext4 {
                    for e in e4 {
                        if e != 0.0 {
                            let (p0, p1) = exact_mul_pair(
                                ScaledVal::from_f64(if neg_ext { -e } else { e }),
                                dt_s,
                            );
                            vals[n] = p0;
                            vals[n + 1] = p1;
                            n += 2;
                        }
                    }
                }
                ScaledPairErr::sum_exact_vals(&vals[..n], err)
            };
            let newton = workspace.newton.is_some();
            let mut max_faraday = ScaledVal::ZERO;
            let mut fixed_point = true;
            for site in 0..sites {
                let (b0, b1) = (self.flux[site], workspace.trial_flux[site]);
                let mut g_row = [ScaledPairErr::ZERO; 3];
                for a in 0..3 {
                    let ext4 = has_ext.then_some(workspace.external_curl[site][a]);
                    let res_dt = if has_res {
                        workspace.pairing[site][a]
                    } else {
                        ScaledPairErr::ZERO
                    };
                    let hall_dt_v2 = if has_hall {
                        workspace.curl_emf[site][a].mul_scaled(dt_s)
                    } else {
                        ScaledPairErr::ZERO
                    };
                    let (b0_s, b1_s) = (
                        ScaledPairErr::from_f64(b0[a]),
                        ScaledPairErr::from_f64(b1[a]),
                    );
                    let non_hall_res = sum_ext(&[b1_s, b0_s.neg(), res_dt], ext4, false);
                    let res = if hall_dt_v2 == ScaledPairErr::ZERO {
                        non_hall_res
                    } else {
                        ScaledPairErr::sum_slice(&[non_hall_res.mul_exact(v2_ex), hall_dt_v2])
                            .div_exact(v2_ex)
                    };
                    if newton {
                        // Newton corrects by -R. A zero residual is its fixed point.
                        g_row[a] = res.neg();
                    } else {
                        let hall_dt = hall_dt_v2.div_exact(v2_ex);
                        g_row[a] = sum_ext(&[b0_s, res_dt.neg(), hall_dt.neg()], ext4, true);
                        fixed_point = fixed_point && g_row[a] == b1_s;
                    }
                    // The curl has been consumed. Keep this trial's actual defect
                    // independently of the proposal engine's residual convention.
                    workspace.curl_emf[site][a] = res;
                    max_faraday = max_faraday.max_abs(res.abs_up());
                }
                workspace.residual[site] = g_row;
            }
            (last_faraday_scaled, last_gate) = (max_faraday, GateOutcome::Faraday);
            if max_faraday.abs_up_le_f64(limits.faraday_residual) {
                charge_passes(budget, 1u64)?;
                let div = max_divergence(&self.model, &workspace.trial_flux)?;
                if div > limits.divergence {
                    last_gate = GateOutcome::Divergence(div);
                } else {
                    let trial = TrialEnergy {
                        model: &self.model,
                        before: &self.flux,
                        after: &workspace.trial_flux,
                        external_curl: has_ext.then_some(workspace.external_curl.as_slice()),
                        timestep,
                    };
                    let check = trial.check(
                        &workspace.midpoint,
                        v_ex,
                        limits.energy_balance,
                        budget,
                        site_cost,
                    )?;
                    let accepted = matches!(check, EnergyCheck::Accepted { .. });
                    last_gate = GateOutcome::Energy {
                        divergence: div,
                        check,
                    };
                    // An exact fixed point leaves no correction for any proposal engine.
                    if accepted || (max_faraday == ScaledVal::ZERO && fixed_point) {
                        break;
                    }
                }
            }
            if iter == limits.max_iterations.get() {
                break;
            }

            if let Some(newton) = &mut workspace.newton {
                if !newton.propose(
                    newton::Linearization {
                        model: &self.model,
                        timestep,
                        midpoint: &workspace.midpoint,
                        rhs: &workspace.residual,
                        trial: &workspace.trial_flux,
                    },
                    limits.relaxation,
                    &mut workspace.next_trial,
                    budget,
                )? {
                    break;
                }
                continue;
            }

            // Propose next trial via scaled Anderson(m) when enabled on `workspace`,
            // falling back cleanly to exact scaled Picard if history is empty,
            // rank-deficient, stalled, or if rounded candidate divergence exceeds the limit.
            let used_anderson = if workspace.anderson.active_depth > 0 {
                let proposed = workspace.anderson.propose(
                    limits.relaxation,
                    omega_s,
                    &workspace.trial_flux,
                    &workspace.residual,
                    &mut workspace.next_trial,
                    budget,
                    &charge_passes,
                )?;
                if proposed {
                    charge_passes(budget, 1)?;
                    if max_divergence(&self.model, &workspace.next_trial)
                        .is_ok_and(|div| div <= limits.divergence)
                    {
                        true
                    } else {
                        workspace.anderson.reset_history();
                        false
                    }
                } else {
                    false
                }
            } else {
                false
            };
            let mut next_step = used_anderson.then_some(StepKind::Anderson);
            let mut this_returned = false;
            let check_prev =
                workspace.anderson.active_depth > 0 && workspace.anderson.has_prev_iter;
            if next_step.is_none() {
                let primary_kind = if limits.relaxation == 1.0 {
                    StepKind::UndampedPicard
                } else {
                    StepKind::RelaxedPicard
                };
                charge_passes(budget, 1)?;
                let mut changed = false;
                let mut differs_prev = !check_prev;
                for (site, out_row) in workspace.next_trial.iter_mut().enumerate() {
                    for (a, slot) in out_row.iter_mut().enumerate() {
                        let (g, prev) =
                            (workspace.residual[site][a], workspace.trial_flux[site][a]);
                        let next = if limits.relaxation == 1.0 {
                            g
                        } else {
                            let b1_ex = ScaledPairErr::from_f64(prev);
                            let step =
                                ScaledPairErr::sum_slice(&[g, b1_ex.neg()]).mul_scaled(omega_s);
                            ScaledPairErr::sum_slice(&[b1_ex, step])
                        };
                        *slot = next.to_f64_checked(HallCtStage::Solver)?;
                        changed |= *slot != prev;
                        if check_prev {
                            differs_prev |= *slot != workspace.anderson.prev_x[site][a];
                        }
                    }
                }
                if !differs_prev {
                    workspace.anderson.reset_history();
                    let mixed_cycle = primary_kind == StepKind::RelaxedPicard
                        && prev_step == Some(StepKind::UndampedPicard)
                        && prev_returned;
                    if prev_step == Some(primary_kind) || mixed_cycle {
                        changed = false;
                    }
                }
                if changed {
                    next_step = Some(primary_kind);
                    this_returned = !differs_prev;
                }
            }
            if limits.relaxation < 1.0 && next_step.is_none() {
                charge_passes(budget, 1)?;
                let mut changed = false;
                let mut differs_prev = !check_prev;
                for site in 0..sites {
                    for a in 0..3 {
                        let v = workspace.residual[site][a].to_f64_checked(HallCtStage::Solver)?;
                        workspace.next_trial[site][a] = v;
                        changed |= v != workspace.trial_flux[site][a];
                        if check_prev {
                            differs_prev |= v != workspace.anderson.prev_x[site][a];
                        }
                    }
                }
                if !differs_prev {
                    workspace.anderson.reset_history();
                    if prev_step == Some(StepKind::UndampedPicard) {
                        changed = false;
                    }
                }
                if changed {
                    next_step = Some(StepKind::UndampedPicard);
                    this_returned = !differs_prev;
                }
            }
            let Some(chosen_step) = next_step else {
                break;
            };
            prev_step = Some(chosen_step);
            prev_returned = this_returned;
            if workspace.anderson.active_depth > 0 {
                std::mem::swap(&mut workspace.anderson.prev_x, &mut workspace.trial_flux);
                workspace.anderson.has_prev_iter = true;
            }
        }
        let (endpoint_divergence, check) = match last_gate {
            GateOutcome::Energy { divergence, check } => (divergence, check),
            GateOutcome::Divergence(actual) => {
                return Err(HallCtError::DivergenceExceeded {
                    actual,
                    limit: limits.divergence,
                });
            }
            GateOutcome::Faraday => {
                return Err(HallCtError::DidNotConverge {
                    iterations: done_iters,
                    residual: last_faraday_scaled.to_abs_f64_up(HallCtStage::Solver)?,
                });
            }
        };
        let (ohmic_v, defect) = match check {
            EnergyCheck::Accepted { ohmic_v, defect } => (ohmic_v, defect),
            EnergyCheck::Refused(refusal) => {
                // A terminal refusal leaves the checked trial in the workspace.
                let trial = TrialEnergy {
                    model: &self.model,
                    before: &self.flux,
                    after: &workspace.trial_flux,
                    external_curl: has_ext.then_some(workspace.external_curl.as_slice()),
                    timestep,
                };
                // Reserve the initial scan and first band for each receipt reduction.
                let receipt_passes = RECEIPT_FIELD_PASSES + 2 * (1 + u64::from(has_ext));
                let receipt_reserve = site_cost.saturating_mul(receipt_passes);
                if !trial.replay_zero(&refusal, budget, site_cost, receipt_reserve)? {
                    return Err(HallCtError::EnergyBalanceExceeded {
                        defect: refusal.enclosure.to_abs_f64_up(HallCtStage::Energy)?,
                        limit: limits.energy_balance,
                    });
                }
                (refusal.ohmic_v, ScaledPairErr::ZERO)
            }
        };
        let mut bill = || budget.charge(site_cost);
        let (f0, f1, ec) = (&self.flux, &workspace.trial_flux, &workspace.external_curl);
        let energy_after = magnetic_energy(&self.model, f1, &mut bill)?;
        let external = if has_ext {
            external_work(&self.model, f0, f1, ec, timestep, &mut bill)?
        } else {
            0.0
        };
        let ohmic = ohmic_v
            .div_exact(v_ex)
            .to_f64_checked(HallCtStage::Energy)?;
        let defect_f = defect.to_f64_checked(HallCtStage::Energy)?;
        let sign_m = if defect.hi.m != 0.0 {
            defect.hi.m
        } else {
            defect.lo.m
        };
        let energy_defect = if sign_m != 0.0 && defect_f == 0.0 {
            f64::from_bits(1).copysign(sign_m)
        } else {
            defect_f
        };
        charge_passes(budget, RECEIPT_FIELD_PASSES)?;
        let guide_flux = exact_guide_flux(&workspace.trial_flux)?;
        let midpoint_norm_inf = max_abs_scaled(&workspace.midpoint, HallCtStage::Energy)?;
        budget.check_cancellation()?;
        let receipt = HallCtReceipt {
            source_time,
            endpoint_time,
            duration: timestep,
            step: next_step,
            iterations: done_iters,
            max_faraday_residual: last_faraday_scaled.to_abs_f64_up(HallCtStage::Solver)?,
            max_divergence: endpoint_divergence,
            magnetic_energy_before: energy_before,
            magnetic_energy_after: energy_after,
            ohmic_dissipation: ohmic,
            external_work: external,
            energy_defect,
            guide_flux,
            midpoint_norm_inf,
        };
        Ok(PreparedHallStep {
            state: self,
            candidate_flux: &mut workspace.trial_flux,
            current: &workspace.current,
            faraday: &workspace.curl_emf,
            scratch: TemporalScratch {
                start: &mut workspace.pairing,
                field: &mut workspace.residual,
                raw: &mut workspace.cell_emf,
                buffer: &mut workspace.face_gather,
                curl: &mut workspace.edge_emf,
            },
            has_valid_midpoint: &mut workspace.has_valid_midpoint,
            unforced,
            receipt,
        })
    }

    /// Convenience wrapper that prepares, polls cancellation at the commit cutoff,
    /// and commits one implicit midpoint step atomically.
    pub fn advance(
        &mut self,
        timestep: f64,
        control: HallCtControl<'_>,
        limits: HallCtLimits,
        workspace: &mut HallCtWorkspace,
        budget: &mut HallCtBudget,
    ) -> Result<HallCtReceipt, HallCtError> {
        let prepared = self.prepare(timestep, control, limits, workspace, budget)?;
        budget.check_cancellation()?;
        Ok(prepared.commit())
    }
}
