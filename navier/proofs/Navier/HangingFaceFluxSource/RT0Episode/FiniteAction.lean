import Navier.HangingFaceFluxSource.RT0Episode.Lineage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-! Quadratic material action on the west cell of the reached drain window.
The native current is fixed throughout the slab. A separate cubic clock changes its
time profile and preserves the integrated transfers and the time of first contact. -/

open MeasureTheory Set Filter
open NavierRt0RepairSource
open Navier.HangingFaceFlux Navier.HangingFaceFlux.RepairContract
open Navier.HangingFaceFlux.RepairContract.RectangularSweep

namespace Navier.HangingFaceFluxSource.RT0Episode.FiniteAction

noncomputable section

/-- Time is measured on the open unit slab, whose endpoints have zero Lebesgue measure. -/
abbrev slabTime : Measure ℝ := volume.restrict (Ioo 0 1)

abbrev westArea : Measure ℂ := volume.restrict TargetGap.unitSquare.cell

theorem slabTime_eq_closed : slabTime = volume.restrict (Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

/-- The current decoded from the candidate which actually passed the drain repair. -/
def westCurrent : ℂ → ℂ := (RT0Repair.decodePatch drainLive.state.repair.request.candidate).coarseAt

/-- Pre-release west mass at a fraction of the unit tick. -/
def westMass (t : ℝ) : ℝ :=
  tickAmount (amountValue drainLive.state.cut.amounts.coarse)
    (amountValue drainEvent.state.cut.amounts.coarse) t

theorem westMass_eq (t : ℝ) : westMass t = (1 - t) / 32768 := by
  have start : drainLive.state.cut.amounts.coarse.val = 8 := rfl
  have stop : drainEvent.state.cut.amounts.coarse.val = 0 := rfl
  simp [westMass, tickAmount, amountValue, decodedAmount, start, stop]
  ring

theorem westCurrent_eq (z : ℂ) : westCurrent z = ⟨z.re / 32768, 0⟩ := by
  change (RT0Repair.decodeFaces drainWest).onSquare TargetGap.unitSquare z = _
  have faces : RT0Repair.decodeFaces drainWest = ⟨0, 1 / 32768, 0, 0⟩ := by
    ext <;> change ((_ : ℤ) : ℝ) / RT0Repair.wordScale = _
    all_goals rw [RT0Repair.wordScale_eq]
    all_goals norm_num [drainWest]
  rw [faces]
  apply Complex.ext
  · simp [OldOptimum.Faces.onSquare, OldOptimum.Faces.parent, PhysicalRT0.ParentRT0.eval,
      TargetGap.unitSquare]; ring
  · simp [OldOptimum.Faces.onSquare, OldOptimum.Faces.parent, PhysicalRT0.ParentRT0.eval,
      TargetGap.unitSquare]

/-- The actual start, fire and close of this slab, its positive initial mass, and nonzero field. -/
theorem drain_slab :
    episode.start_rt0_episode drainInput = Aeneas.Std.Result.ok (.Ok drainLive) ∧
    episode.step_rt0_episode drainLive = Aeneas.Std.Result.ok (.Fired drainEvent) ∧
    episode.close_rt0_event drainEvent = Aeneas.Std.Result.ok (.Ok drainClosed) ∧
    0 < westMass 0 ∧ westMass 1 = 0 ∧ westCurrent (1 / 2) ≠ 0 := by
  refine ⟨drain_replay.1, drain_replay.2.1, drain_replay.2.2, ?_, ?_, ?_⟩
  · norm_num [westMass_eq]
  · norm_num [westMass_eq]
  · rw [westCurrent_eq]
    intro h
    have := congrArg Complex.re h
    norm_num at this

private theorem westCurrent_re_integrable : Integrable (fun z => (westCurrent z).re) westArea := by
  apply FrozenTrace.Square.integrable_cell
  simp only [westCurrent_eq]
  fun_prop

private theorem westCurrent_re_integral : (∫ z, (westCurrent z).re ∂westArea) = 1 / 65536 := by
  have h := TargetGap.unitSquare.integral_separated (fun x => x / 32768) (fun _ => 1)
  simp only [westCurrent_eq]
  norm_num [TargetGap.unitSquare, FrozenTrace.Square.right, FrozenTrace.Square.top,
    intervalIntegral.integral_div, integral_id] at h
  exact h

/-- The density may vary arbitrarily in space. Only the mass and momentum are specified
almost everywhere. Velocities use the two physical components of the decoded field. -/
structure Represents (mass : ℝ → ℝ) (current : ℝ → ℂ → ℂ)
    (density : ℝ → ℂ → ℝ) (velocity : ℝ → ℂ → ℂ) : Prop where
  nonneg : ∀ᵐ t ∂slabTime, ∀ᵐ z ∂westArea, 0 ≤ density t z
  mass_integrable : ∀ᵐ t ∂slabTime, Integrable (density t) westArea
  total : ∀ᵐ t ∂slabTime, ∫ z, density t z ∂westArea = mass t
  momentum : ∀ᵐ t ∂slabTime, ∀ᵐ z ∂westArea, density t z • velocity t z = current t z

def actionDensity (density : ℝ → ℂ → ℝ) (velocity : ℝ → ℂ → ℂ) (tz : ℝ × ℂ) : ℝ :=
  density tz.1 tz.2 * ‖velocity tz.1 tz.2‖ ^ 2

/-- Completing the square against a constant horizontal velocity gives the weighted
Cauchy–Schwarz lower bound without dividing by the density at a vacuum point. -/
private theorem spatial_bound (ρ : ℂ → ℝ) (v : ℂ → ℂ) (k : ℝ)
    (nonneg : ∀ᵐ z ∂westArea, 0 ≤ ρ z) (mass : Integrable ρ westArea)
    (current : ∀ᵐ z ∂westArea, ρ z • v z = westCurrent z)
    (energy : Integrable (fun z => ρ z * ‖v z‖ ^ 2) westArea) :
    2 * k * (1 / 65536) - k ^ 2 * (∫ z, ρ z ∂westArea) ≤
      ∫ z, ρ z * ‖v z‖ ^ 2 ∂westArea := by
  have estimate : ∀ᵐ z ∂westArea,
      2 * k * (westCurrent z).re - k ^ 2 * ρ z ≤ ρ z * ‖v z‖ ^ 2 := by
    filter_upwards [nonneg, current] with z hz hj
    rw [← hj, Complex.smul_re, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [mul_nonneg hz (sq_nonneg ((v z).re - k)),
      mul_nonneg hz (sq_nonneg (v z).im)]
  have bound := integral_mono_ae
    ((westCurrent_re_integrable.const_mul (2 * k)).sub (mass.const_mul (k ^ 2))) energy estimate
  simp only [Pi.sub_apply] at bound
  rw [integral_sub (westCurrent_re_integrable.const_mul (2 * k)) (mass.const_mul (k ^ 2)),
    integral_const_mul, integral_const_mul, westCurrent_re_integral] at bound
  exact bound

/-- Every spatial density and velocity realizing the held current and native masses on
almost every time slice has nonintegrable quadratic kinetic action on the unit slab. -/
theorem held_not_integrable {density : ℝ → ℂ → ℝ} {velocity : ℝ → ℂ → ℂ}
    (h : Represents westMass (fun _ => westCurrent) density velocity) :
    ¬ Integrable (actionDensity density velocity) (slabTime.prod westArea) := by
  intro energy
  have hi : Integrable (fun t : ℝ => (t - 1)⁻¹) slabTime := by
    apply (energy.integral_prod_left.const_mul (131072 : ℝ)).mono'
      (by fun_prop : Measurable (fun t : ℝ => (t - 1)⁻¹)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo,
      h.nonneg, h.mass_integrable, h.total, h.momentum, energy.prod_right_ae] with t ht hn hm hv hj he
    let k := 1 / (2 * (1 - t))
    have bound := spatial_bound (density t) (velocity t) k hn hm hj he
    rw [hv, westMass_eq] at bound
    have hd : 0 < 1 - t := sub_pos.mpr ht.2
    have simplify : 2 * k * (1 / 65536) - k ^ 2 * ((1 - t) / 32768) =
        (1 - t)⁻¹ / 131072 := by
      dsimp [k]
      field_simp [hd.ne']
      ring
    rw [simplify] at bound
    rw [Real.norm_eq_abs, abs_inv, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
    change (1 - t)⁻¹ ≤ 131072 * ∫ z, density t z * ‖velocity t z‖ ^ 2 ∂westArea
    linarith only [bound]
  have bad := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).2 hi
  simpa using (intervalIntegrable_sub_inv_iff.mp bad)

/-- For measurable action density the obstruction gives an infinite nonnegative integral. -/
theorem held_action_infinite {density : ℝ → ℂ → ℝ} {velocity : ℝ → ℂ → ℂ}
    (h : Represents westMass (fun _ => westCurrent) density velocity)
    (meas : AEStronglyMeasurable (actionDensity density velocity) (slabTime.prod westArea)) :
    (∫⁻ tz, ENNReal.ofReal (actionDensity density velocity tz) ∂slabTime.prod westArea) = ⊤ := by
  have hn : ∀ᵐ tz ∂slabTime.prod westArea, 0 ≤ meas.mk _ tz := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const meas.measurable_mk)).2
    filter_upwards [h.nonneg, Measure.ae_ae_of_ae_prod meas.ae_eq_mk] with t ht he
    filter_upwards [ht, he] with z hz heq
    rw [← heq]
    exact mul_nonneg hz (sq_nonneg _)
  have pos : 0 ≤ᵐ[slabTime.prod westArea] actionDensity density velocity := by
    filter_upwards [hn, meas.ae_eq_mk] with tz ht he
    exact he.symm ▸ ht
  rw [← lintegral_enorm_of_ae_nonneg pos]
  by_contra finite
  exact held_not_integrable h ⟨meas, lt_top_iff_ne_top.mpr finite⟩

/-- A second time profile for the same integrated slab flux. -/
def clock (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

def speed (t : ℝ) : ℝ := 6 * t * (1 - t)

theorem clock_derivative (t : ℝ) : HasDerivAt clock (speed t) t := by
  unfold clock speed
  apply (((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)).congr_deriv
  norm_num; ring

theorem clock_endpoints : clock 0 = 0 ∧ clock 1 = 1 := by norm_num [clock]

private theorem remaining_clock (t : ℝ) : 1 - clock t = (1 - t) ^ 2 * (1 + 2 * t) := by
  unfold clock
  ring

theorem clock_increasing : StrictMonoOn clock (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by unfold clock; fun_prop)
  intro t ht
  rw [interior_Icc] at ht
  rw [(clock_derivative t).deriv]
  exact mul_pos (mul_pos (by norm_num) ht.1) (sub_pos.mpr ht.2)

private theorem guarded_drain_eq (t : ℝ) : guardedAmountAt drainLive t = (2 + 2 * t) / 262144 := by
  have amount : drainLive.state.cut.amounts.lower_left.val = 2 := rfl
  have net : RT0Repair.netWord drainLive.state.repair.request.candidate.lower_left = -1 := by decide
  simp [guardedAmountAt, amountValue, decodedAmount, amount, net]
  ring

private theorem threshold_drain_eq : thresholdValue drainInput.threshold = 3 / 262144 := by
  have n : drainInput.threshold.numerator.val = 3 := rfl
  have d : drainInput.threshold.denominator.val = 1 := rfl
  norm_num [thresholdValue, amountValue, decodedAmount, n, d]

/-- Both time profiles first reach the retained threshold halfway through the firing slab. -/
theorem first_contact_half :
    guardedAmountAt drainLive (1 / 2) = thresholdValue drainInput.threshold ∧
    guardedAmountAt drainLive (clock (1 / 2)) = thresholdValue drainInput.threshold ∧
    ∀ t ∈ Ico (0 : ℝ) (1 / 2), guardedAmountAt drainLive t < thresholdValue drainInput.threshold ∧
      guardedAmountAt drainLive (clock t) < thresholdValue drainInput.threshold := by
  have fixed : clock (1 / 2) = 1 / 2 := by norm_num [clock]
  simp only [fixed, guarded_drain_eq, threshold_drain_eq]
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro t ht
  have early := clock_increasing (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1, by linarith [ht.2]⟩)
    (show 1 / 2 ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num) ht.2
  rw [fixed] at early
  constructor <;> linarith only [ht.2, early]

/-- Uniform west-cell density and its velocity for the alternative current. At the
empty right endpoint both velocity and current equal zero under Lean's total division. -/
def uniformDensity (t : ℝ) (_ : ℂ) : ℝ := westMass (clock t)

def retimedCurrent (t : ℝ) (z : ℂ) : ℂ := speed t • westCurrent z

def uniformVelocity (t : ℝ) (z : ℂ) : ℂ := (speed t / westMass (clock t)) • westCurrent z

private theorem mass_pos_before {t : ℝ} (ht : t ∈ Ico 0 1) : 0 < westMass (clock t) := by
  rw [westMass_eq, remaining_clock]
  positivity [sub_pos.mpr ht.2, ht.1]

theorem retimed_momentum {t : ℝ} (ht : t ∈ Icc 0 1) (z : ℂ) :
    uniformDensity t z • uniformVelocity t z = retimedCurrent t z := by
  rcases lt_or_eq_of_le ht.2 with h | rfl
  · have pos := mass_pos_before (show t ∈ Ico (0 : ℝ) 1 from ⟨ht.1, h⟩)
    rw [uniformDensity, uniformVelocity, smul_smul, retimedCurrent]
    congr 1
    field_simp
  · norm_num [uniformDensity, uniformVelocity, retimedCurrent, speed, clock, westMass_eq]

private theorem west_constant (a : ℝ) : (∫ _ : ℂ, a ∂westArea) = a := by
  have one : (∫ _ : ℂ, (1 : ℝ) ∂westArea) = 1 := by
    simpa [TargetGap.unitSquare] using TargetGap.unitSquare.integral_one
  simpa [one] using (integral_const_mul (μ := westArea) a (fun _ : ℂ => (1 : ℝ)))

/-- The native slice hypotheses are realized, even though their action diverges. -/
theorem held_represents :
    Represents westMass (fun _ => westCurrent) (fun t _ => westMass t)
      (fun t z => (westMass t)⁻¹ • westCurrent z) where
  nonneg := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    exact .of_forall fun _ => by rw [westMass_eq]; positivity [sub_pos.mpr ht.2]
  mass_integrable := .of_forall fun _ => FrozenTrace.Square.integrable_cell continuousOn_const
  total := .of_forall fun t => west_constant (westMass t)
  momentum := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    have pos : 0 < westMass t := by rw [westMass_eq]; positivity [sub_pos.mpr ht.2]
    exact .of_forall fun z => by rw [smul_smul, mul_inv_cancel₀ pos.ne', one_smul]

theorem retimed_represents :
    Represents (fun t => westMass (clock t)) retimedCurrent uniformDensity uniformVelocity where
  nonneg := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    exact .of_forall fun _ => (mass_pos_before ⟨ht.1.le, ht.2⟩).le
  mass_integrable := .of_forall fun _ => FrozenTrace.Square.integrable_cell continuousOn_const
  total := .of_forall fun t => west_constant (westMass (clock t))
  momentum := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    exact .of_forall fun z => retimed_momentum ⟨ht.1.le, ht.2.le⟩ z

/-- Pointwise continuity equation for the uniform lift and its time-dependent flux. -/
theorem retimed_continuity (t : ℝ) (z : ℂ) :
    HasDerivAt (fun u => uniformDensity u z) (-planarDivergence (retimedCurrent t) z) t := by
  let f : OldOptimum.Faces := ⟨0, speed t / 32768, 0, 0⟩
  have asRT : retimedCurrent t = f.onSquare TargetGap.unitSquare := by
    funext x
    rw [retimedCurrent, westCurrent_eq]
    apply Complex.ext
    · simp [f, OldOptimum.Faces.onSquare, OldOptimum.Faces.parent, PhysicalRT0.ParentRT0.eval,
        TargetGap.unitSquare]; ring
    · simp [f, OldOptimum.Faces.onSquare, OldOptimum.Faces.parent, PhysicalRT0.ParentRT0.eval,
        TargetGap.unitSquare]
  simp only [asRT, OldOptimum.Faces.onSquare_divergence, f, TargetGap.unitSquare,
    OldOptimum.Faces.net, sub_zero, sub_self, add_zero, div_one, uniformDensity, westMass_eq]
  apply (((clock_derivative t).const_sub 1).div_const 32768).congr_deriv
  ring

private def kineticFactor (t : ℝ) : ℝ := speed t ^ 2 / westMass (clock t)

private theorem action_factor (tz : ℝ × ℂ) :
    actionDensity uniformDensity uniformVelocity tz = kineticFactor tz.1 * ‖westCurrent tz.2‖ ^ 2 := by
  simp only [actionDensity, uniformDensity, uniformVelocity, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, kineticFactor]
  by_cases zero : westMass (clock tz.1) = 0
  · simp [zero]
  · field_simp

private theorem kineticFactor_bounds {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 ≤ kineticFactor t ∧ kineticFactor t ≤ 12 * 32768 := by
  have hd : 0 < 1 - t := sub_pos.mpr ht.2
  have hp : 0 < 1 + 2 * t := by linarith [ht.1]
  have ratio : kineticFactor t = 32768 * (36 * t ^ 2 / (1 + 2 * t)) := by
    rw [kineticFactor, westMass_eq, remaining_clock, speed]
    field_simp [hd.ne', hp.ne']
    ring
  rw [ratio]
  constructor
  · positivity
  · have compare : 36 * t ^ 2 / (1 + 2 * t) ≤ 12 := by
      apply (div_le_iff₀ hp).2
      nlinarith only [mul_nonneg hd.le (show 0 ≤ 3 * t + 1 by linarith [ht.1])]
    linarith only [compare]

private theorem kineticFactor_integrable : Integrable kineticFactor slabTime := by
  apply (integrableOn_const (C := (12 * 32768 : ℝ)) (s := Ioo (0 : ℝ) 1)
    (by simp [Real.volume_Ioo]) : Integrable (fun _ : ℝ => (12 * 32768 : ℝ)) slabTime).mono'
  · apply Measurable.aestronglyMeasurable
    unfold kineticFactor
    simp only [westMass_eq]
    unfold speed clock
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (kineticFactor_bounds ht).1]
    exact (kineticFactor_bounds ht).2

private theorem westCurrent_sq (z : ℂ) : ‖westCurrent z‖ ^ 2 = z.re ^ 2 / 32768 ^ 2 := by
  rw [westCurrent_eq, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

private theorem westCurrent_sq_integral : (∫ z, ‖westCurrent z‖ ^ 2 ∂westArea) =
    1 / (3 * 32768 ^ 2) := by
  have h := TargetGap.unitSquare.integral_separated (fun x => x ^ 2 / 32768 ^ 2) (fun _ => 1)
  simp only [westCurrent_sq]
  norm_num [TargetGap.unitSquare, FrozenTrace.Square.right, FrozenTrace.Square.top,
    intervalIntegral.integral_div, integral_pow] at h ⊢
  exact h

/-- The concrete alternative has finite space-time action, with a bound in decoded units. -/
theorem retimed_realization :
    Represents (fun t => westMass (clock t)) retimedCurrent uniformDensity uniformVelocity ∧
    Integrable (actionDensity uniformDensity uniformVelocity) (slabTime.prod westArea) ∧
    (∫ tz, actionDensity uniformDensity uniformVelocity tz ∂slabTime.prod westArea) ≤ 1 / 8192 := by
  have space : Integrable (fun z => ‖westCurrent z‖ ^ 2) westArea := by
    apply FrozenTrace.Square.integrable_cell
    simp only [westCurrent_sq]
    fun_prop
  have one : (∫ _ : ℝ, (12 * 32768 : ℝ) ∂slabTime) = 12 * 32768 := by
    norm_num [integral_const, slabTime, measureReal_restrict_apply_univ, Real.volume_real_Ioo]
  have hi : (∫ t, kineticFactor t ∂slabTime) ≤ (12 * 32768 : ℝ) := by
    rw [← one]
    apply integral_mono_ae kineticFactor_integrable (integrableOn_const (by simp [Real.volume_Ioo]))
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    exact (kineticFactor_bounds ht).2
  refine ⟨retimed_represents, ?_, ?_⟩
  · exact (kineticFactor_integrable.mul_prod space).congr (.of_forall fun tz => (action_factor tz).symm)
  · simp only [action_factor]
    rw [integral_prod_mul (μ := slabTime) (ν := westArea) kineticFactor
      (fun z => ‖westCurrent z‖ ^ 2), westCurrent_sq_integral]
    linarith only [hi]

private theorem speed_integral : (∫ t in (0 : ℝ)..1, speed t) = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => clock_derivative t)
    (show IntervalIntegrable speed volume 0 1 from (by unfold speed; fun_prop : Continuous speed).intervalIntegrable ..)]
  norm_num [clock]

/-- On each oriented side of all five installed cells, the retimed and held flux move
the same signed amount. The normal is constant over each face, so this also covers
every subsegment of length `length`, including either half of the coarse hanging face. -/
theorem face_transfer (cell : Cell) (side : OldOptimum.Side) (length : ℝ)
    (_segment : length ∈ Icc 0 (Reflection.square cell).side) :
    let faces := RT0BudgetGeometry.solutionFaces
      (RT0Repair.decodePatch drainLive.state.repair.request.candidate) cell
    (∫ t in (0 : ℝ)..1, speed t * (length * side.normal faces)) = length * side.normal faces := by
  dsimp only
  rw [intervalIntegral.integral_mul_const, speed_integral, one_mul]

end

end Navier.HangingFaceFluxSource.RT0Episode.FiniteAction
