import Navier.FreeSurfaceResponseCurl.VelocityMemory.Memory

/-! The prospective signed B5 interval, from one weak transpose candidate
and the incoming velocity alone. -/

namespace Navier.FreeSurfaceResponseCurl.VelocityMemory

open Aeneas Aeneas.Std Result
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NavierReciprocalGraphDecisionSource
open ReciprocalGraph
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

variable {ν ι : Type} [Fintype ν] [LinearOrder ν] [Fintype ι]

local notation "V" => Coordinates ν
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H

def heightReadout (obs : HeightObserver) (band : Band ι) : Z :=
  WithLp.toLp 2 (0, WithLp.toLp 2 (obs.weights band))

omit [LinearOrder ν] in
theorem height_readout (obs : HeightObserver) (p : Parameters) (band : Band ι) (z : Z) :
    inner ℝ (heightReadout obs band) z = obs.measure p band (heightPhases z.snd) := by
  rw [← obs.observe, (observer_normalization p band _ _).1]
  simp only [heightReadout, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    inner_zero_left, zero_add, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change z.snd i * obs.weights band i = obs.weights band i * z.snd i
  exact mul_comm _ _

omit [LinearOrder ν] in
/-- Applied to `source_selector_response_add`, the two exact signed physical
readings add with no cross term for either observer. -/
theorem height_readout_add (s : Metric V H) (obs : HeightObserver) (p : Parameters) (band : Band ι)
    (first second : Z) :
    let measure := fun z => obs.measure p band (heightPhases (s.unscale z).snd)
    measure (first + second) = measure first + measure second := by
  dsimp only
  have sum : s.unscale (first + second) = s.unscale first + s.unscale second := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [Metric.unscale, map_add]
  rw [← height_readout obs p band, ← height_readout obs p band, ← height_readout obs p band,
    sum, inner_add_right]

/-- The raw adjoint residual uses the inverse mass and inverse stiffness.
The velocity term uses the same exact forward LDLᵀ substitution as the
primal residual. -/
theorem weak_dual_norm_rows (slab : SlabCheck ν) (p : Parameters) (band : Band ι)
    (r : Z) (forward : V) (checked : rowMap slab.massLower forward = r.fst) :
    ‖dualRiesz (slab.metric p band) r‖ ^ 2 =
      (∑ i, forward i ^ 2 / slab.massPivots i) + ∑ h, r.snd h ^ 2 / phaseStiffness p band h := by
  let s := slab.metric p band
  have hScale (v : H) (i : PhaseIndex ι) : s.height v i = Real.sqrt (phaseStiffness p band i) * v i :=
    finiteMetric_height slab.massUpper slab.massPivots _ slab.massPivotsPos (phaseStiffness_pos p band) v i
  have inverse (v : H) (i : PhaseIndex ι) : s.height.symm v i = v i / Real.sqrt (phaseStiffness p band i) := by
    have coeff := congrArg (fun v : H => v i) (s.height.apply_symm_apply v)
    rw [hScale] at coeff
    apply (eq_div_iff (Real.sqrt_pos.2 (phaseStiffness_pos p band i)).ne').2
    simpa only [mul_comm (s.height.symm v i)] using coeff
  have adjoint : s.height.symm.toContinuousLinearMap.adjoint r.snd = s.height.symm r.snd := by
    apply ext_inner_left ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe]
    simp only [PiLp.inner_apply, inverse]
    refine Finset.sum_congr rfl fun h _ => ?_
    change r.snd h * (v h / Real.sqrt (phaseStiffness p band h)) =
      (r.snd h / Real.sqrt (phaseStiffness p band h)) * v h
    ring
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [dualRiesz, WithLp.toLp_fst, WithLp.toLp_snd]
  have kinetic : ‖s.dual r.fst‖ ^ 2 = ∑ i, forward i ^ 2 / slab.massPivots i :=
    finiteMetric_dual slab.massUpper slab.massPivots _ slab.massPivotsPos (phaseStiffness_pos p band)
      r.fst forward (slab.lowerMatch ▸ checked)
  change ‖s.dual r.fst‖ ^ 2 + ‖s.height.symm.toContinuousLinearMap.adjoint r.snd‖ ^ 2 = _
  rw [kinetic, adjoint, PiLp.norm_sq_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inverse, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (phaseStiffness_pos p band i).le]

theorem native_dual_budget (slab : SlabCheck ν) (p : Parameters) (band : Band ι)
    (r : Fin 2 → Z) (forward : Fin 2 → V)
    (checked : ∀ j, rowMap slab.massLower (forward j) = (r j).fst) :
    weakDualSquare (slab.metric p band) r =
      (4 / 3 : ℝ) * ((∑ i, forward 0 i ^ 2 / slab.massPivots i) +
          ∑ h, (r 0).snd h ^ 2 / phaseStiffness p band h) +
        4 * ((∑ i, forward 1 i ^ 2 / slab.massPivots i) +
          ∑ h, (r 1).snd h ^ 2 / phaseStiffness p band h) := by
  unfold weakDualSquare
  rw [weak_dual_norm_rows slab p band _ _ (checked 0), weak_dual_norm_rows slab p band _ _ (checked 1)]

omit [LinearOrder ν] in
private theorem squared_budget (s : Metric V H) (rhs : Fin 2 → Z) (residual : Fin 2 → Z)
    (rhsUpper dualUpper : ℝ) (source : weakSourceSquare s rhs ≤ rhsUpper)
    (dual : weakDualSquare s residual ≤ dualUpper) :
    weakSourceSquare s rhs * weakDualSquare s residual ≤ rhsUpper * dualUpper := by
  have nonneg : 0 ≤ weakDualSquare s residual := by unfold weakDualSquare; positivity
  exact mul_le_mul source dual nonneg ((weak_source_nonneg s rhs).trans source)

/-- Given outward bounds on the signed center and the two independently
checked squared norms, the captured classifier decides the physical
carry-minus-reset endpoint. No following forward stages are input. -/
theorem b5_prediction (slab : SlabCheck ν) (p : Parameters) (band : Band ι)
    (D : ℝ) (duration : 0 ≤ D) (trace : Trace ν (PhaseIndex ι)) (wind : Fin 2 → V)
    {κ : Type} (endpoint : StateWords ν κ) (prior : PhaseIndex ι → Option κ) (waves : WaveWords ν)
    (first second : Bool) (obs : HeightObserver) (dual : Fin 2 → Z) (check : BranchBounds)
    (lower upper : Std.I64) :
    let s := slab.metric p band
    let K := rowMap slab.viscosity
    let B := rowMap trace.matrix
    let carry := (sourceWords endpoint prior waves false false).decode
    let reset := (sourceWords endpoint prior waves first second).decode
    let rhs := initialVelocityRows s (carry.fst - reset.fst)
    let readout := heightReadout obs band
    let load := fun j => WithLp.toLp 2 (s.dual (wind j), (0 : H))
    let center := weakPair dual rhs
    let outcome := NavierReciprocalGraphDecisionSource.outcome lower.val upper.val HEIGHT_TOLERANCE_FM.val
    check.center.Contains center →
    4 * inner ℝ (carry.fst - reset.fst) (s.mass (carry.fst - reset.fst)) ≤ check.budgetUpper →
    weakDualSquare s (weakDualResidual s K B D readout dual) ≤ check.dualUpper →
    0 ≤ check.radius → check.budgetUpper * check.dualUpper ≤ check.radius ^ 2 →
    lower.val = ⌊check.interval.lower * 1000000000000000⌋ →
    upper.val = ⌈check.interval.upper * 1000000000000000⌉ →
    ∃ exactCarry exactReset,
      Stages (s.viscous K) (s.flux B) D (s.state carry) load exactCarry ∧
      Stages (s.viscous K) (s.flux B) D (s.state reset) load exactReset ∧
      let measure := fun (z : Z) => obs.measure p band (heightPhases (s.unscale z).snd)
      let difference := measure (exactCarry 1) - measure (exactReset 1)
      (Bounds.mk (metres lower) (metres upper)).Contains difference ∧
        classify lower upper HEIGHT_TOLERANCE_FM = ok outcome ∧ DecisionSound outcome difference := by
  intro s K B carry reset rhs readout load center answer hc hsrc hdual rnonneg rbound floor ceil
  have viscous : ∀ v, 0 ≤ inner ℝ v (K v) :=
    viscous_factor_nonnegative slab.viscousUpper K slab.viscousPivots slab.viscousPivotsNonneg slab.viscousMatch
  obtain ⟨exactCarry, carryStages, _⟩ := exact_stages_exists_unique (s.viscous K)
    (s.viscous_nonneg K viscous) (s.flux B) D duration (s.state carry) load
  obtain ⟨exactReset, resetStages, _⟩ := exact_stages_exists_unique (s.viscous K)
    (s.viscous_nonneg K viscous) (s.flux B) D duration (s.state reset) load
  let difference := fun j => s.unscale (exactCarry j - exactReset j)
  have weakRows : ∀ j, s.rawResidual K B D 0 (fun _ => 0) difference j = rhs j :=
    fun j => b5_weak_difference s K B D carry reset wind exactCarry exactReset rfl carryStages resetStages j
  have bound := weak_signed_remainder s K B D difference rhs readout dual duration viscous weakRows
  have source : weakSourceSquare s rhs ≤ check.budgetUpper := by
    rw [initial_velocity_square]
    exact hsrc
  have encloses : check.interval.Contains (inner ℝ readout (difference 1)) := by
    apply Bounds.inflate_contains hc _ rnonneg
    rw [show (center - inner ℝ readout (difference 1)) ^ 2 =
      (inner ℝ readout (difference 1) - center) ^ 2 by ring]
    exact bound.trans ((squared_budget s rhs _ _ _ source hdual).trans rbound)
  have exactBounds := Bounds.femtometres_contains encloses lower upper floor ceil
  have called : classify lower upper HEIGHT_TOLERANCE_FM = ok answer := classify_eq _ _ _
  have physical : inner ℝ readout (difference 1) =
      obs.measure p band (heightPhases (s.unscale (exactCarry 1)).snd) -
        obs.measure p band (heightPhases (s.unscale (exactReset 1)).snd) := by
    dsimp only [difference, readout]
    rw [unscale_sub, inner_sub_right, height_readout obs p band, height_readout obs p band]
  refine ⟨exactCarry, exactReset, carryStages, resetStages, ?_⟩
  dsimp only
  rw [← physical]
  exact ⟨exactBounds, called, classify_sound lower upper answer exactBounds called⟩

end
end Navier.FreeSurfaceResponseCurl.VelocityMemory
