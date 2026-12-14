import Navier.Semantics.DriftNearUniformWeakEnergy
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.Holder

/-! One positive-time implicit step on the original mixed-boundary slab. -/

namespace Navier.Semantics.DriftNearUniformImplicitStep

open Set MeasureTheory ContinuousLinearMap
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformSlab (SlabL2 inclusion traceAt)
open DriftNearUniformWeakEnergy (weakRhs)
open FreeSurfaceHilbertTimeRegularization (formPivot pivot pivot_apply)
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false

noncomputable section

/-- Multiplication by the actual frozen diffusivity on the physical slope space. -/
def fluxMap {h : ℝ} (K : Lp ℝ ∞ (depthMeasure h)) : SlabL2 h →L[ℝ] SlabL2 h :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (depthMeasure h) ∞ 2 2 K

theorem fluxMap_coe {h : ℝ} (K : Lp ℝ ∞ (depthMeasure h)) (z : SlabL2 h) :
    ⇑(fluxMap K z) =ᵐ[depthMeasure h] fun y => K y * z y := by
  simp only [fluxMap, ContinuousLinearMap.holderL_apply_apply]
  exact (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder K z

theorem fluxMap_norm_le {h B : ℝ} (K : Lp ℝ ∞ (depthMeasure h))
    (bound : ∀ᵐ y ∂depthMeasure h, ‖K y‖ ≤ B) (z : SlabL2 h) :
    ‖fluxMap K z‖ ≤ B * ‖z‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [fluxMap_coe K z, bound] with y flux hy
  rw [flux, norm_mul]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

theorem diffusion_inner {h : ℝ} (K : Lp ℝ ∞ (depthMeasure h)) (z w : SlabL2 h) :
    inner ℝ (fluxMap K z) w = ∫ y, (K y * z y) * w y ∂depthMeasure h := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fluxMap_coe K z] with y flux
  simp only [flux, RCLike.inner_apply, conj_trivial, mul_comm]

theorem diffusion_lower {h κ : ℝ} (K : Lp ℝ ∞ (depthMeasure h))
    (elliptic : ∀ᵐ y ∂depthMeasure h, κ ≤ K y) (z : SlabL2 h) :
    κ * ‖z‖ ^ 2 ≤ inner ℝ (fluxMap K z) z := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul, diffusion_inner]
  simp only [RCLike.inner_apply, conj_trivial]
  apply integral_mono_ae
  · exact ((Lp.memLp z).integrable_mul (Lp.memLp z)).const_mul κ
  · apply ((Lp.memLp (fluxMap K z)).integrable_mul (Lp.memLp z)).congr
    filter_upwards [fluxMap_coe K z] with y flux
    rw [Pi.mul_apply, flux]
  · filter_upwards [elliptic] with y hy
    calc
      κ * (z y * z y) ≤ K y * (z y * z y) := mul_le_mul_of_nonneg_right hy (mul_self_nonneg _)
      _ = (K y * z y) * z y := (mul_assoc _ _ _).symm

/-- The implicit form uses the original anchored velocity as its mass variable. -/
def stepForm {h : ℝ} (depth : 0 ≤ h) (K : Lp ℝ ∞ (depthMeasure h)) (τ : ℝ) :
    SlabL2 h →L[ℝ] StrongDual ℝ (SlabL2 h) :=
  τ⁻¹ • formPivot (inclusion h depth) +
    (pivot (ContinuousLinearMap.id ℝ (SlabL2 h))).comp (fluxMap K)

/-- The same inward flux sign as in the original weak evolution. -/
def stepLoad {h : ℝ} (depth : 0 ≤ h) (τ : ℝ) (x : SlabL2 h) (q : ℝ) :
    StrongDual ℝ (SlabL2 h) :=
  τ⁻¹ • pivot (inclusion h depth) x + q • traceAt h 0

theorem stepForm_apply {h : ℝ} (depth : 0 ≤ h) (K : Lp ℝ ∞ (depthMeasure h))
    (τ : ℝ) (z w : SlabL2 h) :
    stepForm depth K τ z w =
      τ⁻¹ * inner ℝ (inclusion h depth z) (inclusion h depth w) + inner ℝ (fluxMap K z) w := rfl

theorem stepLoad_apply {h : ℝ} (depth : 0 ≤ h) (τ : ℝ) (x w : SlabL2 h) (q : ℝ) :
    stepLoad depth τ x q w =
      τ⁻¹ * inner ℝ x (inclusion h depth w) + q * traceAt h 0 w := rfl

private theorem stepForm_coercive {h κ τ : ℝ} (depth : 0 ≤ h)
    (K : Lp ℝ ∞ (depthMeasure h)) (positive : 0 < κ) (step : 0 < τ)
    (elliptic : ∀ᵐ y ∂depthMeasure h, κ ≤ K y) : IsCoercive (stepForm depth K τ) := by
  refine ⟨κ, positive, fun z => ?_⟩
  rw [stepForm_apply, real_inner_self_eq_norm_sq, mul_assoc, ← pow_two]
  exact (diffusion_lower K elliptic z).trans
    (le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr step).le (sq_nonneg _)))

private def stepEquiv {h κ τ : ℝ} (depth : 0 ≤ h) (K : Lp ℝ ∞ (depthMeasure h))
    (positive : 0 < κ) (step : 0 < τ) (elliptic : ∀ᵐ y ∂depthMeasure h, κ ≤ K y) :
    SlabL2 h ≃L[ℝ] StrongDual ℝ (SlabL2 h) :=
  (stepForm_coercive depth K positive step elliptic).continuousLinearEquivOfBilin.trans
    (InnerProductSpace.toDual ℝ (SlabL2 h)).toContinuousLinearEquiv

private theorem stepEquiv_apply {h κ τ : ℝ} (depth : 0 ≤ h) (K : Lp ℝ ∞ (depthMeasure h))
    (positive : 0 < κ) (step : 0 < τ) (elliptic : ∀ᵐ y ∂depthMeasure h, κ ≤ K y)
    (z : SlabL2 h) : stepEquiv depth K positive step elliptic z = stepForm depth K τ z := by
  ext w
  exact (stepForm_coercive depth K positive step elliptic).continuousLinearEquivOfBilin_apply z w

/-- The solved physical slope for one frozen coefficient and prescribed flux. -/
def resolvent {h κ τ : ℝ} (depth : 0 ≤ h) (K : Lp ℝ ∞ (depthMeasure h))
    (positive : 0 < κ) (step : 0 < τ) (elliptic : ∀ᵐ y ∂depthMeasure h, κ ≤ K y)
    (x : SlabL2 h) (q : ℝ) : SlabL2 h :=
  (stepEquiv depth K positive step elliptic).symm (stepLoad depth τ x q)

theorem resolvent_spec {h κ τ : ℝ} (depth : 0 ≤ h) (K : Lp ℝ ∞ (depthMeasure h))
    (positive : 0 < κ) (step : 0 < τ) (elliptic : ∀ᵐ y ∂depthMeasure h, κ ≤ K y)
    (x : SlabL2 h) (q : ℝ) :
    stepForm depth K τ (resolvent depth K positive step elliptic x q) = stepLoad depth τ x q := by
  rw [← stepEquiv_apply depth K positive step elliptic]
  exact (stepEquiv depth K positive step elliptic).apply_symm_apply _

theorem resolvent_unique {h κ τ : ℝ} (depth : 0 ≤ h) (K : Lp ℝ ∞ (depthMeasure h))
    (positive : 0 < κ) (step : 0 < τ) (elliptic : ∀ᵐ y ∂depthMeasure h, κ ≤ K y)
    (x z : SlabL2 h) (q : ℝ) (equation : stepForm depth K τ z = stepLoad depth τ x q) :
    z = resolvent depth K positive step elliptic x q := by
  apply (stepEquiv depth K positive step elliptic).injective
  rw [stepEquiv_apply, stepEquiv_apply, equation, resolvent_spec]

theorem step_weak_iff {h τ : ℝ} (depth : 0 ≤ h) (K : Lp ℝ ∞ (depthMeasure h))
    (x z : SlabL2 h) (q : ℝ) :
    stepForm depth K τ z = stepLoad depth τ x q ↔
      ∀ w : SlabL2 h,
        τ⁻¹ * inner ℝ (inclusion h depth z - x) (inclusion h depth w) +
          inner ℝ (fluxMap K z) w = q * traceAt h 0 w := by
  constructor
  · intro equation w
    have tested := congrArg (fun f : StrongDual ℝ (SlabL2 h) => f w) equation
    rw [stepForm_apply, stepLoad_apply] at tested
    rw [inner_sub_left, mul_sub]
    linarith only [tested]
  · intro tested
    ext w
    rw [stepForm_apply, stepLoad_apply]
    have contact := tested w
    rw [inner_sub_left, mul_sub] at contact
    linarith only [contact]

/-- The same time pivot and flux action as in the compact-test weak equation. -/
theorem step_dual_balance {h τ : ℝ} (depth : 0 ≤ h) (K : Lp ℝ ∞ (depthMeasure h))
    (x z : SlabL2 h) (q : ℝ) (equation : stepForm depth K τ z = stepLoad depth τ x q) :
    τ⁻¹ • pivot (inclusion h depth) (inclusion h depth z - x) =
      weakRhs h (fun _ => q) (fun _ => fluxMap K z) 0 := by
  ext w
  have tested := (step_weak_iff depth K x z q).mp equation w
  change τ⁻¹ * inner ℝ (inclusion h depth z - x) (inclusion h depth w) =
    q * traceAt h 0 w - inner ℝ (fluxMap K z) w
  linarith only [tested]

/-- One implicit step exists uniquely for the physical coefficient and the
signed surface load, testing against every anchored slope. -/
theorem existsUnique_step {h κ τ : ℝ} (depth : 0 ≤ h) {K : ℝ → ℝ}
    (bounded : MemLp K ∞ (depthMeasure h)) (elliptic : ∀ᵐ y ∂depthMeasure h, κ ≤ K y)
    (positive : 0 < κ) (step : 0 < τ) (x : SlabL2 h) (q : ℝ) :
    ∃! z : SlabL2 h, ∀ w : SlabL2 h,
      τ⁻¹ * inner ℝ (inclusion h depth z - x) (inclusion h depth w) +
        (∫ y, (K y * z y) * w y ∂depthMeasure h) = q * traceAt h 0 w := by
  let coefficient := bounded.toLp K
  have same := bounded.coeFn_toLp
  have lower : ∀ᵐ y ∂depthMeasure h, κ ≤ coefficient y := by
    filter_upwards [elliptic, same] with y hy eq
    rwa [eq]
  have action (z w : SlabL2 h) :
      inner ℝ (fluxMap coefficient z) w = ∫ y, (K y * z y) * w y ∂depthMeasure h := by
    rw [diffusion_inner]
    apply integral_congr_ae
    filter_upwards [same] with y hy
    rw [hy]
  let z := resolvent depth coefficient positive step lower x q
  refine ⟨z, ?_, ?_⟩
  · intro w
    rw [← action]
    exact (step_weak_iff depth coefficient x z q).mp (resolvent_spec depth coefficient positive step lower x q) w
  · intro u tests
    apply resolvent_unique depth coefficient positive step lower x u q
    apply (step_weak_iff depth coefficient x u q).mpr
    intro w
    rw [action]
    exact tests w

theorem existsUnique_step_of_continuousOn {h κ B τ : ℝ} (depth : 0 ≤ h) {K : ℝ → ℝ}
    (continuous : ContinuousOn K (Icc 0 h)) (band : ∀ y ∈ Icc 0 h, K y ∈ Icc κ B)
    (positive : 0 < κ) (step : 0 < τ) (x : SlabL2 h) (q : ℝ) :
    ∃! z : SlabL2 h, ∀ w : SlabL2 h,
      τ⁻¹ * inner ℝ (inclusion h depth z - x) (inclusion h depth w) +
        (∫ y, (K y * z y) * w y ∂depthMeasure h) = q * traceAt h 0 w := by
  have inside : ∀ᵐ y ∂depthMeasure h, y ∈ Icc 0 h := ae_restrict_mem measurableSet_Icc
  have bounded : MemLp K ∞ (depthMeasure h) :=
    memLp_top_of_bound (continuous.aestronglyMeasurable measurableSet_Icc) B
      (inside.mono fun y hy => by rw [Real.norm_of_nonneg (positive.le.trans (band y hy).1)]; exact (band y hy).2)
  exact existsUnique_step depth bounded (inside.mono fun y hy => (band y hy).1) positive step x q

/-- The exact discrete energy identity retains the change in the physical state. -/
theorem step_energy_identity {h τ : ℝ} (depth : 0 ≤ h) (K : Lp ℝ ∞ (depthMeasure h))
    (step : 0 < τ) (x z : SlabL2 h) (q : ℝ) (equation : stepForm depth K τ z = stepLoad depth τ x q) :
    ‖inclusion h depth z‖ ^ 2 - ‖x‖ ^ 2 + ‖inclusion h depth z - x‖ ^ 2 +
      2 * τ * inner ℝ (fluxMap K z) z = 2 * τ * q * traceAt h 0 z := by
  have tested := congrArg (fun f : StrongDual ℝ (SlabL2 h) => f z) equation
  rw [stepForm_apply, stepLoad_apply, real_inner_self_eq_norm_sq] at tested
  have scaled := congrArg (fun r : ℝ => τ * r) tested
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ step.ne', one_mul] at scaled
  rw [norm_sub_sq_real]
  nlinarith only [scaled, real_inner_comm x (inclusion h depth z)]

/-- The original surface trace has squared operator norm equal to the physical depth. -/
theorem surface_norm_sq {h : ℝ} (depth : 0 ≤ h) : ‖traceAt h 0‖ ^ 2 = h := by
  let one : SlabL2 h := indicatorConstLp 2 (s := Icc 0 h) measurableSet_Icc (by finiteness) (1 : ℝ)
  have dualNorm : ‖innerSL ℝ one‖ = ‖one‖ := (InnerProductSpace.toDualMap ℝ (SlabL2 h)).norm_map one
  change ‖-innerSL ℝ one‖ ^ 2 = h
  rw [norm_neg, dualNorm, ← real_inner_self_eq_norm_sq]
  dsimp only [one]
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_self]
  change (volume.restrict (Icc (0 : ℝ) h)).real (Icc 0 h) = h
  rw [measureReal_restrict_apply measurableSet_Icc, inter_self, Real.volume_real_Icc_of_le depth, sub_zero]

/-- The surface action is bounded in the same physical slope norm. -/
theorem step_energy_bound {h κ τ : ℝ} (depth : 0 ≤ h) (K : Lp ℝ ∞ (depthMeasure h))
    (positive : 0 < κ) (step : 0 < τ) (elliptic : ∀ᵐ y ∂depthMeasure h, κ ≤ K y)
    (x z : SlabL2 h) (q : ℝ) (equation : stepForm depth K τ z = stepLoad depth τ x q) :
    ‖inclusion h depth z‖ ^ 2 + ‖inclusion h depth z - x‖ ^ 2 + τ * κ * ‖z‖ ^ 2 ≤
      ‖x‖ ^ 2 + τ * (h / κ) * q ^ 2 := by
  let a := |q| * ‖traceAt h 0‖
  have work : q * traceAt h 0 z ≤ a * ‖z‖ := calc
    _ ≤ |q * traceAt h 0 z| := le_abs_self _
    _ = |q| * |traceAt h 0 z| := abs_mul _ _
    _ ≤ |q| * (‖traceAt h 0‖ * ‖z‖) := mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using (traceAt h 0).le_opNorm z) (abs_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm
  have square : 0 ≤ (κ * ‖z‖ - a) ^ 2 / κ := div_nonneg (sq_nonneg _) positive.le
  have expansion : (κ * ‖z‖ - a) ^ 2 / κ = κ * ‖z‖ ^ 2 + a ^ 2 / κ - 2 * a * ‖z‖ := by
    field_simp
    ring
  rw [expansion] at square
  have young : 2 * (q * traceAt h 0 z) ≤ κ * ‖z‖ ^ 2 + a ^ 2 / κ := by
    linarith only [square, work]
  have exactSquare : a ^ 2 = q ^ 2 * ‖traceAt h 0‖ ^ 2 := by simp only [a, mul_pow, sq_abs]
  rw [exactSquare, surface_norm_sq depth] at young
  have scaledWork : 2 * τ * q * traceAt h 0 z ≤ τ * κ * ‖z‖ ^ 2 + τ * (h / κ) * q ^ 2 := calc
    _ = τ * (2 * (q * traceAt h 0 z)) := by ring
    _ ≤ τ * (κ * ‖z‖ ^ 2 + q ^ 2 * h / κ) := mul_le_mul_of_nonneg_left young step.le
    _ = _ := by ring
  have scaledDissipation := mul_le_mul_of_nonneg_left (diffusion_lower K elliptic z)
    (show 0 ≤ 2 * τ by positivity)
  have energy := step_energy_identity depth K step x z q equation
  nlinarith only [energy, scaledDissipation, scaledWork]

/-- Two steps with the same surface flux contract their physical velocity
difference and control its slope and velocity increment. -/
theorem step_same_flux_comparison {h κ τ : ℝ} (depth : 0 ≤ h)
    (K : Lp ℝ ∞ (depthMeasure h)) (step : 0 < τ) (elliptic : ∀ᵐ y ∂depthMeasure h, κ ≤ K y)
    (x y z w : SlabL2 h) (q : ℝ)
    (left : stepForm depth K τ z = stepLoad depth τ x q)
    (right : stepForm depth K τ w = stepLoad depth τ y q) :
    ‖inclusion h depth z - inclusion h depth w‖ ^ 2 +
      ‖(inclusion h depth z - inclusion h depth w) - (x - y)‖ ^ 2 +
      2 * τ * κ * ‖z - w‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have difference : stepForm depth K τ (z - w) = stepLoad depth τ (x - y) 0 := by
    rw [map_sub, left, right]
    simp only [stepLoad, map_sub, smul_sub, zero_smul, add_zero]
    abel
  have energy := step_energy_identity depth K step (x - y) (z - w) 0 difference
  rw [map_sub, mul_zero, zero_mul] at energy
  have scaledDissipation := mul_le_mul_of_nonneg_left (diffusion_lower K elliptic (z - w))
    (show 0 ≤ 2 * τ by positivity)
  nlinarith only [energy, scaledDissipation]

end
end Navier.Semantics.DriftNearUniformImplicitStep

/-- info: 'Navier.Semantics.DriftNearUniformImplicitStep.fluxMap_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitStep.fluxMap_coe

/-- info: 'Navier.Semantics.DriftNearUniformImplicitStep.diffusion_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitStep.diffusion_lower

/-- info: 'Navier.Semantics.DriftNearUniformImplicitStep.existsUnique_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitStep.existsUnique_step

/-- info: 'Navier.Semantics.DriftNearUniformImplicitStep.existsUnique_step_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitStep.existsUnique_step_of_continuousOn

/-- info: 'Navier.Semantics.DriftNearUniformImplicitStep.step_dual_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitStep.step_dual_balance

/-- info: 'Navier.Semantics.DriftNearUniformImplicitStep.step_energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitStep.step_energy_identity

/-- info: 'Navier.Semantics.DriftNearUniformImplicitStep.surface_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitStep.surface_norm_sq

/-- info: 'Navier.Semantics.DriftNearUniformImplicitStep.step_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitStep.step_energy_bound

/-- info: 'Navier.Semantics.DriftNearUniformImplicitStep.step_same_flux_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitStep.step_same_flux_comparison
