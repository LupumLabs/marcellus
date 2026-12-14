import Navier.Semantics.FreeSurfaceHilbertWeakEnergy
import Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions
import Navier.Semantics.FreeSurfaceWeakEnergy
import Navier.Semantics.FreeSurfaceModeWeakEnergy
import Navier.Semantics.FreeSurfaceEvolutionWeakSolution

/-! Bounded inclusion, signed energy and actual continuous trace controls. -/

namespace Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions

open Set Filter MeasureTheory FreeSurfaceHilbertTimeRegularization
open FreeSurfaceHilbertWeakEnergy FreeSurfaceHilbertTimeRegularizationRegressions
open scoped Topology ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem continuous_memL2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {u : ℝ → E} (continuous : Continuous u) :
    MemLp u 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
  exact MemLp.of_bound continuous.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => bound t ht)

private theorem constant_weak {W X : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (I : W →L[ℝ] X) {a b : ℝ} (hab : a < b) (v : W) :
    HasWeakTimeDerivative I a b (fun _ => v) (fun _ => 0) := by
  intro θ smooth _ support
  have atA : θ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : θ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc a b) => (smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    ((smooth.continuous_deriv (by norm_num)).intervalIntegrable a b)
  have integral : (∫ t, deriv θ t ∂timeMeasure a b) = 0 := by
    rw [timeMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      ftc, atA, atB, sub_self]
  rw [integral_smul_const, integral, zero_smul]
  simp

theorem constant_form_history_has_actual_weak_derivative {W X : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (I : W →L[ℝ] X) {a b : ℝ} (hab : a < b) (v : W) :
    HasWeakTimeDerivative I a b (fun _ => v) (fun _ => 0) :=
  constant_weak I hab v

theorem doubled_constant_has_original_weak_equation :
    HasWeakTimeDerivative doubleInclusion 0 1 (fun _ => (1 : ℝ)) (fun _ => 0) :=
  constant_weak doubleInclusion (by norm_num) 1

theorem doubled_constant_falsifies_unit_trace_estimate :
    ¬ ‖doubleInclusion (1 : ℝ)‖ ^ 2 ≤
      (((1 : ℝ) - 0)⁻¹ + 1) * (∫ _ in Icc (0 : ℝ) 1, ‖(1 : ℝ)‖ ^ 2) +
        ∫ _ in Icc (0 : ℝ) 1, ‖(0 : StrongDual ℝ ℝ)‖ ^ 2 := by
  norm_num [doubleInclusion_apply, Real.volume_real_Icc_of_le]

theorem doubled_constant_satisfies_actual_norm_trace_estimate :
    ‖doubleInclusion (1 : ℝ)‖ ^ 2 ≤
      (‖doubleInclusion‖ ^ 2 * ((1 : ℝ) - 0)⁻¹ + 1) *
        (∫ _ in Icc (0 : ℝ) 1, ‖(1 : ℝ)‖ ^ 2) +
        ∫ _ in Icc (0 : ℝ) 1, ‖(0 : StrongDual ℝ ℝ)‖ ^ 2 := by
  apply classical_interval_trace_bound doubleInclusion (by norm_num)
    (fun _ => (1 : ℝ)) (fun _ => 0) (fun _ => 0)
    (fun _ _ => hasDerivAt_const _ _) continuousOn_const
    (fun _ _ => map_zero _) (by norm_num : (0 : ℝ) ∈ Icc 0 1)

theorem signed_affine_energy_derivative (t : ℝ) :
    HasDerivAt (fun s : ℝ => ‖doubleInclusion (s • (-3 : ℝ))‖ ^ 2) (72 * t) t := by
  have derivative := classical_energy_derivative doubleInclusion (fun s => s • (-3 : ℝ)) (-3)
    (formPivot doubleInclusion (-3)) t
    (by simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const (-3 : ℝ)) rfl
  have evaluated : formPivot doubleInclusion (-3) (t • (-3 : ℝ)) = 36 * t := by
    rw [formPivot_apply, map_smul, inner_smul_right, real_inner_self_eq_norm_sq, doubleInclusion_apply]
    norm_num
    ring
  convert derivative using 1
  rw [evaluated]
  ring

theorem signed_affine_interval_energy_is_oriented {a b s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖doubleInclusion (t • (-3 : ℝ))‖ ^ 2 - ‖doubleInclusion (s • (-3 : ℝ))‖ ^ 2 =
      2 * ∫ x in s..t, formPivot doubleInclusion (-3) (x • (-3 : ℝ)) := by
  apply classical_energy_identity doubleInclusion (fun x => x • (-3 : ℝ))
    (fun _ => -3) (fun _ => formPivot doubleInclusion (-3))
    (fun x _ => by simpa only [one_smul, id_eq] using (hasDerivAt_id x).smul_const (-3 : ℝ))
    continuousOn_const (fun _ _ => rfl) hs ht

theorem signed_affine_has_actual_unique_continuous_trace {a b : ℝ} (hab : a < b) :
    HasWeakTimeDerivative doubleInclusion a b (fun t => t • (-3 : ℝ))
      (fun _ => formPivot doubleInclusion (-3)) ∧
    ∃ U : ℝ → ℝ, ContinuousOn U (Icc a b) ∧ EqOn U (fun t => -6 * t) (Icc a b) := by
  have weak := affine_form_history_has_actual_weak_derivative doubleInclusion hab (-3 : ℝ)
  refine ⟨weak, ?_⟩
  obtain ⟨U, continuousU, _, _, unique⟩ := weak_energy_representative doubleInclusion hab
    (continuous_memL2 (by fun_prop)) (memLp_const _) weak
  refine ⟨U, continuousU, (unique (fun t => -6 * t) (by fun_prop) ?_).symm⟩
  apply ae_of_all
  intro t
  change -6 * t = doubleInclusion (t • (-3 : ℝ))
  rw [doubleInclusion_apply]
  simp only [smul_eq_mul]
  ring

theorem null_endpoint_edit_keeps_trace_and_not_raw_value :
    let u := Function.update (fun t : ℝ => t • (-3 : ℝ)) 0 99
    HasWeakTimeDerivative doubleInclusion 0 1 u (fun _ => formPivot doubleInclusion (-3)) ∧
    u 0 = 99 ∧ ∃ U : ℝ → ℝ, ContinuousOn U (Icc 0 1) ∧
      (U =ᵐ[timeMeasure 0 1] fun t => doubleInclusion (u t)) ∧
      U 0 = 0 ∧ U 0 ≠ doubleInclusion (u 0) := by
  classical
  dsimp only
  let u := Function.update (fun t : ℝ => t • (-3 : ℝ)) 0 99
  have same : u =ᵐ[timeMeasure 0 1] fun t => t • (-3 : ℝ) := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with t ht
    exact Function.update_of_ne ht _ _
  have original := affine_form_history_has_actual_weak_derivative doubleInclusion (by norm_num : (0 : ℝ) < 1) (-3 : ℝ)
  have weak := original.congr doubleInclusion same.symm ae_eq_rfl
  obtain ⟨U, continuousU, aeU, _, unique⟩ := weak_energy_representative doubleInclusion (by norm_num : (0 : ℝ) < 1)
    ((continuous_memL2 (by fun_prop)).ae_eq same.symm) (memLp_const _) weak
  have trace : EqOn U (fun t => -6 * t) (Icc 0 1) := by
    apply (unique (fun t => -6 * t) (by fun_prop) ?_).symm
    filter_upwards [same] with t ht
    rw [ht, doubleInclusion_apply]
    simp only [smul_eq_mul]
    ring
  have atZero : U 0 = 0 := by simpa using trace (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  refine ⟨weak, Function.update_self _ _ _, U, continuousU, aeU, atZero, ?_⟩
  rw [atZero]
  norm_num [u, doubleInclusion_apply]

theorem zero_inclusion_allows_distinct_raw_history_with_zero_trace {a b : ℝ} (hab : a < b) :
    HasWeakTimeDerivative (0 : ℝ →L[ℝ] ℝ) a b (fun t => t) (fun _ => 0) ∧
    ∃ U : ℝ → ℝ, ContinuousOn U (Icc a b) ∧ EqOn U 0 (Icc a b) := by
  have weak : HasWeakTimeDerivative (0 : ℝ →L[ℝ] ℝ) a b (fun t => t) (fun _ => 0) := by
    intro θ _ _ _
    simp [formPivot, pivot]
  refine ⟨weak, ?_⟩
  obtain ⟨U, continuousU, _, _, unique⟩ := weak_energy_representative (0 : ℝ →L[ℝ] ℝ) hab
    (continuous_memL2 continuous_id) (memLp_const _) weak
  exact ⟨U, continuousU, (unique 0 continuousOn_const (ae_of_all _ (fun _ => rfl))).symm⟩

theorem primary_mass_gram_specialization (p : FreeSurfaceHilbert.Point)
    (v w : FreeSurfaceHilbert.V p) (eta xi : FreeSurfaceCellCertificate.PhaseVector) :
    formPivot (FreeSurfaceStateSpace.stateInclusion p)
      (FreeSurfaceStateSpace.encodeForm p v eta) (FreeSurfaceStateSpace.encodeForm p w xi) =
      inner ℝ (FreeSurfaceHilbert.inclusion p v) (FreeSurfaceHilbert.inclusion p w) +
        FreeSurfacePhysical.kappa p.1 * inner ℝ eta xi := by
  rw [formPivot_apply, FreeSurfaceStateSpace.stateInclusion_encodeForm,
    FreeSurfaceStateSpace.stateInclusion_encodeForm, FreeSurfaceStateSpace.encodeState_inner]

/-- The primary trace coefficient follows from its proved inclusion bound. -/
theorem primary_classical_trace_from_generic (p : FreeSurfaceHilbert.Point)
    {a b t : ℝ} (hab : a < b) (v dv : ℝ → FreeSurfaceStateSpace.W p)
    (g : ℝ → StrongDual ℝ (FreeSurfaceStateSpace.W p))
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (hg : ContinuousOn g (Icc a b))
    (graph : ∀ x ∈ Icc a b, FreeSurfaceTimeRegularization.formPivot p (dv x) = g x)
    (ht : t ∈ Icc a b) :
    ‖FreeSurfaceStateSpace.stateInclusion p (v t)‖ ^ 2 ≤
      ((b - a)⁻¹ + 1) * (∫ x in Icc a b, ‖v x‖ ^ 2) +
        ∫ x in Icc a b, ‖g x‖ ^ 2 := by
  have actual := classical_interval_trace_bound (FreeSurfaceStateSpace.stateInclusion p) hab v dv g
    hv hg (fun x hx => by rw [primary_formPivot_specialization]; exact graph x hx) ht
  have contract : ‖FreeSurfaceStateSpace.stateInclusion p‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    simpa only [one_mul] using FreeSurfaceStateSpace.stateInclusion_norm p w
  have square : ‖FreeSurfaceStateSpace.stateInclusion p‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (FreeSurfaceStateSpace.stateInclusion p)]
  have coefficient : ‖FreeSurfaceStateSpace.stateInclusion p‖ ^ 2 * (b - a)⁻¹ + 1 ≤
      (b - a)⁻¹ + 1 := by
    have bound := mul_le_mul_of_nonneg_right square (inv_nonneg.mpr (sub_nonneg.mpr hab.le))
    linarith
  have nonnegative : 0 ≤ ∫ x in Icc a b, ‖v x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have monotone := mul_le_mul_of_nonneg_right coefficient nonnegative
  linarith

/-- Arbitrary primary form-dual data are handled by the generic weak-energy result. -/
theorem primary_weak_energy_from_generic (p : FreeSurfaceHilbert.Point)
    {a b : ℝ} (hab : a < b) {u : ℝ → FreeSurfaceStateSpace.W p}
    {g : ℝ → StrongDual ℝ (FreeSurfaceStateSpace.W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : FreeSurfaceTimeRegularization.HasWeakTimeDerivative p a b u g) :
    ∃ U : ℝ → FreeSurfaceStateSpace.X p, ContinuousOn U (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => FreeSurfaceStateSpace.stateInclusion p (u t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖U t‖ ^ 2 - ‖U s‖ ^ 2 =
        2 * ∫ x in s..t, g x (u x)) ∧
      (∀ V : ℝ → FreeSurfaceStateSpace.X p, ContinuousOn V (Icc a b) →
        (V =ᵐ[timeMeasure a b] fun t => FreeSurfaceStateSpace.stateInclusion p (u t)) →
          EqOn V U (Icc a b)) := by
  exact weak_energy_representative (FreeSurfaceStateSpace.stateInclusion p) hab hu hg
    ((primary_original_weak_identity_specialization p a b u g).mpr weak)

/-- Independently constructed primary representatives agree on the closed cell, including endpoints. -/
theorem generic_and_primary_representatives_agree_at_both_endpoints (p : FreeSurfaceHilbert.Point)
    {a b : ℝ} (hab : a < b) {u : ℝ → FreeSurfaceStateSpace.W p}
    {g : ℝ → StrongDual ℝ (FreeSurfaceStateSpace.W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : FreeSurfaceTimeRegularization.HasWeakTimeDerivative p a b u g) :
    ∃ U V : ℝ → FreeSurfaceStateSpace.X p,
      ContinuousOn U (Icc a b) ∧ ContinuousOn V (Icc a b) ∧
      (U =ᵐ[timeMeasure a b] fun t => FreeSurfaceStateSpace.stateInclusion p (u t)) ∧
      (V =ᵐ[timeMeasure a b] fun t => FreeSurfaceStateSpace.stateInclusion p (u t)) ∧
      EqOn U V (Icc a b) ∧ U a = V a ∧ U b = V b := by
  obtain ⟨U, cU, aeU, _, unique⟩ := primary_weak_energy_from_generic p hab hu hg weak
  obtain ⟨V, cV, aeV, _, _⟩ := FreeSurfaceWeakEnergy.weak_energy_representative p hab hu hg weak
  have same : EqOn U V (Icc a b) := (unique V cV aeV).symm
  exact ⟨U, V, cU, cV, aeU, aeV, same, same ⟨le_rfl, hab.le⟩, same ⟨hab.le, le_rfl⟩⟩

theorem unit_velocity_load_and_momentum_pullbacks (p : FreeSurfaceHilbert.Point)
    (k : FreeSurfaceModeFamily.Frequency) (unit : FreeSurfaceModeFamily.waveNumber k = 1)
    (r : StrongDual ℝ (FreeSurfaceHilbert.V p)) (v : FreeSurfaceModeFamily.V (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) :
    FreeSurfaceModeStateSpace.unitLoadPullback p k unit r v =
      r (FreeSurfaceModeFamily.formUnit p k unit v) ∧
    ‖FreeSurfaceModeStateSpace.unitLoadPullback p k unit r‖ = ‖r‖ ∧
    FreeSurfaceModeStateSpace.unitFormDualPullback p k unit (FreeSurfaceStateSpace.momentumInsert p r) =
      FreeSurfaceModeStateSpace.momentumInsert (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k (FreeSurfaceModeStateSpace.unitLoadPullback p k unit r) :=
  ⟨rfl, FreeSurfaceModeStateSpace.unitLoadPullback_norm p k unit r,
    FreeSurfaceModeStateSpace.momentumInsert_unit p k unit r⟩

/-- The actual primary evolution residual pulls back to the modal residual. -/
theorem unit_evolution_rhs_pullback (p : FreeSurfaceHilbert.Point)
    (k : FreeSurfaceModeFamily.Frequency) (unit : FreeSurfaceModeFamily.waveNumber k = 1)
    (f : ℝ → StrongDual ℝ (FreeSurfaceHilbert.V p))
    (u : ℝ → FreeSurfaceModeStateSpace.W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k) (t : ℝ) :
    FreeSurfaceModeStateSpace.unitFormDualPullback p k unit
      (FreeSurfaceEvolutionWeakSolution.evolutionRhs p f
        (fun s => FreeSurfaceModeStateSpace.formStateUnit p k unit (u s)) t) =
      FreeSurfaceModeWeakEnergy.evolutionRhs (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint p) k
        (fun s => FreeSurfaceModeStateSpace.unitLoadPullback p k unit (f s)) u t := by
  rw [FreeSurfaceEvolutionWeakSolution.evolutionRhs, FreeSurfaceModeWeakEnergy.evolutionRhs,
    map_sub, FreeSurfaceModeStateSpace.momentumInsert_unit, FreeSurfaceModeStateSpace.coupledForm_unit]

section PublicValueGuards

example {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (r : StrongDual ℝ W) (w : W) : dualEvaluation r w = r w := rfl

end PublicValueGuards

end
end Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions

noncomputable section
section PublicStatementGuards

open Set Filter MeasureTheory
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization
open Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions
open scoped Topology ENNReal RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000

universe u_1 u_2

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) (_v _w : _W),
      Eq.{1}
        (DFunLike.coe.{u_1 + 1, u_1 + 1, 1}
          (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) _v)
          _w)
        (Inner.inner.{0, u_2} Real (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _v)
          (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I _w)) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.formPivot_apply

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) (_v : _W),
      LE.le.{0}
        (Norm.norm.{u_1}
          (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) _v))
        (HMul.hMul.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{max u_1 u_2} _I) (OfNat.ofNat.{0} (nat_lit 2)))
          (Norm.norm.{u_1} _v)) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.formPivot_norm_le

example :
    ∀ {_W : Type u_1} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      (_r : StrongDual.{0, u_1} Real _W) (_v : _W),
      LE.le.{0} (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2)) (abs.{0} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} _r _v)))
        (HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _v) (OfNat.ofNat.{0} (nat_lit 2)))
          (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} _r) (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dual_action_young

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) (_v : Real → _W) (_v' : _W)
      (_g : StrongDual.{0, u_1} Real _W) (_t : Real),
      HasDerivAt.{0, u_1} _v _v' _t →
        Eq.{u_1 + 1}
            (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) _v')
            _g →
          HasDerivAt.{0, 0}
            (fun (_s : Real) =>
              HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_v _s)))
                (OfNat.ofNat.{0} (nat_lit 2)))
            (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2)) (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} _g (_v _t))) _t :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.classical_energy_derivative

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b _s _t : Real} (_v _dv : Real → _W)
      (_g : Real → StrongDual.{0, u_1} Real _W),
      (∀ (_x : Real), Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _x → HasDerivAt.{0, u_1} _v (_dv _x) _x) →
        ContinuousOn.{0, u_1} _g (Set.Icc.{0} _a _b) →
          (∀ (_x : Real),
              Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _x →
                Eq.{u_1 + 1}
                  (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                    (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) (_dv _x))
                  (_g _x)) →
            Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _s →
              Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                Eq.{1}
                  (HSub.hSub.{0, 0, 0}
                    (HPow.hPow.{0, 0, 0}
                      (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_v _t)))
                      (OfNat.ofNat.{0} (nat_lit 2)))
                    (HPow.hPow.{0, 0, 0}
                      (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_v _s)))
                      (OfNat.ofNat.{0} (nat_lit 2))))
                  (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2))
                    (intervalIntegral.{0} (fun (_x : Real) => DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (_g _x) (_v _x)) _s _t
                      MeasureTheory.MeasureSpace.volume.{0})) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.classical_energy_identity

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b _s _t : Real} (_v _dv : Real → _W)
      (_g : Real → StrongDual.{0, u_1} Real _W),
      (∀ (_x : Real), Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _x → HasDerivAt.{0, u_1} _v (_dv _x) _x) →
        ContinuousOn.{0, u_1} _g (Set.Icc.{0} _a _b) →
          (∀ (_x : Real),
              Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _x →
                Eq.{u_1 + 1}
                  (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                    (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) (_dv _x))
                  (_g _x)) →
            Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _s →
              Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                LE.le.{0}
                  (abs.{0}
                    (HSub.hSub.{0, 0, 0}
                      (HPow.hPow.{0, 0, 0}
                        (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_v _t)))
                        (OfNat.ofNat.{0} (nat_lit 2)))
                      (HPow.hPow.{0, 0, 0}
                        (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_v _s)))
                        (OfNat.ofNat.{0} (nat_lit 2)))))
                  (MeasureTheory.integral.{0, 0}
                    (MeasureTheory.Measure.restrict.{0} MeasureTheory.MeasureSpace.volume.{0} (Set.Icc.{0} _a _b))
                    fun (_x : Real) =>
                    HAdd.hAdd.{0, 0, 0} (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} (_v _x)) (OfNat.ofNat.{0} (nat_lit 2)))
                      (HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} (_g _x)) (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.classical_energy_variation_bound

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b _t : Real},
      LT.lt.{0} _a _b →
        ∀ (_v _dv : Real → _W) (_g : Real → StrongDual.{0, u_1} Real _W),
          (∀ (_x : Real), Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _x → HasDerivAt.{0, u_1} _v (_dv _x) _x) →
            ContinuousOn.{0, u_1} _g (Set.Icc.{0} _a _b) →
              (∀ (_x : Real),
                  Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _x →
                    Eq.{u_1 + 1}
                      (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) (_dv _x))
                      (_g _x)) →
                Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                  LE.le.{0}
                    (HPow.hPow.{0, 0, 0}
                      (Norm.norm.{u_2} (DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_v _t)))
                      (OfNat.ofNat.{0} (nat_lit 2)))
                    (HAdd.hAdd.{0, 0, 0}
                      (HMul.hMul.{0, 0, 0}
                        (HAdd.hAdd.{0, 0, 0}
                          (HMul.hMul.{0, 0, 0}
                            (HPow.hPow.{0, 0, 0} (Norm.norm.{max u_1 u_2} _I) (OfNat.ofNat.{0} (nat_lit 2)))
                            (Inv.inv.{0} (HSub.hSub.{0, 0, 0} _b _a)))
                          (OfNat.ofNat.{0} (nat_lit 1)))
                        (MeasureTheory.integral.{0, 0}
                          (MeasureTheory.Measure.restrict.{0} MeasureTheory.MeasureSpace.volume.{0} (Set.Icc.{0} _a _b))
                          fun (_x : Real) => HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} (_v _x)) (OfNat.ofNat.{0} (nat_lit 2))))
                      (MeasureTheory.integral.{0, 0}
                        (MeasureTheory.Measure.restrict.{0} MeasureTheory.MeasureSpace.volume.{0} (Set.Icc.{0} _a _b))
                        fun (_x : Real) => HPow.hPow.{0, 0, 0} (Norm.norm.{u_1} (_g _x)) (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.classical_interval_trace_bound

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ (_u : Real → _W) (_U _V : Real → _X),
          ContinuousOn.{0, u_2} _U (Set.Icc.{0} _a _b) →
            ContinuousOn.{0, u_2} _V (Set.Icc.{0} _a _b) →
              (Filter.EventuallyEq.{0, u_2}
                  (MeasureTheory.ae.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) _U
                  fun (_t : Real) => DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_u _t)) →
                (Filter.EventuallyEq.{0, u_2}
                    (MeasureTheory.ae.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) _V
                    fun (_t : Real) => DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_u _t)) →
                  Set.EqOn.{0, u_2} _U _V (Set.Icc.{0} _a _b) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.continuous_representative_unique

example :
    {_W : Type u_1} →
      [_inst : NormedAddCommGroup.{u_1} _W] →
        [_inst_1 : InnerProductSpace.{0, u_1} Real _W] →
          ContinuousLinearMap.{0, 0, u_1, u_1} (RingHom.id.{0} Real) (StrongDual.{0, u_1} Real _W)
            (ContinuousLinearMap.{0, 0, u_1, 0} (RingHom.id.{0} Real) _W Real) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dualEvaluation

example :
    ∀ {_W : Type u_1} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      (_μ : MeasureTheory.Measure.{0} Real) (_u : Real → _W) (_g : Real → StrongDual.{0, u_1} Real _W),
      MeasureTheory.MemLp.{0, u_1} _u (OfNat.ofNat.{0} (nat_lit 2)) _μ →
        MeasureTheory.MemLp.{0, u_1} _g (OfNat.ofNat.{0} (nat_lit 2)) _μ →
          MeasureTheory.MemLp.{0, 0} (fun (_t : Real) => DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (_g _t) (_u _t))
            (OfNat.ofNat.{0} (nat_lit 1)) _μ :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dual_action_memL1

example :
    ∀ {_W : Type u_1} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      (_μ : MeasureTheory.Measure.{0} Real) (_u : Real → _W) (_g : Real → StrongDual.{0, u_1} Real _W),
      MeasureTheory.MemLp.{0, u_1} _u (OfNat.ofNat.{0} (nat_lit 2)) _μ →
        MeasureTheory.MemLp.{0, u_1} _g (OfNat.ofNat.{0} (nat_lit 2)) _μ →
          MeasureTheory.Integrable.{0, 0} (fun (_t : Real) => DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (_g _t) (_u _t)) _μ :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dual_action_integrable

example :
    ∀ {_W : Type u_1} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      (_μ : MeasureTheory.Measure.{0} Real) (_v : Nat → Real → _W) (_h : Nat → Real → StrongDual.{0, u_1} Real _W) (_u : Real → _W)
      (_g : Real → StrongDual.{0, u_1} Real _W),
      (∀ (_n : Nat), MeasureTheory.MemLp.{0, u_1} (_v _n) (OfNat.ofNat.{0} (nat_lit 2)) _μ) →
        (∀ (_n : Nat), MeasureTheory.MemLp.{0, u_1} (_h _n) (OfNat.ofNat.{0} (nat_lit 2)) _μ) →
          MeasureTheory.MemLp.{0, u_1} _u (OfNat.ofNat.{0} (nat_lit 2)) _μ →
            MeasureTheory.MemLp.{0, u_1} _g (OfNat.ofNat.{0} (nat_lit 2)) _μ →
              Filter.Tendsto.{0, 0}
                  (fun (_n : Nat) =>
                    MeasureTheory.eLpNorm.{0, u_1} (HSub.hSub.{u_1, u_1, u_1} (_v _n) _u) (OfNat.ofNat.{0} (nat_lit 2)) _μ)
                  Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) →
                Filter.Tendsto.{0, 0}
                    (fun (_n : Nat) =>
                      MeasureTheory.eLpNorm.{0, u_1} (HSub.hSub.{u_1, u_1, u_1} (_h _n) _g) (OfNat.ofNat.{0} (nat_lit 2)) _μ)
                    Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) →
                  Filter.Tendsto.{0, 0}
                    (fun (_n : Nat) =>
                      MeasureTheory.eLpNorm.{0, 0}
                        (fun (_t : Real) =>
                          HSub.hSub.{0, 0, 0} (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (_h _n _t) (_v _n _t))
                            (DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (_g _t) (_u _t)))
                        (OfNat.ofNat.{0} (nat_lit 1)) _μ)
                    Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dual_action_L1_tendsto

example :
    ∀ {_a _b _s _t : Real},
      Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _s →
        Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
          ∀ (_f : Real → Real),
            Eq.{1} (intervalIntegral.{0} (fun (_x : Real) => _f _x) _s _t MeasureTheory.MeasureSpace.volume.{0})
              (HSub.hSub.{0, 0, 0}
                (MeasureTheory.integral.{0, 0}
                  (MeasureTheory.Measure.restrict.{0}
                    (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) (Set.Ioc.{0} _s _t))
                  fun (_x : Real) => _f _x)
                (MeasureTheory.integral.{0, 0}
                  (MeasureTheory.Measure.restrict.{0}
                    (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) (Set.Ioc.{0} _t _s))
                  fun (_x : Real) => _f _x)) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.interval_integral_restrict

example :
    ∀ {_a _b _s _t : Real} (_f : Nat → Real → Real) (_f0 : Real → Real),
      (∀ (_n : Nat),
          MeasureTheory.MemLp.{0, 0} (_f _n) (OfNat.ofNat.{0} (nat_lit 1))
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) →
        MeasureTheory.MemLp.{0, 0} _f0 (OfNat.ofNat.{0} (nat_lit 1))
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
          Filter.Tendsto.{0, 0}
              (fun (_n : Nat) =>
                MeasureTheory.eLpNorm.{0, 0} (HSub.hSub.{0, 0, 0} (_f _n) _f0) (OfNat.ofNat.{0} (nat_lit 1))
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
              Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) →
            Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _s →
              Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                Filter.Tendsto.{0, 0}
                  (fun (_n : Nat) =>
                    intervalIntegral.{0} (fun (_x : Real) => _f _n _x) _s _t MeasureTheory.MeasureSpace.volume.{0})
                  Filter.atTop.{0}
                  (nhds.{0} (intervalIntegral.{0} (fun (_x : Real) => _f0 _x) _s _t MeasureTheory.MeasureSpace.volume.{0})) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.interval_integral_tendsto_of_L1

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ (_v _dv : Nat → Real → _W) (_h : Nat → Real → StrongDual.{0, u_1} Real _W),
          (∀ (_n : Nat) (_t : Real), Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t → HasDerivAt.{0, u_1} (_v _n) (_dv _n _t) _t) →
            (∀ (_n : Nat), ContinuousOn.{0, u_1} (_h _n) (Set.Icc.{0} _a _b)) →
              (∀ (_n : Nat) (_t : Real),
                  Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                    Eq.{u_1 + 1}
                      (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) (_dv _n _t))
                      (_h _n _t)) →
                ∀
                  (_hv :
                    ∀ (_n : Nat),
                      MeasureTheory.MemLp.{0, u_1} (_v _n) (OfNat.ofNat.{0} (nat_lit 2))
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                  (_hh :
                    ∀ (_n : Nat),
                      MeasureTheory.MemLp.{0, u_1} (_h _n) (OfNat.ofNat.{0} (nat_lit 2))
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)),
                  (CauchySeq.{u_1, 0} fun (_n : Nat) => MeasureTheory.MemLp.toLp.{0, u_1} (_v _n) (_hv _n)) →
                    (CauchySeq.{u_1, 0} fun (_n : Nat) => MeasureTheory.MemLp.toLp.{0, u_1} (_h _n) (_hh _n)) →
                      UniformCauchySeqOn.{0, u_2, 0}
                        (fun (_n : Nat) (_t : Real) => DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_v _n _t))
                        Filter.atTop.{0} (Set.Icc.{0} _a _b) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.graph_uniformCauchy_of_L2Cauchy

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X] [CompleteSpace.{u_2} _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ (_v _dv : Nat → Real → _W) (_h : Nat → Real → StrongDual.{0, u_1} Real _W) (_u : Real → _W)
          (_g : Real → StrongDual.{0, u_1} Real _W),
          (∀ (_n : Nat) (_t : Real), Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t → HasDerivAt.{0, u_1} (_v _n) (_dv _n _t) _t) →
            (∀ (_n : Nat), ContinuousOn.{0, u_1} (_h _n) (Set.Icc.{0} _a _b)) →
              (∀ (_n : Nat) (_t : Real),
                  Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                    Eq.{u_1 + 1}
                      (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) (_dv _n _t))
                      (_h _n _t)) →
                (∀ (_n : Nat),
                    MeasureTheory.MemLp.{0, u_1} (_v _n) (OfNat.ofNat.{0} (nat_lit 2))
                      (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) →
                  (∀ (_n : Nat),
                      MeasureTheory.MemLp.{0, u_1} (_h _n) (OfNat.ofNat.{0} (nat_lit 2))
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) →
                    MeasureTheory.MemLp.{0, u_1} _u (OfNat.ofNat.{0} (nat_lit 2))
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
                      MeasureTheory.MemLp.{0, u_1} _g (OfNat.ofNat.{0} (nat_lit 2))
                          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
                        Filter.Tendsto.{0, 0}
                            (fun (_n : Nat) =>
                              MeasureTheory.eLpNorm.{0, u_1} (HSub.hSub.{u_1, u_1, u_1} (_v _n) _u)
                                (OfNat.ofNat.{0} (nat_lit 2))
                                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                            Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) →
                          Filter.Tendsto.{0, 0}
                              (fun (_n : Nat) =>
                                MeasureTheory.eLpNorm.{0, u_1} (HSub.hSub.{u_1, u_1, u_1} (_h _n) _g)
                                  (OfNat.ofNat.{0} (nat_lit 2))
                                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                              Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) →
                            Exists.{u_2 + 1} fun (_U : Real → _X) =>
                              And (ContinuousOn.{0, u_2} _U (Set.Icc.{0} _a _b))
                                (TendstoUniformlyOn.{0, u_2, 0}
                                  (fun (_n : Nat) (_t : Real) =>
                                    DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_v _n _t))
                                  _U Filter.atTop.{0} (Set.Icc.{0} _a _b)) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.uniform_limit_of_graph_approximation

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real} (_v : Nat → Real → _W) (_u : Real → _W)
      (_U : Real → _X),
      (∀ (_n : Nat),
          MeasureTheory.MemLp.{0, u_1} (_v _n) (OfNat.ofNat.{0} (nat_lit 2))
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) →
        MeasureTheory.MemLp.{0, u_1} _u (OfNat.ofNat.{0} (nat_lit 2))
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
          Filter.Tendsto.{0, 0}
              (fun (_n : Nat) =>
                MeasureTheory.eLpNorm.{0, u_1} (HSub.hSub.{u_1, u_1, u_1} (_v _n) _u) (OfNat.ofNat.{0} (nat_lit 2))
                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
              Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) →
            TendstoUniformlyOn.{0, u_2, 0}
                (fun (_n : Nat) (_t : Real) => DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_v _n _t)) _U
                Filter.atTop.{0} (Set.Icc.{0} _a _b) →
              Filter.EventuallyEq.{0, u_2}
                (MeasureTheory.ae.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) _U
                fun (_t : Real) => DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_u _t) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.uniform_limit_ae_of_L2

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X] [CompleteSpace.{u_2} _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ (_v _dv : Nat → Real → _W) (_h : Nat → Real → StrongDual.{0, u_1} Real _W) (_u : Real → _W)
          (_g : Real → StrongDual.{0, u_1} Real _W),
          (∀ (_n : Nat) (_t : Real), Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t → HasDerivAt.{0, u_1} (_v _n) (_dv _n _t) _t) →
            (∀ (_n : Nat), ContinuousOn.{0, u_1} (_h _n) (Set.Icc.{0} _a _b)) →
              (∀ (_n : Nat) (_t : Real),
                  Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                    Eq.{u_1 + 1}
                      (DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1}
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{u_1, u_2} _I) (_dv _n _t))
                      (_h _n _t)) →
                (∀ (_n : Nat),
                    MeasureTheory.MemLp.{0, u_1} (_v _n) (OfNat.ofNat.{0} (nat_lit 2))
                      (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) →
                  (∀ (_n : Nat),
                      MeasureTheory.MemLp.{0, u_1} (_h _n) (OfNat.ofNat.{0} (nat_lit 2))
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) →
                    MeasureTheory.MemLp.{0, u_1} _u (OfNat.ofNat.{0} (nat_lit 2))
                        (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
                      MeasureTheory.MemLp.{0, u_1} _g (OfNat.ofNat.{0} (nat_lit 2))
                          (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
                        Filter.Tendsto.{0, 0}
                            (fun (_n : Nat) =>
                              MeasureTheory.eLpNorm.{0, u_1} (HSub.hSub.{u_1, u_1, u_1} (_v _n) _u)
                                (OfNat.ofNat.{0} (nat_lit 2))
                                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                            Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) →
                          Filter.Tendsto.{0, 0}
                              (fun (_n : Nat) =>
                                MeasureTheory.eLpNorm.{0, u_1} (HSub.hSub.{u_1, u_1, u_1} (_h _n) _g)
                                  (OfNat.ofNat.{0} (nat_lit 2))
                                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                              Filter.atTop.{0} (nhds.{0} (OfNat.ofNat.{0} (nat_lit 0))) →
                            Exists.{u_2 + 1} fun (_U : Real → _X) =>
                              And (ContinuousOn.{0, u_2} _U (Set.Icc.{0} _a _b))
                                (And
                                  (Filter.EventuallyEq.{0, u_2}
                                    (MeasureTheory.ae.{0, 0}
                                      (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                                    _U fun (_t : Real) => DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_u _t))
                                  (And
                                    (∀ (_s : Real),
                                      Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _s →
                                        ∀ (_t : Real),
                                          Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                                            Eq.{1}
                                              (HSub.hSub.{0, 0, 0}
                                                (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (_U _t)) (OfNat.ofNat.{0} (nat_lit 2)))
                                                (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (_U _s)) (OfNat.ofNat.{0} (nat_lit 2))))
                                              (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2))
                                                (intervalIntegral.{0}
                                                  (fun (_x : Real) => DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (_g _x) (_u _x)) _s _t
                                                  MeasureTheory.MeasureSpace.volume.{0})))
                                    (∀ (_V : Real → _X),
                                      ContinuousOn.{0, u_2} _V (Set.Icc.{0} _a _b) →
                                        (Filter.EventuallyEq.{0, u_2}
                                            (MeasureTheory.ae.{0, 0}
                                              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                                            _V fun (_t : Real) =>
                                            DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_u _t)) →
                                          Set.EqOn.{0, u_2} _V _U (Set.Icc.{0} _a _b)))) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.energy_representative_of_graph_approximation

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X] [CompleteSpace.{u_1} _W]
      [CompleteSpace.{u_2} _X] (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ {_u : Real → _W} {_g : Real → StrongDual.{0, u_1} Real _W},
          MeasureTheory.MemLp.{0, u_1} _u (OfNat.ofNat.{0} (nat_lit 2))
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
            MeasureTheory.MemLp.{0, u_1} _g (OfNat.ofNat.{0} (nat_lit 2))
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
              Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b _u _g →
                Exists.{u_2 + 1} fun (_U : Real → _X) =>
                  And (ContinuousOn.{0, u_2} _U (Set.Icc.{0} _a _b))
                    (And
                      (Filter.EventuallyEq.{0, u_2}
                        (MeasureTheory.ae.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) _U
                        fun (_t : Real) => DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_u _t))
                      (And
                        (∀ (_s : Real),
                          Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _s →
                            ∀ (_t : Real),
                              Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                                Eq.{1}
                                  (HSub.hSub.{0, 0, 0}
                                    (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (_U _t)) (OfNat.ofNat.{0} (nat_lit 2)))
                                    (HPow.hPow.{0, 0, 0} (Norm.norm.{u_2} (_U _s)) (OfNat.ofNat.{0} (nat_lit 2))))
                                  (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2))
                                    (intervalIntegral.{0} (fun (_x : Real) => DFunLike.coe.{u_1 + 1, u_1 + 1, 1} (_g _x) (_u _x))
                                      _s _t MeasureTheory.MeasureSpace.volume.{0})))
                        (∀ (_V : Real → _X),
                          ContinuousOn.{0, u_2} _V (Set.Icc.{0} _a _b) →
                            (Filter.EventuallyEq.{0, u_2}
                                (MeasureTheory.ae.{0, 0}
                                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                                _V fun (_t : Real) => DFunLike.coe.{max (u_1 + 1) (u_2 + 1), u_1 + 1, u_2 + 1} _I (_u _t)) →
                              Set.EqOn.{0, u_2} _V _U (Set.Icc.{0} _a _b)))) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergy.weak_energy_representative

example :
    ∀ {_W : Type u_1} {_X : Type u_2} [_inst : NormedAddCommGroup.{u_1} _W] [_inst_1 : InnerProductSpace.{0, u_1} Real _W]
      [_inst_2 : NormedAddCommGroup.{u_2} _X] [_inst_3 : InnerProductSpace.{0, u_2} Real _X]
      (_I : ContinuousLinearMap.{0, 0, u_1, u_2} (RingHom.id.{0} Real) _W _X) {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ (_v : _W),
          Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{u_1, u_2} _I _a _b (fun (_x : Real) => _v)
            fun (_x : Real) => OfNat.ofNat.{u_1} (nat_lit 0) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.constant_form_history_has_actual_weak_derivative

example :
    Navier.Semantics.FreeSurfaceHilbertTimeRegularization.HasWeakTimeDerivative.{0, 0}
      Navier.Semantics.FreeSurfaceHilbertTimeRegularizationRegressions.doubleInclusion (OfNat.ofNat.{0} (nat_lit 0))
      (OfNat.ofNat.{0} (nat_lit 1)) (fun (_x : Real) => OfNat.ofNat.{0} (nat_lit 1)) fun (_x : Real) =>
      OfNat.ofNat.{0} (nat_lit 0) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.doubled_constant_has_original_weak_equation

example :
    ¬ ‖doubleInclusion (1 : ℝ)‖ ^ 2 ≤
          (((1 : ℝ) - 0)⁻¹ + 1) * (∫ _ in Icc (0 : ℝ) 1, ‖(1 : ℝ)‖ ^ 2) +
            ∫ _ in Icc (0 : ℝ) 1, ‖(0 : StrongDual ℝ ℝ)‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.doubled_constant_falsifies_unit_trace_estimate

example :
    ‖doubleInclusion (1 : ℝ)‖ ^ 2 ≤
          (‖doubleInclusion‖ ^ 2 * ((1 : ℝ) - 0)⁻¹ + 1) *
            (∫ _ in Icc (0 : ℝ) 1, ‖(1 : ℝ)‖ ^ 2) +
            ∫ _ in Icc (0 : ℝ) 1, ‖(0 : StrongDual ℝ ℝ)‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.doubled_constant_satisfies_actual_norm_trace_estimate

example :
    ∀ (t : ℝ),
        HasDerivAt (fun s : ℝ => ‖doubleInclusion (s • (-3 : ℝ))‖ ^ 2) (72 * t) t :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.signed_affine_energy_derivative

example :
    ∀ {a b s t : ℝ}, s ∈ Icc a b → t ∈ Icc a b →
        ‖doubleInclusion (t • (-3 : ℝ))‖ ^ 2 - ‖doubleInclusion (s • (-3 : ℝ))‖ ^ 2 =
          2 * ∫ x in s..t, formPivot doubleInclusion (-3) (x • (-3 : ℝ)) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.signed_affine_interval_energy_is_oriented

example :
    ∀ {a b : ℝ}, a < b →
        HasWeakTimeDerivative doubleInclusion a b (fun t => t • (-3 : ℝ))
          (fun _ => formPivot doubleInclusion (-3)) ∧
        ∃ U : ℝ → ℝ, ContinuousOn U (Icc a b) ∧ EqOn U (fun t => -6 * t) (Icc a b) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.signed_affine_has_actual_unique_continuous_trace

example :
    let u := Function.update (fun t : ℝ => t • (-3 : ℝ)) 0 99;
        HasWeakTimeDerivative doubleInclusion 0 1 u (fun _ => formPivot doubleInclusion (-3)) ∧
        u 0 = 99 ∧ ∃ U : ℝ → ℝ, ContinuousOn U (Icc 0 1) ∧
          (U =ᵐ[timeMeasure 0 1] fun t => doubleInclusion (u t)) ∧
          U 0 = 0 ∧ U 0 ≠ doubleInclusion (u 0) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.null_endpoint_edit_keeps_trace_and_not_raw_value

example :
    ∀ {a b : ℝ}, a < b →
        HasWeakTimeDerivative (0 : ℝ →L[ℝ] ℝ) a b (fun t => t) (fun _ => 0) ∧
        ∃ U : ℝ → ℝ, ContinuousOn U (Icc a b) ∧ EqOn U 0 (Icc a b) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.zero_inclusion_allows_distinct_raw_history_with_zero_trace

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) (_v _w : Navier.Semantics.FreeSurfaceHilbert.V _p)
      (_eta _xi : Navier.Semantics.FreeSurfaceCellCertificate.PhaseVector),
      Eq.{1}
        (DFunLike.coe.{1, 1, 1}
          (DFunLike.coe.{1, 1, 1}
            (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.formPivot.{0, 0}
              (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p))
            (Navier.Semantics.FreeSurfaceStateSpace.encodeForm _p _v _eta))
          (Navier.Semantics.FreeSurfaceStateSpace.encodeForm _p _w _xi))
        (HAdd.hAdd.{0, 0, 0}
          (Inner.inner.{0, 0} Real (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceHilbert.inclusion _p) _v)
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceHilbert.inclusion _p) _w))
          (HMul.hMul.{0, 0, 0} (Navier.Semantics.FreeSurfacePhysical.kappa (Subtype.val.{1} _p))
            (Inner.inner.{0, 0} Real _eta _xi))) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.primary_mass_gram_specialization

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_a _b _t : Real},
      LT.lt.{0} _a _b →
        ∀ (_v _dv : Real → Navier.Semantics.FreeSurfaceStateSpace.W _p)
          (_g : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceStateSpace.W _p)),
          (∀ (_x : Real), Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _x → HasDerivAt.{0, 0} _v (_dv _x) _x) →
            ContinuousOn.{0, 0} _g (Set.Icc.{0} _a _b) →
              (∀ (_x : Real),
                  Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _x →
                    Eq.{1} (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceTimeRegularization.formPivot _p) (_dv _x))
                      (_g _x)) →
                Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                  LE.le.{0}
                    (HPow.hPow.{0, 0, 0}
                      (Norm.norm.{0}
                        (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p) (_v _t)))
                      (OfNat.ofNat.{0} (nat_lit 2)))
                    (HAdd.hAdd.{0, 0, 0}
                      (HMul.hMul.{0, 0, 0}
                        (HAdd.hAdd.{0, 0, 0} (Inv.inv.{0} (HSub.hSub.{0, 0, 0} _b _a)) (OfNat.ofNat.{0} (nat_lit 1)))
                        (MeasureTheory.integral.{0, 0}
                          (MeasureTheory.Measure.restrict.{0} MeasureTheory.MeasureSpace.volume.{0} (Set.Icc.{0} _a _b))
                          fun (_x : Real) => HPow.hPow.{0, 0, 0} (Norm.norm.{0} (_v _x)) (OfNat.ofNat.{0} (nat_lit 2))))
                      (MeasureTheory.integral.{0, 0}
                        (MeasureTheory.Measure.restrict.{0} MeasureTheory.MeasureSpace.volume.{0} (Set.Icc.{0} _a _b))
                        fun (_x : Real) => HPow.hPow.{0, 0, 0} (Norm.norm.{0} (_g _x)) (OfNat.ofNat.{0} (nat_lit 2)))) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.primary_classical_trace_from_generic

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ {_u : Real → Navier.Semantics.FreeSurfaceStateSpace.W _p}
          {_g : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceStateSpace.W _p)},
          MeasureTheory.MemLp.{0, 0} _u (OfNat.ofNat.{0} (nat_lit 2))
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
            MeasureTheory.MemLp.{0, 0} _g (OfNat.ofNat.{0} (nat_lit 2))
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
              Navier.Semantics.FreeSurfaceTimeRegularization.HasWeakTimeDerivative _p _a _b _u _g →
                Exists.{1} fun (_U : Real → Navier.Semantics.FreeSurfaceStateSpace.X _p) =>
                  And (ContinuousOn.{0, 0} _U (Set.Icc.{0} _a _b))
                    (And
                      (Filter.EventuallyEq.{0, 0}
                        (MeasureTheory.ae.{0, 0} (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b)) _U
                        fun (_t : Real) =>
                        DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p) (_u _t))
                      (And
                        (∀ (_s : Real),
                          Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _s →
                            ∀ (_t : Real),
                              Membership.mem.{0, 0} (Set.Icc.{0} _a _b) _t →
                                Eq.{1}
                                  (HSub.hSub.{0, 0, 0}
                                    (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (_U _t)) (OfNat.ofNat.{0} (nat_lit 2)))
                                    (HPow.hPow.{0, 0, 0} (Norm.norm.{0} (_U _s)) (OfNat.ofNat.{0} (nat_lit 2))))
                                  (HMul.hMul.{0, 0, 0} (OfNat.ofNat.{0} (nat_lit 2))
                                    (intervalIntegral.{0} (fun (_x : Real) => DFunLike.coe.{1, 1, 1} (_g _x) (_u _x)) _s _t
                                      MeasureTheory.MeasureSpace.volume.{0})))
                        (∀ (_V : Real → Navier.Semantics.FreeSurfaceStateSpace.X _p),
                          ContinuousOn.{0, 0} _V (Set.Icc.{0} _a _b) →
                            (Filter.EventuallyEq.{0, 0}
                                (MeasureTheory.ae.{0, 0}
                                  (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                                _V fun (_t : Real) =>
                                DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p) (_u _t)) →
                              Set.EqOn.{0, 0} _V _U (Set.Icc.{0} _a _b)))) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.primary_weak_energy_from_generic

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) {_a _b : Real},
      LT.lt.{0} _a _b →
        ∀ {_u : Real → Navier.Semantics.FreeSurfaceStateSpace.W _p}
          {_g : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceStateSpace.W _p)},
          MeasureTheory.MemLp.{0, 0} _u (OfNat.ofNat.{0} (nat_lit 2))
              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
            MeasureTheory.MemLp.{0, 0} _g (OfNat.ofNat.{0} (nat_lit 2))
                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b) →
              Navier.Semantics.FreeSurfaceTimeRegularization.HasWeakTimeDerivative _p _a _b _u _g →
                Exists.{1} fun (_U : Real → Navier.Semantics.FreeSurfaceStateSpace.X _p) =>
                  Exists.{1} fun (_V : Real → Navier.Semantics.FreeSurfaceStateSpace.X _p) =>
                    And (ContinuousOn.{0, 0} _U (Set.Icc.{0} _a _b))
                      (And (ContinuousOn.{0, 0} _V (Set.Icc.{0} _a _b))
                        (And
                          (Filter.EventuallyEq.{0, 0}
                            (MeasureTheory.ae.{0, 0}
                              (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                            _U fun (_t : Real) =>
                            DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p) (_u _t))
                          (And
                            (Filter.EventuallyEq.{0, 0}
                              (MeasureTheory.ae.{0, 0}
                                (Navier.Semantics.FreeSurfaceHilbertTimeRegularization.timeMeasure _a _b))
                              _V fun (_t : Real) =>
                              DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.stateInclusion _p) (_u _t))
                            (And (Set.EqOn.{0, 0} _U _V (Set.Icc.{0} _a _b)) (And (Eq.{1} (_U _a) (_V _a)) (Eq.{1} (_U _b) (_V _b))))))) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.generic_and_primary_representatives_agree_at_both_endpoints

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_unit : Eq.{1} (Navier.Semantics.FreeSurfaceModeFamily.waveNumber _k) (OfNat.ofNat.{0} (nat_lit 1)))
      (_r : StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceHilbert.V _p))
      (_v : Navier.Semantics.FreeSurfaceModeFamily.V (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) _k),
      And
        (Eq.{1}
          (DFunLike.coe.{1, 1, 1}
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback _p _k _unit) _r) _v)
          (DFunLike.coe.{1, 1, 1} _r (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeFamily.formUnit _p _k _unit) _v)))
        (And
          (Eq.{1}
            (Norm.norm.{0}
              (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback _p _k _unit) _r))
            (Norm.norm.{0} _r))
          (Eq.{1}
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.unitFormDualPullback _p _k _unit)
              (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceStateSpace.momentumInsert _p) _r))
            (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.momentumInsert (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) _k)
              (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback _p _k _unit) _r)))) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.unit_velocity_load_and_momentum_pullbacks

example :
    ∀ (_p : Navier.Semantics.FreeSurfaceHilbert.Point) (_k : Navier.Semantics.FreeSurfaceModeFamily.Frequency)
      (_unit : Eq.{1} (Navier.Semantics.FreeSurfaceModeFamily.waveNumber _k) (OfNat.ofNat.{0} (nat_lit 1)))
      (_f : Real → StrongDual.{0, 0} Real (Navier.Semantics.FreeSurfaceHilbert.V _p))
      (_u : Real → Navier.Semantics.FreeSurfaceModeStateSpace.W (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) _k) (_t : Real),
      Eq.{1}
        (DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.unitFormDualPullback _p _k _unit)
          (Navier.Semantics.FreeSurfaceEvolutionWeakSolution.evolutionRhs _p _f
            (fun (_s : Real) =>
              DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.formStateUnit _p _k _unit) (_u _s))
            _t))
        (Navier.Semantics.FreeSurfaceModeWeakEnergy.evolutionRhs (Navier.Semantics.FreeSurfaceHilbert.toPositivePoint _p) _k
          (fun (_s : Real) =>
            DFunLike.coe.{1, 1, 1} (Navier.Semantics.FreeSurfaceModeStateSpace.unitLoadPullback _p _k _unit) (_f _s))
          _u _t) :=
  @Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.unit_evolution_rhs_pullback

end PublicStatementGuards

section ExactPublicAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.formPivot_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.formPivot_apply

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.formPivot_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.formPivot_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dual_action_young' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dual_action_young

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.classical_energy_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.classical_energy_derivative

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.classical_energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.classical_energy_identity

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.classical_energy_variation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.classical_energy_variation_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.classical_interval_trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.classical_interval_trace_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.continuous_representative_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.continuous_representative_unique

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dualEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dualEvaluation

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dual_action_memL1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dual_action_memL1

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dual_action_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dual_action_integrable

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dual_action_L1_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.dual_action_L1_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.interval_integral_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.interval_integral_restrict

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.interval_integral_tendsto_of_L1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.interval_integral_tendsto_of_L1

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.graph_uniformCauchy_of_L2Cauchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.graph_uniformCauchy_of_L2Cauchy

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.uniform_limit_of_graph_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.uniform_limit_of_graph_approximation

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.uniform_limit_ae_of_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.uniform_limit_ae_of_L2

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.energy_representative_of_graph_approximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.energy_representative_of_graph_approximation

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergy.weak_energy_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergy.weak_energy_representative

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.constant_form_history_has_actual_weak_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.constant_form_history_has_actual_weak_derivative

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.doubled_constant_has_original_weak_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.doubled_constant_has_original_weak_equation

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.doubled_constant_falsifies_unit_trace_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.doubled_constant_falsifies_unit_trace_estimate

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.doubled_constant_satisfies_actual_norm_trace_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.doubled_constant_satisfies_actual_norm_trace_estimate

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.signed_affine_energy_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.signed_affine_energy_derivative

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.signed_affine_interval_energy_is_oriented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.signed_affine_interval_energy_is_oriented

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.signed_affine_has_actual_unique_continuous_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.signed_affine_has_actual_unique_continuous_trace

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.null_endpoint_edit_keeps_trace_and_not_raw_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.null_endpoint_edit_keeps_trace_and_not_raw_value

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.zero_inclusion_allows_distinct_raw_history_with_zero_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.zero_inclusion_allows_distinct_raw_history_with_zero_trace

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.primary_mass_gram_specialization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.primary_mass_gram_specialization

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.primary_classical_trace_from_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.primary_classical_trace_from_generic

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.primary_weak_energy_from_generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.primary_weak_energy_from_generic

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.generic_and_primary_representatives_agree_at_both_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.generic_and_primary_representatives_agree_at_both_endpoints

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.unit_velocity_load_and_momentum_pullbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.unit_velocity_load_and_momentum_pullbacks

/-- info: 'Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.unit_evolution_rhs_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertWeakEnergyRegressions.unit_evolution_rhs_pullback

end ExactPublicAxiomGuards
end
