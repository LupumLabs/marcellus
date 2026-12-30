import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-! # A top form for integration in arbitrary finite dimension -/

namespace Max.Hypotheses.PolyMax.LocalDegree

open Filter Topology Set

set_option autoImplicit false
noncomputable section

open Module ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ}

/-- Normalized so that evaluation on the chosen basis is one. -/
def form (e : Basis (Fin n) ℝ E) : E [⋀^Fin n]→L[ℝ] ℝ where
  toAlternatingMap := e.det
  cont := by
    letI := Module.Finite.of_basis e
    change Continuous (fun v => e.det v)
    simp_rw [Basis.det_apply]
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [Basis.toMatrix_apply]
    exact (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)

theorem form_apply (e : Basis (Fin n) ℝ E) (A : E →L[ℝ] E) :
    form e (A ∘ e) = A.det := by
  change e.det (A.toLinearMap ∘ e) = _
  rw [Basis.det_comp,Basis.det_self,mul_one]

/-- An alternating form of order one above the dimension vanishes. -/
theorem above (e : Basis (Fin n) ℝ E) (ω : E [⋀^Fin (n+1)]→L[ℝ] ℝ) : ω = 0 := by
  ext v
  refine ω.toAlternatingMap.map_linearDependent v ?_
  intro ind
  letI := Module.Finite.of_basis e
  have le := ind.fintype_card_le_finrank
  rw [finrank_eq_card_basis e,Fintype.card_fin,Fintype.card_fin] at le
  omega

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : V → E} {φ : E → ℝ} {p : V}

/-- The pullback of a weighted volume form. -/
def pull (e : Basis (Fin n) ℝ E) (φ : E → ℝ) (F : V → E) (p : V) :
    V [⋀^Fin n]→L[ℝ] ℝ :=
  (φ (F p) • form e).compContinuousLinearMap (fderiv ℝ F p)

theorem pull_closed (e : Basis (Fin n) ℝ E) (smooth : ContDiffAt ℝ 2 F p)
    (test : ContDiff ℝ 1 φ) : extDeriv (pull e φ F) p = 0 := by
  have reg : DifferentiableAt ℝ (fun x => φ x • form e) (F p) :=
    (test.differentiable one_ne_zero _).smul (differentiableAt_const _)
  unfold pull
  rw [extDeriv_pullback reg smooth (by simp),above e (extDeriv (fun x => φ x • form e) (F p))]
  ext v
  rfl

theorem pull_diff (e : Basis (Fin n) ℝ E) (smooth : ContDiffAt ℝ 2 F p)
    (test : ContDiff ℝ 1 φ) : DifferentiableAt ℝ (pull e φ F) p := by
  have h : DifferentiableAt ℝ (fun x => φ (F x) • form e) p :=
    ((test.differentiable one_ne_zero _).comp p
      (smooth.differentiableAt (by norm_num))).smul (differentiableAt_const _)
  exact h.continuousAlternatingMapCompContinuousLinearMap
    ((smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

theorem pull_smooth (e : Basis (Fin n) ℝ E) (smooth : ContDiffAt ℝ 2 F p)
    (test : ContDiff ℝ 1 φ) (v : Fin n → V) :
    ContDiffAt ℝ 1 (fun x => pull e φ F x v) p := by
  change ContDiffAt ℝ 1
    (fun x => φ (F x) * (form e).toContinuousMultilinearMap (fun i => fderiv ℝ F x (v i))) p
  refine (test.contDiffAt.comp p (smooth.of_le (by norm_num))).mul ?_
  apply ContinuousMultilinearMap.contDiff _ |>.contDiffAt.comp p
  exact contDiffAt_pi.mpr fun i =>
    (smooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

end
end Max.Hypotheses.PolyMax.LocalDegree
