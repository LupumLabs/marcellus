import Max.Hypotheses.Electrostatics.JetPersistence
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The sign of a regular branch -/

namespace Max.Hypotheses.PolyMax

open Electrostatics Topology Filter

set_option autoImplicit false

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_ne_iff_bijective (L : E →L[ℝ] E) : L.det ≠ 0 ↔ Function.Bijective L := by
  change LinearMap.det L.toLinearMap ≠ 0 ↔ Function.Bijective L.toLinearMap
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  exact ⟨fun h => ⟨h, LinearMap.injective_iff_surjective.mp h⟩, fun h => h.1⟩

/-- The parameter may vary in a Banach space. The Jacobian sign is
taken only in the finite-dimensional spatial variable. -/
theorem signed_branch {F : P → E → E} {p : P} {x : E}
    (hf : ContDiffAt ℝ 1 (Function.uncurry F) (p,x)) (hx : F p x = 0)
    (hb : Function.Bijective (fderiv ℝ (F p) x)) :
    ∃ g : P → E, g p = x ∧ ContinuousAt g p ∧
      ∀ᶠ t in 𝓝 p, F t (g t) = 0 ∧ Function.Bijective (fderiv ℝ (F t) (g t)) ∧
        0 < (fderiv ℝ (F p) x).det * (fderiv ℝ (F t) (g t)).det := by
  obtain ⟨g, base, cont, reg, _⟩ := JetPersistence.persistence_unique_at hf hx hb
  have joint : ContDiffAt ℝ 1 (Function.uncurry (fun y : P × E => F y.1)) ((p,x),x) :=
    hf.comp ((p,x),x) (f := fun z : (P × E) × E => (z.1.1,z.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd : ContinuousAt (fun t => fderiv ℝ (F t) (g t)) p := by
    have a : ContinuousAt (fun y : P × E => fderiv ℝ (F y.1) y.2) (p,g p) := by
      rw [base]
      exact (joint.fderiv (contDiffAt_snd (n := 0)) (by simp)).continuousAt
    exact a.comp (f := fun t => (t,g t)) (continuousAt_id.prodMk_nhds cont)
  have hc : ContinuousAt (fun t => (fderiv ℝ (F p) x).det * (fderiv ℝ (F t) (g t)).det) p :=
    continuousAt_const.mul (ContinuousLinearMap.continuous_det.continuousAt.comp hd)
  have pos : 0 < (fderiv ℝ (F p) x).det * (fderiv ℝ (F p) (g p)).det := by
    rw [base]
    exact mul_self_pos.mpr ((det_ne_iff_bijective _).mpr hb)
  refine ⟨g, base, cont, ?_⟩
  filter_upwards [reg, hc.eventually (lt_mem_nhds pos)] with t hr ht
  exact ⟨hr.1, hr.2, ht⟩

end Max.Hypotheses.PolyMax
