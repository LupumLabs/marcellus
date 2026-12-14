import Max.Hypotheses.Electrostatics.KernelJetsBelt
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Continuation from an equatorial belt along great circles -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Filter
open scoped RealInnerProductSpace Topology

variable {i : ℕ} {g : Ambient → ℝ}

private theorem analytic_space (hg : g ∈ space Ambient i) (x : Ambient) :
    AnalyticAt ℝ g x := by
  refine Submodule.pow_induction_on_left' (affine Ambient)
    (C := fun _ f _ => AnalyticAt ℝ f x) ?_ ?_ ?_ hg
  · exact fun _ => analyticAt_const
  · exact fun _ _ _ _ _ ha hb => ha.add hb
  · intro f hf _ _ _ hy
    obtain ⟨c, l, eq⟩ := mem_affine.mp hf
    rw [show f = fun y => c + l y from funext eq]
    exact (analyticAt_const.add (l.toContinuousLinearMap.analyticAt _)).mul hy

/-- Every great circle through the target meets the open belt. -/
theorem zero_of_belt (hg : g ∈ space Ambient i) {s : ℝ} (hs : 0 < s)
    (zero : ∀ u : UnitNode Ambient, u.val 2 ^ 2 < s → g u.val = 0)
    (u : UnitNode Ambient) : g u.val = 0 := by
  obtain ⟨v, hv, orth⟩ := Latitude.Circle.exists_height
    (show Module.finrank ℝ Ambient = 3 by simp [Ambient]) u
    (show (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 by norm_num)
  let γ := fun t : ℝ => Real.cos t • u.val + Real.sin t • v
  have unit (t : ℝ) : ‖γ t‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq]
    simp only [γ, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm u.val v, orth, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, u.property, hv]
    linear_combination Real.sin_sq_add_cos_sq t
  have cont : Continuous (fun t => γ t 2) := by unfold γ; fun_prop
  obtain ⟨t, -, ht⟩ : ∃ t ∈ Set.Icc (0:ℝ) Real.pi, γ t 2 = 0 := by
    rcases le_total (u.val 2) 0 with h | h
    · exact intermediate_value_Icc Real.pi_pos.le cont.continuousOn
        (by simp [γ, Set.mem_Icc, h])
    · exact intermediate_value_Icc' Real.pi_pos.le cont.continuousOn
        (by simp [γ, Set.mem_Icc, h])
  have analytic : AnalyticOnNhd ℝ (g ∘ γ) Set.univ := fun x _ =>
    (analytic_space hg (γ x)).comp
      ((Real.analyticAt_cos.fun_smul analyticAt_const).fun_add
        (Real.analyticAt_sin.fun_smul analyticAt_const))
  have eq : g ∘ γ = fun _ => 0 := by
    apply analytic.eq_of_eventuallyEq (fun _ _ => analyticAt_const) (z₀ := t)
    filter_upwards [(cont.pow 2).continuousAt.eventually
      (gt_mem_nhds (show γ t 2 ^ 2 < s by simpa [ht] using hs))] with y hy
    exact zero ⟨_, unit y⟩ hy
  simpa [γ] using congrFun eq 0

/-- Nonnegativity on the belt eliminates even a layer whose longitude
average vanishes identically. The conclusion is only on the sphere. -/
theorem high_leading_zero (hi : 5 ≤ i) (hg : Band.Layer i g)
    (nonneg : ∀ u : UnitNode Ambient, u.val 2 ^ 2 ≤ 1/10 → 0 ≤ g u.val)
    (u : UnitNode Ambient) : g u.val = 0 :=
  zero_of_belt hg.1 (by norm_num : (0:ℝ) < 1/10) (zero_on_open_belt hi hg nonneg) u

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
