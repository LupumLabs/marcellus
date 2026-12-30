import Max.Hypotheses.PolyMax.Annulus.WeakCore.Absorb
import Max.Hypotheses.PolyMax.ComplexRoots.Limit

/-! # No escape on the retained labels -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Lift
open scoped Classical

variable {n D : ℕ} {p : Fin n → Space} {K S : Finset (Fin n)}
  {o : Fin n} {M : ℝ} {t : Fin n → ℝ} {b : Fin n → ℂ}
  {I : Type} {u : Ultrafilter I} {a : I → Fin n → ℂ} {z : I → Point n}

/-- Absorb all deleted charges before passing to the limit. The new strengths
may depend on the root and need not belong to the original pencil. -/
theorem retained_limit (span : Spans p K) (sub : K ⊆ S)
    {h : Bounded (system (p ∘ labels S)) D} (full : b ∘ labels S ∈ h.good)
    (off : ∀ j, j ∉ S → b j = 0) (near : Tendsto a u (𝓝 b))
    (pt : ∀ i, 0 < t i)
    (sol : ∀ᶠ r in u, Simple (system p (a r)) (z r))
    (cap : ∀ᶠ r in u, ∀ i, ‖ratio o i (z r)‖ ≤ M)
    (away : ∀ᶠ r in u, ∀ i, i ∉ S → t i ≤ ‖ratio o i (z r)‖) :
    ∃ w, Simple (system (p ∘ labels S) (b ∘ labels S)) w ∧
      Tendsto (fun r => project S (z r)) u (𝓝 w) := by
  choose! d good le using fun r (hr : Simple (system p (a r)) (z r))
    (hi : ∀ i, ‖ratio o i (z r)‖ ≤ M)
    (lo : ∀ i, i ∉ S → t i ≤ ‖ratio o i (z r)‖) => absorb span sub hr hi pt lo
  have small : Tendsto (fun r => ∑ j ∈ Sᶜ, ‖a r j‖ / t j ^ 5) u (𝓝 0) := by
    have lt (j) (hj : j ∈ Sᶜ) : Tendsto (fun r => ‖a r j‖ / t j ^ 5) u (𝓝 0) := by
      have lim := (tendsto_pi_nhds.mp near j).norm.div_const (t j ^ 5)
      simpa only [off j (mem_compl.mp hj),norm_zero,zero_div] using lim
    simpa only [sum_const_zero] using tendsto_finsetSum Sᶜ lt
  have close : Tendsto (fun r => d r ∘ labels S) u (𝓝 (b ∘ labels S)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have diff : Tendsto (fun r => d r (labels S i) - a r (labels S i)) u (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hi := ((small.const_mul (3^13)).const_mul (M^5))
      simp only [mul_zero] at hi
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hi
      filter_upwards [sol,cap,away] with r hr hc hw using le r hr hc hw _ (labels_mem S i)
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using
      diff.add (tendsto_pi_nhds.mp near (labels S i))
  apply Bounded.simple_limit (h := h) (joint_analytic _) full close
  filter_upwards [sol,cap,away] with r hr hc hw using good r hr hc hw

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
