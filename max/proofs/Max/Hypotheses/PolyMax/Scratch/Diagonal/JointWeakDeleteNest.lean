import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteChord

/-! # Preserving chord control through the adjustment

The adjusted endpoint is used only for the signed count. The
sets in the conclusion use the unmodified full deposit.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteNest

open Electrostatics Filter Set Topology
open JointWeakDeleteMerge JointWeakDeleteEnds JointWeakDeleteAdjust JointWeakDeleteTips
open JointWeakDeleteFit JointWeakDeleteChord

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x : Space} {a u : ℝ}

structure Fits (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (u a : ℝ) : Prop
    extends Fit p q i j 2 a where
  subChord : sweep p q (adjust q i j a) a ⊆ sweep p q (merge q i j) u

theorem enters (fit : Fits p q i j u a) (root : Equilibrium p q x) :
    x ∈ sweep p q (adjust q i j a) a := by
  have low := sub_neg.mp (fit.roots x root).2
  rw [root.2,norm_zero,sub_zero] at low
  have live : 0 < ‖field p (adjust q i j a) x‖ := by
    by_contra! back
    exact low.not_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith [fit.pos]) back)
  refine ⟨root.1,sub_neg.mpr ?_⟩
  rw [root.2,norm_zero,zero_add,sub_zero]
  exact lt_mul_of_one_lt_left live (lt_add_of_pos_right 1 fit.pos)

private theorem nest {A B C : Space} {b : ℝ} (ap : 0 < a) (bp : 0 < b)
    (cost : (1+a)*(1 + 3*a*b) + 3*a*b < 1+u)
    (small : ‖A‖ < 2 * ‖B-A‖) (fee : ‖C-B‖ ≤ a*b*(‖A‖ + ‖B-A‖))
    (hit : ‖A‖ + ‖C‖ < (1+a)*‖C-A‖) :
    ‖A‖ + ‖B‖ < (1+u)*‖B-A‖ := by
  have bound : ‖C-B‖ ≤ 3*a*b * ‖B-A‖ := by
    linarith only [fee,mul_le_mul_of_nonneg_left small.le (by positivity : 0 ≤ a*b)]
  have tri := dist_triangle C B A
  simp only [dist_eq_norm] at tri
  have add : ‖B‖ ≤ ‖C‖ + ‖C-B‖ := by
    rw [norm_sub_rev]
    linarith only [norm_sub_norm_le B C]
  linarith only [add,hit,mul_le_mul_of_nonneg_right cost.le (norm_nonneg (B-A)),bound,
    mul_le_mul_of_nonneg_left tri (by positivity : 0 ≤ 1+a),
    mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 1+a)]

theorem eventually_fit (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (mass : (∑ k, q k) ≠ 0) (ne : i ≠ j) (big : 0 < u) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Fits p q i j u a := by
  obtain ⟨b,bp,rel⟩ := relative hp active mass ne
  have ct : Continuous (fun a : ℝ => (1+a)*(1+3*a*b) + 3*a*b) := by fun_prop
  have small := (ct.tendsto 0).eventually
    (gt_mem_nhds (show (1+(0:ℝ))*(1+3*0*b) + 3*0*b < 1+u by simpa using big))
  filter_upwards [works hp active mass ne (by norm_num : (1:ℝ) < 2),
    mem_nhdsWithin_of_mem_nhds small] with a fit cheap
  refine ⟨fit,fun z hit => ⟨hit.1,sub_neg.mpr ?_⟩⟩
  exact nest fit.pos bp cheap (sub_neg.mp (fit.sub (subzone _ _ _ _ hit)).2)
    (rel a fit.pos z hit.1) (sub_neg.mp hit.2)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteNest
