import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteAdjust

/-! # Nesting the auxiliary test inside any strictly enlarged exact test

First fix an arbitrary factor t greater than one. Every sufficiently
small positive adjustment then works on the whole offsite space and
keeps all the original equilibria inside the auxiliary region.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFit

open Electrostatics Filter Set Topology
open JointWeakDeleteMerge JointWeakDeleteEnds JointWeakDeleteAdjust JointWeakDeleteTips

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x : Space} {a b t : ℝ}

private theorem bound {X Y Z c r : ℝ} (xp : 0 ≤ X) (cp : 0 < c) (rp : 0 ≤ r)
    (tp : 0 < t) (slack : c * (1 + r*(t+1)) < t)
    (err : Z ≤ Y + r*(X+Y)) (inside : X < c * Z) : X < t*Y := by
  by_contra! low
  have add : t*Z ≤ (1 + r*(t+1))*X := by
    linarith only [low,mul_le_mul_of_nonneg_left low rp,mul_le_mul_of_nonneg_left err tp.le]
  linarith only [mul_le_mul_of_nonneg_left add cp.le,mul_le_mul_of_nonneg_right slack.le xp,
    mul_lt_mul_of_pos_left inside tp]

structure Fit (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (t a : ℝ) : Prop where
  pos : 0 < a
  small : a < 1
  roots : ∀ x, Equilibrium p q x → x ∈ zone p q (adjust q i j a) (1+a)
  sub : zone p q (adjust q i j a) (1+a) ⊆ zone p q (merge q i j) t

theorem works (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (nz : (∑ k, q k) ≠ 0) (ne : i ≠ j) (big : 1 < t) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Fit p q i j t a := by
  obtain ⟨B,bp,rel⟩ := relative hp active nz ne
  have ct : Continuous (fun a : ℝ => (1+a) * (1 + a*B*(t+1))) := by fun_prop
  have small := ct.continuousAt (x := 0) |>.eventually (gt_mem_nhds (show
    (1+(0:ℝ)) * (1 + 0*B*(t+1)) < t by simpa using big))
  have price : ∀ᶠ a in 𝓝 (0:ℝ), a * B < 1 :=
    (continuousAt_id.mul continuousAt_const).eventually (gt_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds small,
    mem_nhdsWithin_of_mem_nhds price,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with a ha slack paid lt
  have ap : 0 < a := ha
  refine ⟨ap,lt,?_,?_⟩
  · intro x root
    have low := norm_pos_iff.mpr (live hp ne (active i) root.1)
    have h := rel a ap x root.1
    rw [root.2,sub_zero,norm_zero,zero_add] at h
    rw [root.2,sub_zero] at low
    have hi : field p (adjust q i j a) x ≠ 0 := by
      intro zero
      rw [zero,zero_sub,norm_neg] at h
      exact (mul_lt_of_lt_one_left low paid).not_ge h
    refine ⟨root.1,sub_neg.mpr ?_⟩
    rw [root.2,norm_zero,sub_zero]
    exact mul_pos (by positivity) (norm_pos_iff.mpr hi)
  rintro x ⟨off,hit⟩
  have fee := rel a ap x off
  have step := dist_triangle (field p (adjust q i j a) x) (field p (merge q i j) x)
    (field p q x)
  simp only [dist_eq_norm] at step
  refine ⟨off,sub_neg.mpr (bound (norm_nonneg _) (by positivity : 0 < 1+a)
    (by positivity : 0 ≤ a*B) (zero_lt_one.trans big) slack ?_ (sub_neg.mp hit))⟩
  exact step.trans ((add_le_add_left fee _).trans_eq (add_comm ..))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFit
