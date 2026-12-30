import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteEnds

/-! # Endpoint signs and a single comparison factor

The comparison factor lies strictly above one and at most two.
When the transported label has smaller magnitude than the target,
only the source pole is accessible. A minimum-price edge can reach
the second pole only in a magnitude tie. The comparison is strict
at both poles even in that case.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTips

open Electrostatics Conditioned.WeakSite
open JointWeakDeletePair JointWeakDeleteMerge JointWeakDeleteEnds
open JointWeakDeleteRegion

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : ℝ} {i j a : Fin n} {x : Space}

def factor (q : Fin n → ℝ) (i j : Fin n) :=
  if |q i| < |q j| then min 2 ((|q i| + |q j|)/(2*|q i|)) else 2

theorem bounds (hi : q i ≠ 0) (j : Fin n) :
    1 < factor q i j ∧ factor q i j ≤ 2 := by
  unfold factor
  split
  · have := abs_pos.mpr hi
    exact ⟨lt_min (by norm_num) (by rw [lt_div_iff₀ (by positivity)]; linarith),min_le_left ..⟩
  norm_num

theorem unchanged (q : Fin n → ℝ) (ai : a ≠ i) (aj : a ≠ j) :
    merge q i j a = q a := by
  simp [merge,RaySignedPlan.add,edge,ai,aj]

theorem source (ne : i ≠ j) (hi : q i ≠ 0) :
    tip q (merge q i j) (factor q i j) i < 0 := by
  rw [tip,zero q ne,zero_sub,abs_neg]
  exact sub_neg.mpr (lt_mul_of_one_lt_left (abs_pos.mpr hi) (bounds hi j).1)

theorem destination (ne : i ≠ j) (hi : q i ≠ 0) :
    if |q i| < |q j| then 0 < tip q (merge q i j) (factor q i j) j
    else tip q (merge q i j) (factor q i j) j < 0 := by
  rw [tip,at_target q ne,add_sub_cancel_left]
  have pos := abs_pos.mpr hi
  unfold factor
  split
  · apply sub_pos.mpr
    apply (mul_le_mul_of_nonneg_right (min_le_right ..) pos.le).trans_lt
    field_simp
    linarith
  linarith

theorem spectator (ai : a ≠ i) (aj : a ≠ j) (ha : q a ≠ 0) (c : ℝ) :
    0 < tip q (merge q i j) c a := by
  simpa [tip,unchanged q ai aj] using abs_pos.mpr ha

structure Directed (q : Fin n → ℝ) (i j : Fin n) : Prop where
  ne : i ≠ j
  le : |q i| ≤ |q j|

theorem directed (hp : Function.Injective p) (best : Best p q i j) : Directed q i j := by
  have cmp := best.le j i best.ne.symm
  rw [dist_comm (p j)] at cmp
  exact ⟨best.ne,le_of_mul_le_mul_right cmp (dist_pos.mpr (hp.ne best.ne))⟩

theorem accessible (hp : Function.Injective p) (active : ∀ a, q a ≠ 0) (dir : Directed q i j)
    (touch : p a ∈ closure (zone p q (merge q i j) (factor q i j))) :
    (a = i ∨ a = j ∧ |q i| = |q j|) ∧ tip q (merge q i j) (factor q i j) a < 0 := by
  by_cases ai : a = i
  · subst a
    exact ⟨Or.inl rfl,source dir.ne (active i)⟩
  by_cases aj : a = j
  · subst a
    have le := dir.le
    have sign := destination dir.ne (active i)
    split at sign
    · exact (outside hp sign touch).elim
    exact ⟨Or.inr ⟨rfl,le.antisymm (le_of_not_gt (by assumption))⟩,sign⟩
  exact (outside hp (spectator ai aj (active a) _) touch).elim

theorem live (hp : Function.Injective p) (ne : i ≠ j) (hi : q i ≠ 0)
    (off : ∀ i, x ≠ p i) : field p (merge q i j) x - field p q x ≠ 0 := by
  rw [value,RaySignedPair.change,sub_ne_zero,RayEuler.force,RayEuler.force]
  intro eq
  have inj := congrArg (Conditioned.WeakSite.inverse (q i)) eq
  rw [inverse_source hi (sub_ne_zero.mpr (off j)),
    inverse_source hi (sub_ne_zero.mpr (off i))] at inj
  exact hp.ne ne.symm (sub_right_injective inj)

theorem root (hp : Function.Injective p) (ne : i ≠ j) (hi : q i ≠ 0)
    (h : Equilibrium p q x) : x ∈ zone p q (merge q i j) (factor q i j) := by
  refine ⟨h.1,sub_neg.mpr ?_⟩
  exact (show ‖field p q x‖ = 0 by rw [h.2,norm_zero]).trans_lt
    (mul_pos (zero_lt_one.trans (bounds hi j).1) (norm_pos_iff.mpr (live hp ne hi h.1)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTips
