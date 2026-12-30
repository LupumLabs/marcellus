import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteFit

/-! # Only the source pole is exceptional

Use the component of the slightly adjusted comparison. It is bounded
by containment in the exact comparison tube. Every component except
one admits the local degree argument. The exception contains the
whole punctured neighborhood of the source pole.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSeal

open Electrostatics Set
open JointWeakDeleteMerge JointWeakDeleteEnds JointWeakDeleteAdjust JointWeakDeleteTips
open JointWeakDeleteFit JointWeakDeleteRegion

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j k : Fin n}
  {x y : Space} {a t : ℝ}

def chamber (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (a : ℝ) :=
  connectedComponentIn (zone p q (adjust q i j a) (1+a))

theorem sub (fit : Fit p q i j t a) (x : Space) :
    chamber p q i j a x ⊆ connectedComponentIn (zone p q (merge q i j) t) x :=
  connectedComponentIn_mono x fit.sub

theorem keeps (fit : Fit p q i j t a) (root : Equilibrium p q x) :
    x ∈ chamber p q i j a x := mem_connectedComponentIn (fit.roots x root)

theorem edge (fit : Fit p q i j t a) (clear : Away p (chamber p q i j a x)) :
    Margin p q p (adjust q i j a) (chamber p q i j a x) := by
  intro y hy
  have out : y ∉ zone p q (adjust q i j a) (1+a) := by
    intro hit
    have op : IsOpen (chamber p q i j a y) := (opened _ _ _ _).connectedComponentIn
    obtain ⟨z,hz,old⟩ := mem_closure_iff.mp hy.1 _ op (mem_connectedComponentIn hit)
    have eq : chamber p q i j a x = chamber p q i j a y :=
      (connectedComponentIn_eq old).trans (connectedComponentIn_eq hz).symm
    exact hy.2 (by rw [eq,op.interior_eq]; exact mem_connectedComponentIn hit)
  have off := clear _ (frontier_subset_closure hy)
  have low : (1+a) * ‖field p (adjust q i j a) y - field p q y‖ ≤ ‖field p q y‖ :=
    le_of_not_gt fun e => out ⟨off,sub_neg.mpr e⟩
  have pos : 0 < ‖field p q y‖ :=
    norm_pos_iff.mpr fun e => out (fit.roots _ ⟨off,e⟩)
  by_contra! high
  exact (lt_mul_of_one_lt_left pos (lt_add_of_pos_right 1 fit.pos)).not_ge
    ((mul_le_mul_of_nonneg_left high (by linarith [fit.pos])).trans low)

theorem valid (fit : Fit p q i j t a) (mass : (∑ k, q k) ≠ 0)
    (clear : Away p (chamber p q i j a x)) :
    Region p q p (adjust q i j a) (chamber p q i j a x) :=
  ⟨(opened _ _ _ _).connectedComponentIn,
    (bounded p mass (net q i j) t).of_isClosed_subset isClosed_closure
      (closure_mono ((sub fit x).trans (connectedComponentIn_subset _ _))),
    clear,clear,edge fit clear⟩

theorem pole (hp : Function.Injective p) (active : ∀ k, q k ≠ 0) (dir : Directed q i j)
    (fit : Fit p q i j t a) (bad : ¬ Away p (chamber p q i j a x)) :
    p i ∈ closure (chamber p q i j a x) := by
  unfold Away at bad
  push Not at bad
  obtain ⟨_,hit,k,rfl⟩ := bad
  by_cases e : k = i
  · subst k; exact hit
  exact (outside hp (tip_unique dir active fit.pos fit.small e)
    (closure_mono (connectedComponentIn_subset _ _) hit)).elim

theorem same (hp : Function.Injective p) (active : ∀ k, q k ≠ 0) (dir : Directed q i j)
    (fit : Fit p q i j t a) (bad : ¬ Away p (chamber p q i j a x))
    (other : ¬ Away p (chamber p q i j a y)) :
    chamber p q i j a x = chamber p q i j a y := by
  have low : tip q (adjust q i j a) (1+a) i < 0 := by
    rw [tip,vanish q dir.ne,zero_sub,abs_neg]
    exact sub_neg.mpr (lt_mul_of_one_lt_left (abs_pos.mpr (active i))
      (lt_add_of_pos_right 1 fit.pos))
  exact JointWeakDeletePuncture.unique hp low (pole hp active dir fit bad)
    (pole hp active dir fit other)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSeal
