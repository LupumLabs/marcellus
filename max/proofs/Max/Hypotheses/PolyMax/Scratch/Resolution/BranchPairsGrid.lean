import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsPeak

/-! # A signed test grid at the largest central margin

The central gap has length 2ε. Every other gap has length two.
All 2m+2 tests have absolute value at least the prescribed margin,
even when the point attaining it lies beyond the middle of [0,2].
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsGrid

open BranchPairsPeak BranchPairsTarget Set

set_option autoImplicit false
noncomputable section

variable {m i : ℕ} {ε : ℝ}

def grid (m : ℕ) (ε : ℝ) (i : ℕ) :=
  if i ≤ m then -node ε (m-i) else node ε (i-(m+1))

theorem increasing (m : ℕ) (ep : 0 < ε) : StrictMono (grid m ε) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold grid
  by_cases lt : i < m
  · rw [if_pos lt.le,if_pos (by omega),show m-i=m-(i+1)+1 by omega]
    unfold node
    push_cast
    linarith
  rcases lt_or_eq_of_le (le_of_not_gt lt) with h|rfl
  · rw [if_neg (by omega),if_neg (by omega),show i+1-(m+1)=i-(m+1)+1 by omega]
    unfold node
    push_cast
    linarith
  simp [node,ep]

theorem inside (h : ε ∈ Ioo (0:ℝ) 2) (hi : i ≤ 2*m+1) :
    |grid m ε i| ≤ 2*(m:ℝ)+2 := by
  have a (j : ℕ) (hj : j ≤ m) : |node ε j| ≤ 2*(m:ℝ)+2 := by
    have le : (j:ℝ) ≤ m := by exact_mod_cast hj
    unfold node
    rw [abs_of_nonneg (by linarith [h.1,Nat.cast_nonneg (α := ℝ) j])]
    linarith [h.2]
  unfold grid
  split
  · rw [abs_neg]
    exact a _ (by omega)
  exact a _ (by omega)

theorem large (h : ε ∈ Ioo (0:ℝ) 2) (e : |odd m ε| = cap m) (hi : i ≤ 2*m+1) :
    cap m ≤ |odd m (grid m ε i)| := by
  have lower (j : ℕ) (hj : j ≤ m) : cap m ≤ |odd m (node ε j)| := by
    induction j with
    | zero => simp [node,e]
    | succ j ih =>
      exact (ih (by omega)).trans (BranchPairsPeak.next h (show j<m by omega)).2.le
  unfold grid
  split
  · rw [mirror,abs_neg]
    exact lower _ (by omega)
  exact lower _ (by omega)

theorem alternating (mp : 0 < m) (h : ε ∈ Ioo (0:ℝ) 2) (e : |odd m ε| = cap m)
    (hi : i < 2*m+1) :
    odd m (grid m ε i) * odd m (grid m ε (i+1)) < 0 := by
  unfold grid
  by_cases lt : i < m
  · rw [if_pos lt.le,if_pos (by omega),mirror,mirror,neg_mul_neg,mul_comm,
      show m-i=m-(i+1)+1 by omega]
    exact (BranchPairsPeak.next h (by omega : m-(i+1)<m)).1
  rcases lt_or_eq_of_le (le_of_not_gt lt) with h'|rfl
  · rw [if_neg (by omega),if_neg (by omega),show i+1-(m+1)=i-(m+1)+1 by omega]
    exact (BranchPairsPeak.next h (by omega : i-(m+1)<m)).1
  have ne : odd m ε ≠ 0 := abs_pos.mp ((central mp).1.trans_eq e.symm)
  simp only [le_refl,if_true,not_le.mpr (Nat.lt_succ_self _),if_false,Nat.sub_self,
    node,Nat.cast_zero,mul_zero,add_zero,mirror,neg_mul,neg_lt_zero]
  exact mul_self_pos.mpr ne

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsGrid
