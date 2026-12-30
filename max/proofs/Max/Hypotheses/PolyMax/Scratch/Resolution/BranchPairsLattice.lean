import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsTarget

/-! # Uniformly separated brackets for the limiting polynomial

The 2m+1 real target roots are twice the integers from −m to m.
A bracket of any radius strictly between zero and one around each
of them gives a strict sign change.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsLattice

open BranchPairsTarget Polynomial Finset

set_option autoImplicit false
noncomputable section

abbrev Spot (m : ℕ) := Option (Fin m ⊕ Fin m)

variable {m : ℕ}

def index : Spot m → ℤ
  | none => 0
  | some (.inl i) => i.val + 1
  | some (.inr i) => -(i.val+1)

def site (i : Spot m) : ℝ := 2*index i

theorem cardinal (m : ℕ) : Fintype.card (Spot m) = 2*m+1 := by
  simp [Spot,two_mul]

theorem injective : Function.Injective (index (m := m)) := by
  rintro (_|i|i) (_|j|j) h <;> simp [index] at * <;> omega

theorem gap {i j : Spot m} (ne : i ≠ j) : 2 ≤ |site i-site j| := by
  have one : (1:ℝ) ≤ |(index i:ℝ)-index j| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (injective.ne ne))
  unfold site
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem bound (i : Spot m) : |site i| ≤ 2*(m:ℝ) := by
  have h : |index i| ≤ (m:ℤ) := by
    rcases i with _|i|i <;> simp [index,abs_le] <;> omega
  have le : |(index i : ℝ)| ≤ m := by exact_mod_cast h
  rw [site,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  gcongr

theorem split (m : ℕ) (y : ℝ) : odd m y = ∏ i : Spot m, (y-site i) := by
  rw [Fintype.prod_option,Fintype.prod_sum_type,← prod_mul_distrib]
  simp only [odd,target,eval_prod,eval_sub,eval_X,eval_C]
  rw [← Fin.prod_univ_eq_prod_range (fun i => y^2 - cut i^2) m]
  have zero : site (none : Spot m) = 0 := by simp [site,index]
  rw [zero,sub_zero]
  congr 1
  apply prod_congr rfl
  intro i _
  simp [site,index,cut]
  ring

theorem cross (i : Spot m) {ε : ℝ} (pos : 0 < ε) (small : ε < 1) :
    odd m (site i - ε)*odd m (site i + ε) < 0 := by
  let f := fun j : Spot m => (site i-ε-site j)*(site i+ε-site j)
  rw [split,split,← prod_mul_distrib,← mul_prod_erase _ f (mem_univ i)]
  apply mul_neg_of_neg_of_pos
  · unfold f
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  apply prod_pos
  intro j hj
  have ne := (mem_erase.mp hj).1.symm
  unfold f
  rcases le_abs.mp (gap ne) with h|h
  · exact mul_pos (by linarith) (by linarith)
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsLattice
