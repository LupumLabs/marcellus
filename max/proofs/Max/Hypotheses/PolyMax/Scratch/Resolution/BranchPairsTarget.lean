import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsMoments

/-! # A target with one strict crossing in each interval

The positive test heights are the consecutive odd integers. Between
two tests exactly one factor of the polynomial changes sign. The
leading coefficient equals one so all heights use the same reference
packet. No choice of parameters depends on a numerical root.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsTarget

open BranchPairsMoments Polynomial Finset

set_option autoImplicit false
noncomputable section

def test (i : ℕ) : ℝ := 2*i+1

def cut (i : ℕ) : ℝ := 2*i+2

def target (m : ℕ) := ∏ i ∈ range m, (X-C (cut i^2))

def odd (m : ℕ) (y : ℝ) := y * eval (y^2) (target m)

theorem pos (i : ℕ) : 0 < test i := by unfold test; positivity

theorem increasing : StrictMono test := by
  intro i j h
  have ij : (i:ℝ) < j := by exact_mod_cast h
  unfold test
  linarith

theorem monic (m : ℕ) : (target m).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem degree (m : ℕ) : (target m).natDegree = m := by
  rw [target,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,card_range,smul_eq_mul,mul_one]

theorem top (m : ℕ) : (target m).coeff m = 1 := by
  simpa only [degree] using (monic m).coeff_natDegree

theorem series (m : ℕ) (x : ℝ) :
    ∑ j : Idx m, (target m).coeff j * x^(j:ℕ) = eval x (target m) := by
  rw [eval_eq_sum_range,degree]
  exact Fin.sum_univ_eq_sum_range (fun i => (target m).coeff i*x^i) _

theorem mirror (m : ℕ) (y : ℝ) : odd m (-y) = -odd m y := by simp [odd]

theorem cross {i m : ℕ} (hi : i<m) : odd m (test i) * odd m (test (i+1)) < 0 := by
  let f := fun k j => test k^2 - cut j^2
  have eq (k) : odd m (test k) = test k * ∏ j ∈ range m, f k j := by
    simp [odd,target,eval_prod,f]
  have neg (k j : ℕ) (le : k ≤ j) : f k j < 0 := by
    have l : (k:ℝ) ≤ j := by exact_mod_cast le
    have lt : test k < cut j := by unfold cut test; linarith
    exact sub_neg.mpr (pow_lt_pow_left₀ lt (pos _).le (by decide))
  have up (k j : ℕ) (le : j < k) : 0 < f k j := by
    have l : (j:ℝ)+1 ≤ k := by exact_mod_cast le
    have lt : cut j < test k := by unfold cut test; linarith
    exact sub_pos.mpr (pow_lt_pow_left₀ lt (by unfold cut; positivity) (by decide))
  rw [eq,eq,mul_mul_mul_comm,← prod_mul_distrib,← mul_prod_erase _
    (fun j => f i j * f (i+1) j) (mem_range.mpr hi)]
  refine mul_neg_of_pos_of_neg (mul_pos (pos i) (pos _))
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg i i le_rfl) (up _ i (by omega))) ?_)
  apply prod_pos
  intro j hj
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h|h
  · exact mul_pos (up _ _ h) (up _ _ (by omega))
  exact mul_pos_of_neg_of_neg (neg _ _ h.le) (neg _ _ h)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsTarget
