import Max.Hypotheses.PolyMax.Scratch.Diagonal.Coordinates

/-! # Entrywise control of the determinant error

The scales in these bounds are allowed to depend on the pair of
observations. In particular the true matrix may be small through
cancellation between charges. No inverse of that matrix is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Stability

open Finset Coordinates
set_option autoImplicit false
noncomputable section

variable {A B : Mat} {E T : ℝ}

theorem triple {a b c x y z : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hy : |y| ≤ T) (hz : |z| ≤ T)
    (da : |a-x| ≤ E) (db : |b-y| ≤ E) (dc : |c-z| ≤ E) :
    |a*b*c-x*y*z| ≤ 3 * E * T^2 := by
  have ht := (abs_nonneg _).trans ha
  have he := (abs_nonneg _).trans da
  have eq : a*b*c-x*y*z = a*b*(c-z) + a*(b-y)*z + (a-x)*y*z := by ring
  rw [eq]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul]
  have p := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ht) dc (abs_nonneg _) (by positivity)
  have q := mul_le_mul (mul_le_mul ha db (abs_nonneg _) ht) hz (abs_nonneg _) (by positivity)
  have r := mul_le_mul (mul_le_mul da hy (abs_nonneg _) he) hz (abs_nonneg _) (by positivity)
  linarith only [p,q,r]

theorem determinant (hA : ∀ i j, |A i j| ≤ T) (hB : ∀ i j, |B i j| ≤ T)
    (err : ∀ i j, |A i j - B i j| ≤ E) :
    |A.det-B.det| ≤ 18 * E * T^2 := by
  rw [Matrix.det_apply,Matrix.det_apply,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have term (σ : Equiv.Perm Index) :
      |Equiv.Perm.sign σ • ∏ j, A (σ j) j -
        Equiv.Perm.sign σ • ∏ j, B (σ j) j| ≤ 3 * E * T^2 := by
    have h := triple (hA (σ 0) 0) (hA (σ 1) 1) (hB (σ 1) 1) (hB (σ 2) 2)
      (err (σ 0) 0) (err (σ 1) 1) (err (σ 2) 2)
    rw [← smul_sub]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with eq | eq
    · simpa [eq,Fin.prod_univ_three,mul_assoc] using h
    rw [abs_sub_comm] at h
    simpa [eq,Fin.prod_univ_three,mul_assoc] using h
  refine (sum_le_sum fun σ _ => term σ).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

/-- Sum of all absolute entries. It can be replaced by any upper bound
for the largest entry, including one obtained from individual sites. -/
def size (B : Mat) := ∑ i, ∑ j, |B i j|

theorem entry_le (B : Mat) (i j : Index) : |B i j| ≤ size B := by
  have h : |B i j| ≤ ∑ k, |B i k| :=
    single_le_sum (f := fun k => |B i k|) (fun k _ => abs_nonneg _) (mem_univ j)
  exact h.trans (single_le_sum (f := fun l => ∑ k, |B l k|) (fun _ _ => by positivity)
    (mem_univ i))

theorem perturb (err : ∀ i j, |A i j - B i j| ≤ E) :
    |A.det-B.det| ≤ 18 * E * (size B + E)^2 := by
  have he := (abs_nonneg _).trans (err 0 0)
  apply determinant _ _ err
  · intro i j
    have h := (abs_sub_abs_le_abs_sub (A i j) (B i j)).trans (err i j)
    linarith [entry_le B i j]
  exact fun i j => (entry_le B i j).trans (le_add_of_nonneg_right he)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Stability
