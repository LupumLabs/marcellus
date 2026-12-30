import Max.Hypotheses.PolyMax.Bidegree.Model
import Max.Hypotheses.PolyMax.Sheet.Relative.Basic

/-! # Bézout coefficient for the relative distance equations

The graph row contributes `2X`, the three force rows contribute `(X+3)^3`,
and each remaining ratio contributes `X+2`. After removing the graph
factor, only coefficients through degree three enter the budget.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Relative

open Polynomial

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- Spatial and ratio degrees in the order of the rows of `system`. -/
def degrees (j : Fin n) : Spatial ⊕ Ratio j → Bidegree.Degree
  | .inl none => (2,0)
  | .inl (some _) => (1,3)
  | .inr _ => (1,2)

private def rows (m : ℕ) : ℕ[X] := (X + C 3)^3 * (X + C 2)^m

private theorem budget_coeff (j : Fin n) :
    Bidegree.budget (degrees j) 4 = 2 * (rows (n-1)).coeff 3 := by
  have card : Fintype.card (Ratio j) = n - 1 := by
    rw [Fintype.card_subtype_compl (fun i => i = j), Fintype.card_subtype_eq, Fintype.card_fin]
  unfold Bidegree.budget
  rw [Fintype.prod_sum_type,Fintype.prod_option]
  simp only [degrees,Bidegree.factor,map_one,map_zero,one_mul,add_zero,Finset.prod_const,
    Finset.card_univ,card,Fintype.card_fin]
  rw [mul_assoc,mul_assoc,coeff_C_mul,coeff_X_mul]
  rfl

private theorem rows_succ (m : ℕ) : rows (m+1) = rows m * X + rows m * C 2 := by
  rw [rows,pow_succ _ m,← mul_assoc,mul_add]
  rfl

private theorem step (m k : ℕ) :
    16 * (rows (m+1)).coeff (k+1) =
      16 * (rows m).coeff k + 16 * (rows m).coeff (k+1) * 2 := by
  rw [rows_succ,coeff_add,coeff_mul_X,coeff_mul_C,
    mul_add,← mul_assoc]

-- Scale all four coefficients by 16 to stay in ℕ, including at m = 0.
private theorem scaled (m : ℕ) :
    16 * (rows m).coeff 0 = 2^m * 432 ∧
    16 * (rows m).coeff 1 = 2^m * (216*m + 432) ∧
    16 * (rows m).coeff 2 = 2^m * (54*m^2 + 162*m + 144) ∧
    16 * (rows m).coeff 3 = 2^m * (9*m^3 + 27*m^2 + 36*m + 16) := by
  induction m with
  | zero =>
    norm_num [rows,pow_succ,coeff_X,mul_add,coeff_mul_X,coeff_mul_X_zero,coeff_mul_C]
  | succ m ih =>
    obtain ⟨a,b,c,d⟩ := ih
    have start : 16 * (rows (m+1)).coeff 0 = 16 * (rows m).coeff 0 * 2 := by
      rw [rows_succ,coeff_add,coeff_mul_X_zero,zero_add,
        coeff_mul_C,← mul_assoc]
    rw [start,step m 0,step m 1,step m 2,a,b,c,d,pow_succ]
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- Exact coefficient with the correction moved to the left to avoid subtraction. -/
theorem budget_eq_add (j : Fin n) :
    16 * Bidegree.budget (degrees j) 4 + 2^(n+1) = 2^n * (9*n^3 + 9*n) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    rw [budget_coeff,Nat.succ_sub_one,mul_left_comm 16 2,(scaled m).2.2.2]
    ring

/-- Closed form of the two-block budget, including the single-site case. -/
theorem budget_eq (j : Fin n) :
    16 * Bidegree.budget (degrees j) 4 = 2^n * (9*n^3 + 9*n - 2) := by
  rw [Nat.mul_sub,← pow_succ]
  exact Nat.eq_sub_of_add_eq (budget_eq_add j)

end
end Max.Hypotheses.PolyMax.Sheet.Relative
