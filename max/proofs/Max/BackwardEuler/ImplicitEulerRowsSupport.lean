import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.Linarith

/-! # Support of the exact implicit Euler coefficients

The unique coefficient rows can be dense even when the forward rows are sparse.
At positive duration the support is exactly the set reached by positive forward edges.
-/

namespace Max.ImplicitEulerRows

set_option autoImplicit false

open Matrix
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Forward reachability includes the starting index, even without a self edge. -/
abbrev Reaches (W : Matrix I I ℚ) : I → I → Prop :=
  Relation.ReflTransGen (fun i j => 0 < W i j)

private theorem zero_of_not_reaches {W V : Matrix I I ℚ} {γ : ℚ}
    (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hW : W ∈ rowStochastic ℚ I) (hV : ∀ i j, 0 ≤ V i j)
    (solved : V * (1 - γ • W) = (1 - γ) • (1 : Matrix I I ℚ)) {i j : I}
    (hj : ¬ Reaches W i j) : V i j = 0 := by
  classical
  let outside : I → ℚ := fun k => if Reaches W i k then 0 else 1
  have h0 (k : I) : 0 ≤ outside k := by dsimp [outside]; split <;> norm_num
  have h1 (k : I) : outside k ≤ 1 := by dsimp [outside]; split <;> norm_num
  have atStart : outside i = 0 := if_pos .refl
  have step_le (k : I) : (W *ᵥ outside) k ≤ outside k := by
    by_cases hk : Reaches W i k
    · rw [show outside k = 0 from if_pos hk, mulVec, dotProduct]
      calc
        _ = ∑ _l : I, (0 : ℚ) := by
          apply Finset.sum_congr rfl
          intro l _
          by_cases hl : Reaches W i l
          · rw [show outside l = 0 from if_pos hl, mul_zero]
          · have noEdge : ¬ 0 < W k l := fun edge => hl (hk.tail edge)
            rw [le_antisymm (le_of_not_gt noEdge) (nonneg_of_mem_rowStochastic hW), zero_mul]
        _ ≤ 0 := by simp
    · rw [show outside k = 1 from if_neg hk, mulVec, dotProduct]
      calc
        _ ≤ ∑ l, W k l * 1 := Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (h1 l) (nonneg_of_mem_rowStochastic hW)
        _ = 1 := by simpa using sum_row_of_mem_rowStochastic hW k
  have afterV : (V *ᵥ (W *ᵥ outside)) i ≤ (V *ᵥ outside) i :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (step_le k) (hV i k)
  have fromSolve := congrFun (congrArg (fun A : Matrix I I ℚ => A *ᵥ outside) solved) i
  rw [← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub, mulVec_smul,
    smul_mulVec, one_mulVec] at fromSolve
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, atStart, mul_zero] at fromSolve
  have hsmall : (1 - γ) * (V *ᵥ outside) i ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left afterV hγ
    linarith only [fromSolve, hmul]
  have hsum : (V *ᵥ outside) i ≤ 0 :=
    nonpos_of_mul_nonpos_right hsmall (sub_pos.mpr hγ₁)
  have hentry : V i j * outside j ≤ (V *ᵥ outside) i :=
    Finset.single_le_sum (fun k _ => mul_nonneg (hV i k) (h0 k)) (Finset.mem_univ j)
  rw [show outside j = 1 from if_neg hj, mul_one] at hentry
  exact le_antisymm (hentry.trans hsum) (hV i j)

/-- Positive damping includes every reachable index in the coefficient support. -/
theorem positive_iff_reaches {W V : Matrix I I ℚ} {γ : ℚ}
    (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hW : W ∈ rowStochastic ℚ I) (hV : ∀ i j, 0 ≤ V i j)
    (solved : V * (1 - γ • W) = (1 - γ) • (1 : Matrix I I ℚ)) (i j : I) :
    0 < V i j ↔ Reaches W i j := by
  classical
  constructor
  · intro positive
    by_contra hj
    exact positive.ne' (zero_of_not_reaches hγ.le hγ₁ hW hV solved hj)
  · intro reachable
    have entry (k : I) :
        V i k = (1 - γ) * (1 : Matrix I I ℚ) i k + γ * ∑ l, V i l * W l k := by
      have eq := congrFun (congrFun solved i) k
      change (V * (1 - γ • W)) i k = ((1 - γ) • (1 : Matrix I I ℚ)) i k at eq
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply] at eq
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at eq
      linarith only [eq]
    have nonnegative (a b : I) : 0 ≤ V i a * W a b :=
      mul_nonneg (hV i a) (nonneg_of_mem_rowStochastic hW)
    induction reachable with
    | refl =>
      rw [entry i, one_apply_eq, mul_one]
      exact add_pos_of_pos_of_nonneg (sub_pos.mpr hγ₁)
        (mul_nonneg hγ.le (Finset.sum_nonneg (fun l _ => nonnegative l i)))
    | @tail k l _ edge positive =>
      have hsum : 0 < ∑ s, V i s * W s l :=
        (mul_pos positive edge).trans_le
          (Finset.single_le_sum (fun s _ => nonnegative s l) (Finset.mem_univ k))
      have hdiag : 0 ≤ (1 : Matrix I I ℚ) i l := by rw [one_apply]; split <;> norm_num
      rw [entry l]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hγ₁.le) hdiag) (mul_pos hγ hsum)

/-- info: 'Max.ImplicitEulerRows.positive_iff_reaches' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_iff_reaches

end Max.ImplicitEulerRows
