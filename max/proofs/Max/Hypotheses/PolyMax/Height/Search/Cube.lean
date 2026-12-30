import Max.Hypotheses.PolyMax.Height.Search.Objective
import Mathlib.Analysis.Real.Sqrt

/-! # From arbitrary real zeros to an interior minimum on the cube -/

namespace Max.Hypotheses.PolyMax.Height.Search

open Sampling

set_option autoImplicit false

variable {σ : Type} [Fintype σ] {p : Term σ}

/-- If the input has a zero, there is a zero of the compact objective. -/
theorem realize (zero : ∃ x : σ → ℝ, p.eval x = 0) :
    ∃ y : σ ⊕ σ → ℝ, ‖y‖ ≤ 1 ∧ value (form p) y = 0 := by
  obtain ⟨d,b,eq⟩ := p.specification
  obtain ⟨x,hx,bound⟩ := bounded_zero d b (by simp only [eq]; exact zero)
  rw [eq] at hx
  let R := zeroRadius (Fintype.card σ) p.degree (Nat.clog 2 (p.bound 1))
  have pos : (0 : ℝ) < R := by exact_mod_cast zeroRadius_pos _ _ _
  have sp : (scale p : ℝ) = 2 * R := by simp [scale,R]
  let u (i) := x i / (2 * (R : ℝ))
  let v (i) := Real.sqrt (1/4 - u i ^ 2)
  let y : σ ⊕ σ → ℝ := Sum.elim u v
  have small (i) : |u i| ≤ 1/2 := by
    dsimp only [u]
    rw [abs_div,abs_of_pos (by positivity : 0 < 2 * (R : ℝ)),
      div_le_iff₀ (by positivity)]
    exact (bound i).trans_eq (by change (R : ℝ) = _; ring)
  have circle (i) : u i ^ 2 + v i ^ 2 = 1/4 := by
    have h : 0 ≤ 1/4 - u i ^ 2 := by
      nlinarith [sq_abs (u i),small i,abs_nonneg (u i)]
    dsimp only [v]
    rw [Real.sq_sqrt h]
    ring
  refine ⟨y,cube.mpr ?_,?_⟩
  · rintro (i|i)
    · change |u i| ≤ 1
      linarith [small i]
    change |v i| ≤ 1
    nlinarith [circle i,sq_abs (v i),sq_nonneg (u i)]
  have get : (fun i => (scale p : ℝ) * y (.inl i)) = x := by
    ext i
    rw [sp]
    exact mul_div_cancel₀ _ (by positivity : (2 * (R : ℝ)) ≠ 0)
  have cancel (i) : penalty y i = 0 := by
    change (4 * (u i ^ 2 + v i ^ 2) - 1) ^ 2 = (0 : ℝ)
    rw [circle]
    norm_num
  simp [value_form,objective,get,hx,cancel]

theorem positive (none : ¬∃ x : σ → ℝ, p.eval x = 0) (y : σ ⊕ σ → ℝ) :
    0 < value (form p) y := by
  rw [value_form,objective]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (fun eq => none ⟨_,eq⟩))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A boundary coordinate makes its circle penalty at least nine. -/
theorem boundary (p : Term σ) (y : σ ⊕ σ → ℝ) (h : ‖y‖ = 1) :
    1 ≤ value (form p) y := by
  have small : ¬∀ i, ‖y i‖ < 1 := mt (pi_norm_lt_iff one_pos).mpr h.not_lt
  push Not at small
  obtain ⟨i,hi⟩ := small
  rw [Real.norm_eq_abs] at hi
  have large : ∃ j, 1 ≤ y (.inl j)^2 + y (.inr j)^2 := by
    rcases i with j|j
    · exact ⟨j,by nlinarith [sq_abs (y (.inl j)),sq_nonneg (y (.inr j))]⟩
    · exact ⟨j,by nlinarith [sq_abs (y (.inr j)),sq_nonneg (y (.inl j))]⟩
  obtain ⟨j,hj⟩ := large
  rw [value_form,objective]
  refine le_add_of_nonneg_of_le (sq_nonneg _) (le_trans ?_ (Finset.single_le_sum
    (f := penalty y) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)))
  unfold penalty
  nlinarith

end Max.Hypotheses.PolyMax.Height.Search
