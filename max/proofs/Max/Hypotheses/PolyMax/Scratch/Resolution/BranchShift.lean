import Max.Hypotheses.PolyMax.Scratch.Resolution.SplitScale

/-! # An operator bound on changes of the field derivative

This estimate controls the derivative itself even when its minimum
gain is zero. It will constrain the orientation of every chord between
two equilibria in the comparison ball.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchShift

open Electrostatics Conditioned SplitScale

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x y z : Space}

private theorem step (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (hy : dist x y ≤ reach p x L) (v : Space) (hv : ‖v‖ = reach p x L) :
    (2:ℝ)^L * ‖fderiv ℝ (field p q) x v - fderiv ℝ (field p q) y v‖ ≤
      slope p q x * ‖v‖ / 4 := by
  have dy : dist y (y+v) = reach p x L := (dist_self_add_right _ _).trans hv
  have yb : dist x y ≤ 2 * reach p x L := by linarith [reach_pos off L]
  have zb : dist x (y+v) ≤ 2 * reach p x L := by linarith [dist_triangle x y (y+v)]
  let F := field p q
  let D := fderiv ℝ F
  let E (a b : Space) := F b - F a - D a (b-a)
  have eq : D x v - D y v = E y (y+v) + E x y - E x (y+v) := by
    dsimp [E]
    rw [add_sub_cancel_left,show y+v-x = (y-x)+v by abel,map_add]
    abel
  have le : ‖D x v - D y v‖ ≤ ‖E y (y+v)‖ + ‖E x y‖ + ‖E x (y+v)‖ := by
    rw [eq]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have b := mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2^L)
  have first := error active off (centre off L) yb
  have next := error active off yb zb
  have last := error active off (centre off L) zb
  rw [dy] at next
  have sx := (slope_pos active off).le
  dsimp only [F,D,E] at b
  rw [hv]
  linarith only [b,first,next,last,mul_le_mul_of_nonneg_left hy sx,
    mul_le_mul_of_nonneg_left zb sx]

theorem change (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (hy : dist x y ≤ reach p x L) (v : Space) :
    (2:ℝ)^L * ‖fderiv ℝ (field p q) x v - fderiv ℝ (field p q) y v‖ ≤
      slope p q x * ‖v‖ / 4 := by
  by_cases hn : v = 0
  · simp [hn]
  let a := reach p x L / ‖v‖
  have nv := norm_pos_iff.mpr hn
  have ha : 0 < a := div_pos (reach_pos off L) nv
  have eq : ‖a • v‖ = reach p x L := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact div_mul_cancel₀ _ nv.ne'
  have h := step active off hy (a • v) eq
  rw [map_smul,map_smul,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at h
  apply le_of_mul_le_mul_left _ ha
  linarith only [h]

/-- Both endpoints can be approximate, provided their field difference is sufficiently small. -/
theorem chord (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (hy : dist x y ≤ reach p x L) (hz : dist x z ≤ reach p x L)
    (small : (2:ℝ)^L * ‖field p q z - field p q y‖ ≤ slope p q x * dist y z / 8) :
    (2:ℝ)^L * ‖fderiv ℝ (field p q) x (z-y)‖ ≤ slope p q x * ‖z-y‖ / 2 := by
  have rp := reach_pos off L
  have er := error active off (show dist x y ≤ 2 * reach p x L by linarith)
    (show dist x z ≤ 2 * reach p x L by linarith)
  let a := fderiv ℝ (field p q) x (z-y)
  let b := fderiv ℝ (field p q) y (z-y)
  let c := field p q z - field p q y
  have tri : ‖a‖ ≤ ‖a-b‖ + ‖c-b‖ + ‖c‖ := by
    have le := norm_le_norm_sub_add b c
    rw [norm_sub_rev] at le
    linarith only [le,norm_le_norm_sub_add a b]
  have main := mul_le_mul_of_nonneg_left tri (by positivity : (0:ℝ) ≤ 2^L)
  dsimp only [a,b,c] at main
  have shift := change active off hy (z-y)
  rw [← dist_eq_norm z y,dist_comm z y] at shift ⊢
  linarith only [er,small,main,shift,mul_nonneg (slope_pos active off).le
    (dist_nonneg (x := y) (y := z))]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchShift
