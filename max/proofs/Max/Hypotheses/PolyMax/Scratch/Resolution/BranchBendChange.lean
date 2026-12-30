import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendCompare

/-! # A height-proportional bound for the Jacobian variation

For a chord of length r, take a second chord in the requested
direction and with the same length. Three Taylor errors then control
the Jacobian shift. The bound is linear in r, including r=0, and
requires only pole clearance at the original centre.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendChange

open Electrostatics Conditioned SplitScale BranchBendCompare

set_option autoImplicit false
noncomputable section

variable {n M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y v : Space}

theorem nonneg (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) : 0 ≤ rate p q x := by
  have gp := gap_pos off
  have sp : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  unfold rate
  positivity

private theorem step (off : ∀ i, x ≠ p i) (q : Fin n → ℝ)
    (near : 2*dist x y ≤ reach p x M) (hv : ‖v‖ = dist x y) :
    ‖fderiv ℝ (field p q) x v - fderiv ℝ (field p q) y v‖ ≤
      6*rate p q x*dist x y*‖v‖ := by
  have xx : dist x x ≤ reach p x M := by rw [dist_self]; exact (reach_pos off M).le
  have xy : dist x y ≤ reach p x M := by linarith [dist_nonneg (x := x) (y := y)]
  have ly : dist y (y+v) = dist x y := (dist_self_add_right ..).trans hv
  have size : ‖y+v-x‖ ≤ 2*dist x y := by
    rw [← dist_eq_norm,dist_comm]
    linarith [dist_triangle x y (y+v)]
  have xz : dist x (y+v) ≤ reach p x M := by
    rw [dist_comm,dist_eq_norm]
    exact size.trans near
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
  have a := quadratic off q xy xz
  have b := quadratic off q xx xy
  have c := (quadratic off q xx xz).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) size 2) (nonneg off q))
  rw [add_sub_cancel_left,hv] at a
  rw [← dist_eq_norm y x,dist_comm y x] at b
  rw [hv]
  dsimp only [E,D,F] at le
  rw [add_sub_cancel_left] at le
  linarith only [a,b,c,le]

theorem change (off : ∀ i, x ≠ p i) (q : Fin n → ℝ)
    (near : 2*dist x y ≤ reach p x M) (v : Space) :
    ‖fderiv ℝ (field p q) x v - fderiv ℝ (field p q) y v‖ ≤
      6*rate p q x*dist x y*‖v‖ := by
  by_cases eq : x = y
  · simp [eq]
  by_cases zv : v = 0
  · simp [zv]
  let a := dist x y / ‖v‖
  have nv := norm_pos_iff.mpr zv
  have ap : 0 < a := div_pos (dist_pos.mpr eq) nv
  have len : ‖a • v‖ = dist x y := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ap]
    exact div_mul_cancel₀ _ nv.ne'
  have h := step off q near len
  rw [map_smul,map_smul,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ap] at h
  apply le_of_mul_le_mul_left _ ap
  linarith only [h]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBendChange
