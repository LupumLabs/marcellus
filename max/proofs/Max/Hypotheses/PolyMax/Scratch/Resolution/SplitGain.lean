import Max.Hypotheses.PolyMax.Scratch.Resolution.SplitScale

/-! # Derivative control passes to a whole ball

To bound the change of derivative in a given direction, test a vector
of length exactly the radius. Three Taylor remainders then suffice,
including one at the observation point. In particular, throughout the
ball the error on any chord is bounded by one eighth of the norm of
its linear term at the starting point.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.SplitGain

open Electrostatics Conditioned SplitScale

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x y z : Space}

private theorem four {a b c d e : Space} (h : a = b+c+d-e) :
    ‖a‖ ≤ ‖b‖+‖c‖+‖d‖+‖e‖ := by
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)

private theorem step (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (g : Gain p q x L) (hy : dist x y ≤ reach p x L) (v : Space) (hv : ‖v‖ = reach p x L) :
    slope p q x * ‖v‖ ≤ 2*(2:ℝ)^L * ‖fderiv ℝ (field p q) y v‖ := by
  have dy : dist y (y+v) = reach p x L := (dist_self_add_right _ _).trans hv
  have yb : dist x y ≤ 2 * reach p x L := by linarith [reach_pos off L]
  have zb : dist x (y+v) ≤ 2 * reach p x L := by linarith [dist_triangle x y (y+v)]
  have sx := (slope_pos active off).le
  let F := field p q
  let D := fderiv ℝ F
  let E (a b : Space) := F b - F a - D a (b-a)
  have eq : D x v = D y v + E y (y+v) + E x y - E x (y+v) := by
    dsimp [E]
    rw [add_sub_cancel_left,show y+v-x = (y-x)+v by abel,map_add]
    abel
  have de := mul_le_mul_of_nonneg_left (four eq) (by positivity : (0:ℝ) ≤ 2^L)
  have first := error active off (centre off L) yb
  have next := error active off yb zb
  have last := error active off (centre off L) zb
  rw [dy] at next
  have main := (g v).trans de
  dsimp only [F,D,E] at main
  rw [hv] at main ⊢
  linarith only [main,first,next,last,mul_le_mul_of_nonneg_left hy sx,
    mul_le_mul_of_nonneg_left zb sx,mul_nonneg sx (reach_pos off L).le]

/-- Gain persists with loss at most a factor two, measured against the original slope. -/
theorem nearby (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (g : Gain p q x L) (hy : dist x y ≤ reach p x L) (v : Space) :
    slope p q x * ‖v‖ ≤ 2*(2:ℝ)^L * ‖fderiv ℝ (field p q) y v‖ := by
  by_cases hn : v = 0
  · simp [hn]
  let a := reach p x L / ‖v‖
  have nv := norm_pos_iff.mpr hn
  have ha : 0 < a := div_pos (reach_pos off L) nv
  have eq : ‖a • v‖ = reach p x L := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact div_mul_cancel₀ _ nv.ne'
  have h := step active off g hy (a • v) eq
  rw [norm_smul,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at h
  apply le_of_mul_le_mul_left _ ha
  linarith only [h]

/-- Every short chord in the ball is approximated relatively by its linearization. -/
theorem relative (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (g : Gain p q x L) (hy : dist x y ≤ reach p x L) (hz : dist x z ≤ reach p x L) :
    ‖field p q z - field p q y - fderiv ℝ (field p q) y (z-y)‖ ≤
      ‖fderiv ℝ (field p q) y (z-y)‖ / 8 := by
  have a := nearby active off g hy (z-y)
  rw [← dist_eq_norm,dist_comm z y] at a
  have rt := reach_pos off L
  have e := error active off (show dist x y ≤ 2 * reach p x L by linarith)
    (show dist x z ≤ 2 * reach p x L by linarith)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^L)
  linarith only [a,e]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.SplitGain
