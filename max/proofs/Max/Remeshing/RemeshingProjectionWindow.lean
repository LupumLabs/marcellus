import Max.Remeshing.RemeshingProjectionCycle

/-! # Weighted window checks in the initial physical coordinates -/

namespace Max.RemeshingProjectionWindow

open RemeshingProjectionCycle
open LinearMap (BilinForm)
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A lower quadratic charge on the input of a full target projection. -/
structure WindowStep (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  target : Projection H
  charge : BilinForm ℝ H

/-- Every later form is pulled back along the actual preceding targets. -/
def windowForm : List (WindowStep H) → BilinForm ℝ H
  | [] => 0
  | event :: tail =>
      event.charge + (windowForm tail).comp event.target.toLinearMap event.target.toLinearMap

/-- Each local comparison only needs to hold at its actual incoming state. -/
def ChargesBounded : List (WindowStep H) → H → Prop
  | [], _ => True
  | event :: tail, x =>
      0 ≤ event.charge x x ∧ event.charge x x ≤ ‖x - event.target x‖ ^ 2 ∧
        ChargesBounded tail (event.target x)

/-- The pulled charges are bounded by the exact doubled energy receipt. -/
theorem windowForm_le_loss (w : List (WindowStep H)) (x : H) (sound : ChargesBounded w x) :
    0 ≤ windowForm w x x ∧ windowForm w x x ≤ 2 * loss (w.map WindowStep.target) x := by
  induction w generalizing x with
  | nil => simp [windowForm, loss]
  | cons event tail ih =>
    obtain ⟨lower, upper, rest⟩ := sound
    have tailBound := ih (event.target x) rest
    change 0 ≤ event.charge x x + windowForm tail (event.target x) (event.target x) ∧
      event.charge x x + windowForm tail (event.target x) (event.target x) ≤
        2 * (‖x - event.target x‖ ^ 2 / 2 +
          loss (tail.map WindowStep.target) (event.target x))
    exact ⟨add_nonneg lower tailBound.1, by linarith [tailBound.2]⟩

/-- A positive window gap relative to a common fixed subspace bounds endpoint
displacement, with every charge evaluated along the actual word. -/
theorem displacement_le (w : List (WindowStep H)) (common : Projection H) (x : H)
    (γ : ℝ) (positive : 0 < γ) (sound : ChargesBounded w x)
    (fixed : ∀ event ∈ w, event.target (common x) = common x)
    (gap : γ * ‖x - common x‖ ^ 2 ≤ windowForm w x x) :
    ‖wordMap (w.map WindowStep.target) x - x‖ ≤
      2 * Real.sqrt (2 * loss (w.map WindowStep.target) x / γ) := by
  let targets := w.map WindowStep.target
  have preserves : wordMap targets (common x) = common x := by
    apply wordMap_fixes
    intro p hp
    obtain ⟨event, he, rfl⟩ := List.mem_map.mp hp
    exact fixed event he
  have shift :
      wordMap targets x - x = wordMap targets (x - common x) - (x - common x) := by
    rw [map_sub, preserves]
    abel
  have radius : ‖x - common x‖ ≤ Real.sqrt (2 * loss targets x / γ) := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ positive).mpr
    rw [mul_comm]
    exact gap.trans (windowForm_le_loss w x sound).2
  change ‖wordMap targets x - x‖ ≤ 2 * Real.sqrt (2 * loss targets x / γ)
  rw [shift]
  have bound := (norm_sub_le (wordMap targets (x - common x)) (x - common x)).trans
    (add_le_add (wordMap_contraction targets (x - common x)) le_rfl)
  linarith

/-- The window gap protects any one fixed signed instrument on the common frame. -/
theorem signed_read_le (w : List (WindowStep H)) (common : Projection H) (g x : H)
    (γ : ℝ) (positive : 0 < γ) (sound : ChargesBounded w x)
    (fixed : ∀ event ∈ w, event.target (common x) = common x)
    (gap : γ * ‖x - common x‖ ^ 2 ≤ windowForm w x x) :
    |⟪g, wordMap (w.map WindowStep.target) x - x⟫_ℝ| ≤
      ‖g‖ * (2 * Real.sqrt (2 * loss (w.map WindowStep.target) x / γ)) :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (displacement_le w common x γ positive sound fixed gap) (norm_nonneg g))

end Max.RemeshingProjectionWindow
