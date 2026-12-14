import Max.Remeshing.RemeshingClosedInstrument
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Exact controls for closed endpoint reads -/

namespace Max.RemeshingClosedInstrumentRegressions

open RemeshingProjectionCycle RemeshingProjectionReadBudget RemeshingClosedInstrument
open scoped InnerProductSpace

set_option autoImplicit false

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def axis (i : Fin 2) : Plane := EuclideanSpace.single i 1

private theorem axis_inner (i j : Fin 2) :
    ⟪axis i, axis j⟫_ℝ = if i = j then 1 else 0 := by
  simp [axis, EuclideanSpace.inner_single_left]

private noncomputable def line (q : Plane) : Projection Plane :=
  Projection.ofSubmodule (Submodule.span ℝ {q})

private theorem line_apply (q x : Plane) : line q x = (⟪q, x⟫_ℝ / ‖q‖ ^ 2) • q :=
  Submodule.starProjection_singleton ℝ x

/-- A single diagonal target gives physical read 1/2 and base-projected read zero. -/
theorem open_endpoint_obstruction :
    ∃ (base target : Projection (EuclideanSpace ℝ (Fin 2)))
        (g v : EuclideanSpace ℝ (Fin 2)),
      base v = v ∧ base g = 0 ∧
      base (wordMap [target] v) ≠ wordMap [target] v ∧
      ⟪g, wordMap [target] v - v⟫_ℝ = 1 / 2 ∧
      ⟪base g, wordMap [target] v - v⟫_ℝ = 0 := by
  let v := axis 0
  let g := axis 1
  have vv : ⟪v, v⟫_ℝ = 1 := (axis_inner 0 0).trans (if_pos rfl)
  have gg : ⟪g, g⟫_ℝ = 1 := (axis_inner 1 1).trans (if_pos rfl)
  have vg : ⟪v, g⟫_ℝ = 0 := by simp [v, g, axis_inner]
  have gv := (real_inner_comm v g).trans vg
  have v_sq : ‖v‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq v).symm.trans vv
  have g_sq : ‖g‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq g).symm.trans gg
  let base := line v
  let target := line (v + g)
  have start : base v = v := by
    change line v v = v
    rw [line_apply, vv, v_sq, div_one, one_smul]
  have projected : base g = 0 := by
    change line v g = 0
    rw [line_apply, vg, zero_div, zero_smul]
  have diagonal_sq : ‖v + g‖ ^ 2 = 2 := calc
    _ = ‖v‖ ^ 2 + ‖g‖ ^ 2 := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real vg
    _ = 2 := by norm_num only [v_sq, g_sq, one_add_one_eq_two]
  have endpoint : wordMap [target] v = (1 / 2 : ℝ) • (v + g) := by
    rw [wordMap_single]
    change line (v + g) v = _
    rw [line_apply, diagonal_sq, inner_add_left, vv, gv, add_zero]
  have read : ⟪g, wordMap [target] v - v⟫_ℝ = 1 / 2 := by
    rw [endpoint, inner_sub_right, real_inner_smul_right, inner_add_right, gv, gg]
    norm_num
  have base_read : ⟪base g, wordMap [target] v - v⟫_ℝ = 0 := by rw [projected, inner_zero_left]
  refine ⟨base, target, g, v, start, projected, ?_, read, base_read⟩
  intro finish
  have equality := closed_read_eq base [target] g v start finish
  rw [read, base_read] at equality
  norm_num at equality

/-- The actual-target Cauchy–Schwarz coefficient one is attained by a closed word. -/
theorem closed_budget_attained :
    ∃ (base : Projection ℝ) (w : List (Projection ℝ)) (g v : ℝ),
      base v = v ∧ base (wordMap w v) = wordMap w v ∧
      readBudget w (base g) = 1 ∧ 2 * loss w v = 1 ∧
      |⟪g, wordMap w v - v⟫_ℝ| = 1 ∧ ‖wordMap w v - v‖ ^ 2 = 1 := by
  let base := Projection.ofSubmodule (⊤ : Submodule ℝ ℝ)
  let drop := Projection.ofSubmodule (⊥ : Submodule ℝ ℝ)
  have base_apply (x : ℝ) : base x = x := by
    change (⊤ : Submodule ℝ ℝ).starProjection x = x
    exact Submodule.starProjection_eq_self_iff.mpr (by simp)
  have drop_apply (x : ℝ) : drop x = 0 := by
    change (⊥ : Submodule ℝ ℝ).starProjection x = 0
    simp
  let w := [drop, base]
  have endpoint : wordMap w 1 = 0 := by simp [w, base_apply, drop_apply]
  refine ⟨base, w, 1, 1, base_apply _, base_apply _, ?_, ?_, ?_, ?_⟩
  · simp [w, readBudget, base_apply, drop_apply]
  · rw [word_loss, endpoint]
    simp
  · rw [endpoint, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq]
    norm_num
  · rw [endpoint, zero_sub, norm_neg, norm_one, one_pow]

end Max.RemeshingClosedInstrumentRegressions
