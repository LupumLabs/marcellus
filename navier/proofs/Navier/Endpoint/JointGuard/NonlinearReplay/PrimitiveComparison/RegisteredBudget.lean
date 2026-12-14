import Navier.Endpoint.JointGuard.NonlinearReplay.Variation

/-! The registered interpolation geometry and the finite reserve for the primitive budget. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison.RegisteredBudget

open Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay
open Navier.Endpoint.JointGuard.NonlinearReplay

private noncomputable def face (cells : ℕ) (shifted : Bool) (i : ℕ) : ℝ :=
  (registeredFace cells shifted i : ℝ) / (3 * cells)

private theorem unshiftedUnits (cells i : ℕ) :
    registeredFace cells false i = 3 * i := by simp [registeredFace_eq]

private theorem shiftedInnerUnits {cells i : ℕ} (positive : 0 < i) (interior : i < cells) :
    registeredFace cells true i = 3 * i + 1 := by simp [registeredFace_eq, positive, interior]

private theorem scaled_distances {cells lo mid hi left right : ℕ}
    (positive : 0 < cells) (leftDistance : lo + left = mid) (rightDistance : mid + right = hi)
    (small : left * right ≤ 3) :
    let scale : ℝ := 3 * cells
    (lo : ℝ) / scale ≤ (mid : ℝ) / scale ∧
      (mid : ℝ) / scale ≤ (hi : ℝ) / scale ∧
      ((mid : ℝ) / scale - (lo : ℝ) / scale) *
        ((hi : ℝ) / scale - (mid : ℝ) / scale) ≤ 1 / (3 * (cells : ℝ) ^ 2) := by
  dsimp only
  have cellsReal : 0 < (cells : ℝ) := by exact_mod_cast positive
  have scale : 0 < 3 * (cells : ℝ) := by positivity
  have leftReal : (lo : ℝ) + left = mid := by exact_mod_cast leftDistance
  have rightReal : (mid : ℝ) + right = hi := by exact_mod_cast rightDistance
  have leftEdge : (lo : ℝ) / (3 * cells) ≤ (mid : ℝ) / (3 * cells) := by
    apply div_le_div_of_nonneg_right _ scale.le
    linarith only [leftReal, Nat.cast_nonneg (α := ℝ) left]
  have rightEdge : (mid : ℝ) / (3 * cells) ≤ (hi : ℝ) / (3 * cells) := by
    apply div_le_div_of_nonneg_right _ scale.le
    linarith only [rightReal, Nat.cast_nonneg (α := ℝ) right]
  have leftSub : (mid : ℝ) - lo = left := by linarith only [leftReal]
  have rightSub : (hi : ℝ) - mid = right := by linarith only [rightReal]
  refine ⟨leftEdge, rightEdge, ?_⟩
  rw [← sub_div, ← sub_div, leftSub, rightSub, div_mul_div_comm,
    show 3 * (cells : ℝ) * (3 * cells) = 9 * cells ^ 2 by ring]
  have smallReal : (left : ℝ) * (right : ℝ) ≤ 3 := by exact_mod_cast small
  calc
    _ ≤ 3 / (9 * (cells : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right smallReal (by positivity)
    _ = _ := by ring

/-- Both switch directions include the boundary-adjacent containing cells. -/
private theorem switch_face_units {cells i : ℕ} (positive : 0 < i) (interior : i < cells)
    (shifted : Bool) :
    ∃ j < cells,
      face cells shifted j ≤ face cells (!shifted) i ∧
      face cells (!shifted) i ≤ face cells shifted (j + 1) ∧
      (face cells (!shifted) i - face cells shifted j) *
        (face cells shifted (j + 1) - face cells (!shifted) i) ≤ 1 / (3 * (cells : ℝ)^2) := by
  have cellsPositive : 0 < cells := positive.trans interior
  cases shifted
  · refine ⟨i, interior, ?_⟩
    unfold face
    simp only [Bool.not_false, unshiftedUnits, shiftedInnerUnits positive interior]
    exact scaled_distances cellsPositive (left := 1) (right := 2) rfl (by omega) (by decide)
  · have next : i - 1 + 1 = i := by omega
    refine ⟨i - 1, by omega, ?_⟩
    unfold face
    simp only [Bool.not_true, unshiftedUnits, next, shiftedInnerUnits positive interior]
    by_cases first : i = 1
    · subst i
      simp only [Nat.sub_self, show registeredFace cells true 0 = 0 by simp [registeredFace_eq]]
      exact scaled_distances cellsPositive (left := 3) (right := 1) (by omega) (by omega) (by decide)
    · rw [shiftedInnerUnits (by omega : 0 < i - 1) (by omega : i - 1 < cells)]
      exact scaled_distances cellsPositive (left := 2) (right := 1) (by omega) (by omega) (by decide)

theorem switch_face_geometry {cells : ℕ} (positive : 0 < cells) (shifted : Bool)
    (i : Fin cells) (interior : 0 < i.val) :
    let src := registeredPartition cells positive shifted
    let x := (registeredPartition cells positive (!shifted)).left i
    ∃ j : Fin cells, src.left j ≤ x ∧ x ≤ src.right j ∧
      (x - src.left j) * (src.right j - x) ≤ 1 / (3 * (cells : ℝ)^2) := by
  obtain ⟨j, within, lo, hi, bound⟩ := switch_face_units interior i.isLt shifted
  exact ⟨⟨j, within⟩, lo, hi, bound⟩

noncomputable def nodalBudget (cells : ℕ) (time : ℝ) (switches : ℕ) (rounding : ℝ) : ℝ :=
  time * (3341 / (120000 * cells) + 1 / (500 * cells) + rounding) +
      13 * switches / (60 * (cells : ℝ) ^ 2)

noncomputable def primitiveBudget (cells : ℕ) (time : ℝ) (switches : ℕ) (rounding : ℝ) : ℝ :=
  nodalBudget cells time switches rounding + 13 / (45 * (cells : ℝ) ^ 2)

/-- Cadence turns the quadratic cost of each cut into a first-order total. -/
theorem primitiveBudget_le_cadence {cells switches : ℕ} {time rounding : ℝ}
    (positive : 0 < cells) (cadence : (switches : ℝ) ≤ (cells : ℝ) * time) :
    primitiveBudget cells time switches rounding ≤
      time * (29581 / (120000 * (cells : ℝ)) + rounding) + 13 / (45 * (cells : ℝ)^2) := by
  have cellsPos : 0 < (cells : ℝ) := Nat.cast_pos.mpr positive
  have remap : 13 * (switches : ℝ) / (60 * (cells : ℝ)^2) ≤ (13 / 60) / cells * time := by
    calc
      _ ≤ 13 * ((cells : ℝ) * time) / (60 * (cells : ℝ)^2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cadence (by norm_num)) (by positivity)
      _ = _ := by field_simp
  unfold primitiveBudget nodalBudget
  calc
    _ ≤ time * (3341 / (120000 * (cells : ℝ)) + 1 / (500 * (cells : ℝ)) + rounding) +
        (13 / 60) / cells * time + 13 / (45 * (cells : ℝ)^2) := by gcongr
    _ = _ := by ring

private theorem bracket_budget_le {cells switches : ℕ} {time rounding : ℝ}
    (width : 40 ≤ cells) (within : time ≤ 5 / 8)
    (cadence : (switches : ℝ) ≤ (cells : ℝ) * time) (nonnegative : 0 ≤ rounding)
    (precision : rounding ≤ 1 / 2 ^ 81) :
    primitiveBudget cells time switches rounding ≤ primitiveBudget 40 (5 / 8) 25 (1 / 2 ^ 81) := by
  have widthReal : (40 : ℝ) ≤ cells := by exact_mod_cast width
  have bound := primitiveBudget_le_cadence (by omega : 0 < cells) (rounding := rounding) cadence
  have charge : 29581 / (120000 * (cells : ℝ)) + rounding ≤
      29581 / (120000 * 40) + 1 / 2 ^ 81 := by
    gcongr
  have chargeNonneg : 0 ≤ 29581 / (120000 * (cells : ℝ)) + rounding := by
    positivity
  have timeCharge := mul_le_mul within charge chargeNonneg (by norm_num : (0 : ℝ) ≤ 5 / 8)
  have spatial : (13 : ℝ) / (45 * (cells : ℝ)^2) ≤ 13 / (45 * 40^2) := by gcongr
  refine bound.trans ?_
  norm_num [primitiveBudget, nodalBudget] at timeCharge spatial ⊢
  linarith only [timeCharge, spatial]

/-- A two-sided gap budget spends twice its allowance in the sign certificate. -/
theorem gap_reserve_at_least {cells switches : ℕ} {time rounding : ℝ}
    (width : 40 ≤ cells) (within : time ≤ 5 / 8)
    (cadence : (switches : ℝ) ≤ (cells : ℝ) * time) (nonnegative : 0 ≤ rounding)
    (precision : rounding ≤ 1 / 2 ^ 81) :
    (83589 / 10000000 : ℝ) <
      47381 / 4800000 - 2 * (3 / 16) * primitiveBudget cells time switches rounding := by
  have bound := bracket_budget_le width within cadence nonnegative precision
  have numeric : (83589 / 10000000 : ℝ) <
      47381 / 4800000 - 2 * (3 / 16) * primitiveBudget 40 (5 / 8) 25 (1 / 2 ^ 81) := by
    norm_num [primitiveBudget, nodalBudget]
  linarith only [bound, numeric]

end Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison.RegisteredBudget
