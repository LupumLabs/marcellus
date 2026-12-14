import Max.Contact.GuardedLinearCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-! Exact controls for strictness, split coverage, and guard eligibility. -/

namespace Max.GuardedLinearCertificate.Controls

set_option autoImplicit false

private def line (slope intercept : ℚ) (strict : Bool) : Row 1 :=
  ⟨fun _ => slope, intercept, strict⟩

private def tie (strict : Bool) : Problem 1 :=
  ⟨[line 1 (-1 / 2) strict, line (-2) 1 false], []⟩

private def tieTerms : List Term := [⟨.premise 0, 3 / 2⟩, ⟨.premise 1, 3 / 4⟩]

theorem strict_tie_accepted : (tie true).check (.leaf tieTerms) = true := by decide +kernel

theorem weak_tie_rejected : (tie false).check (.leaf tieTerms) = false := by decide +kernel

theorem zero_weight_strict_rejected :
    (Problem.mk ((tie false).premises ++ [line 0 1 true]) []).check
      (.leaf (tieTerms ++ [⟨.premise 2, 0⟩])) = false := by decide +kernel

theorem negative_weight_rejected :
    (Problem.mk [line 1 0 false, line 1 1 false] []).check
      (.leaf [⟨.premise 0, 1⟩, ⟨.premise 1, -1⟩]) = false := by decide +kernel

private def residual : Problem 2 :=
  ⟨[⟨fun i => if i = 1 then 1 else 0, -1, false⟩], []⟩

theorem uncanceled_coordinate_rejected :
    residual.check (.leaf [⟨.premise 0, 1⟩]) = false := by decide +kernel

theorem unknown_guard_rejected :
    (tie true).check (.split 0 (.leaf tieTerms) (.leaf tieTerms)) = false := by decide +kernel

-- The variable is the eligibility margin. The occupation row supplies an upper bound.
private def occupationGuard (strict : Bool) : Guard 1 :=
  ⟨line 1 0 strict, [line (-1) (-1 / 2) false]⟩

private def eligibility (strict : Bool) : Problem 1 :=
  ⟨[line 1 0 false], [occupationGuard strict]⟩

private def active : Certificate :=
  .leaf [⟨.premise 0, 1⟩, ⟨.guarded 0 0, 1⟩]

private def inactive : Certificate :=
  .leaf [⟨.premise 0, 1⟩, ⟨.branch 0 false, 1⟩]

theorem inclusive_gate_accepts_cover :
    (eligibility false).check (.split 0 active inactive) = true := by decide +kernel

theorem inclusive_gate_needs_true_child :
    (eligibility false).check (.split 0 (.leaf []) inactive) = false := by decide +kernel

theorem strict_gate_rejects_equality_hole :
    (eligibility true).check (.split 0 active inactive) = false := by decide +kernel

theorem inactive_occupation_row_rejected :
    (eligibility true).check (.split 0 active active) = false := by decide +kernel

theorem unestablished_occupation_row_rejected :
    (eligibility true).check active = false := by decide +kernel

private def twoGuards : Problem 1 :=
  ⟨[line 1 0 false], [⟨line 1 0 false, []⟩, occupationGuard true]⟩

theorem different_guard_cannot_activate_occupation :
    twoGuards.check (.split 0 (.leaf [⟨.premise 0, 1⟩, ⟨.guarded 1 0, 1⟩]) inactive) = false := by
  decide +kernel

theorem strict_gate_equality_is_feasible :
    (eligibility true).PremisesHold (fun _ => 0) ∧
      (eligibility true).GuardedRowsHold (fun _ => 0) := by
  constructor
  · intro row mem
    have eq : row = line 1 0 false := by simpa [eligibility] using mem
    subst row
    simp [line, Row.Holds, Row.eval]
  · intro guard mem
    have eq : guard = occupationGuard true := by simpa [eligibility] using mem
    subst guard
    simp [occupationGuard, line, Row.Holds, Row.eval]

private def wrongSide : Problem 1 :=
  ⟨[line (-1) 0 false], [⟨line 1 0 true, []⟩]⟩

private def useTrueSide : Certificate :=
  .leaf [⟨.premise 0, 1⟩, ⟨.branch 0 true, 1⟩]

theorem wrong_guard_side_rejected :
    wrongSide.check (.split 0 useTrueSide useTrueSide) = false := by decide +kernel

-- Coordinates are H, z, y in that order.
private def terminalNonnegativityProblem : Problem 3 :=
  ⟨[⟨![0, 1, 0], 0, false⟩,
    ⟨![1, -62 / 125, 0], 0, true⟩,
    ⟨![-1 / 3, -33 / 100, 29 / 25], 0, true⟩,
    ⟨![-29 / 100, 291 / 500, -29 / 25], 0, true⟩], []⟩

private def terminalNonnegativityCertificate : Certificate :=
  .leaf [⟨.premise 0, 2144 / 37500⟩, ⟨.premise 1, 187 / 300⟩,
    ⟨.premise 2, 1⟩, ⟨.premise 3, 1⟩]

theorem terminal_nonnegativity_replays :
    terminalNonnegativityProblem.check terminalNonnegativityCertificate = true := by decide +kernel

/-- The published terminal affine contradiction after establishing improved occupation eligibility. -/
theorem terminal_nonnegativity_contradiction {H z y : ℝ} (zNonnegative : 0 ≤ z)
    (height : 0 < H - (62 / 125) * z)
    (occupation : 0 < (29 / 25) * y - H / 3 - (33 / 100) * z)
    (coefficient : 0 < (291 / 500) * z - (29 / 100) * H - (29 / 25) * y) : False := by
  apply Problem.check_sound terminal_nonnegativity_replays (x := ![H, z, y])
  · intro row mem
    simp only [terminalNonnegativityProblem, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp only [Row.Holds, ↓reduceIte]
    · exact le_of_le_of_eq zNonnegative (by
        norm_num [Row.eval, Fin.sum_univ_three, Matrix.cons_val_two])
    · exact lt_of_lt_of_eq height (by
        norm_num [Row.eval, Fin.sum_univ_three, Matrix.cons_val_two]
        ring)
    · exact lt_of_lt_of_eq occupation (by
        norm_num [Row.eval, Fin.sum_univ_three, Matrix.cons_val_two]
        ring)
    · exact lt_of_lt_of_eq coefficient (by
        norm_num [Row.eval, Fin.sum_univ_three, Matrix.cons_val_two]
        ring)
  · simp [Problem.GuardedRowsHold, terminalNonnegativityProblem]

end Max.GuardedLinearCertificate.Controls
