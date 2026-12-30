import Max.Hypotheses.PolyMax.Witness.Fast
import Max.Hypotheses.PolyMax.Five.Data

/-! # Kernel verification of 24 boxes for five positive integer charges

The sites and charges are exact integers. Each rational box is checked
independently, including every rotated copy. Separation uses strict gaps
between coordinate intervals of the closed boxes.
-/

namespace Max.Hypotheses.PolyMax.Five

open Witness

set_option autoImplicit false

theorem distinct : Function.Injective sites := by
  have h : ∀ i j : Fin 5, i ≠ j → ∃ k, sites i k ≠ sites j k := by decide +kernel
  intro i j e
  by_contra ne
  obtain ⟨k, hk⟩ := h i j ne
  exact hk (congrFun e k)

theorem positive : ∀ i, 0 < charges i := by decide +kernel

private abbrev CenterOK (j : Fin 24) : Prop := Fast.Central 8 256 4096
  (fun i k => (sites i k : ℚ)) (fun i => (charges i : ℚ)) (boxes j)

-- Check one box at a time to keep kernel reduction local.
private theorem first (i : Fin 12) : CenterOK (Fin.castAdd 12 i) := by
  fin_cases i <;> decide +kernel

private theorem last (i : Fin 12) : CenterOK (Fin.natAdd 12 i) := by
  fin_cases i <;> decide +kernel

private theorem central : ∀ j, CenterOK j :=
  Fin.addCases (m := 12) (n := 12) (motive := CenterOK) first last

private theorem apart : ∀ j k : Fin 24, j ≠ k → Apart (boxes j) (boxes k) := by
  decide +kernel

/-- All 24 boxes satisfy the full polarized test. -/
theorem checked :
    (∀ j : Fin 24, Passes (fun i k => (sites i k : ℚ)) (fun i => (charges i : ℚ)) (boxes j)) ∧
      Pairwise (fun j k => Apart (boxes j) (boxes k)) := by
  refine ⟨fun j => (central j).passes ?_ ?_ ?_ ?_, fun i j => apart i j⟩ <;> decide +kernel

end Max.Hypotheses.PolyMax.Five
