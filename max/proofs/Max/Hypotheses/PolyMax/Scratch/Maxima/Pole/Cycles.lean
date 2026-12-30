import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Chain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Five cycle tests for three candidate maxima

The diagonal is deliberately ignored. The longest simple paths to vertex zero give
explicit feasible levels in the weak case. The negative of the largest cycle mean
is the greatest common slack, so the strict test is exact as well. Neither test
constructs Coulomb charges or makes the levels values of a prescribed potential.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Cycles

set_option autoImplicit false
noncomputable section

variable {Ψ : Fin 3 → Fin 3 → ℝ}

/-- Feasibility of the six level comparisons with common slack r. -/
def Compatible (Ψ : Fin 3 → Fin 3 → ℝ) (r : ℝ := 0) : Prop :=
  ∃ c : Fin 3 → ℝ, ∀ i j, i ≠ j → Ψ i j + r ≤ c i - c j

/-- Each of the six comparisons is strict. -/
def Strict (Ψ : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∃ c : Fin 3 → ℝ, ∀ i j, i ≠ j → Ψ i j < c i - c j

/-- The three unoriented pairs and the two orientations of the triangle. -/
def Five (Ψ : Fin 3 → Fin 3 → ℝ) : Prop :=
  Ψ 0 1 + Ψ 1 0 ≤ 0 ∧ Ψ 0 2 + Ψ 2 0 ≤ 0 ∧ Ψ 1 2 + Ψ 2 1 ≤ 0 ∧
  Ψ 0 1 + Ψ 1 2 + Ψ 2 0 ≤ 0 ∧ Ψ 0 2 + Ψ 2 1 + Ψ 1 0 ≤ 0

/-- All five simple cycles have strictly negative total. -/
def FiveStrict (Ψ : Fin 3 → Fin 3 → ℝ) : Prop :=
  Ψ 0 1 + Ψ 1 0 < 0 ∧ Ψ 0 2 + Ψ 2 0 < 0 ∧ Ψ 1 2 + Ψ 2 1 < 0 ∧
  Ψ 0 1 + Ψ 1 2 + Ψ 2 0 < 0 ∧ Ψ 0 2 + Ψ 2 1 + Ψ 1 0 < 0

/-- Maximal common slack allowed by the cycle sums. -/
def margin (Ψ : Fin 3 → Fin 3 → ℝ) : ℝ :=
  min (-(Ψ 0 1 + Ψ 1 0) / 2)
    (min (-(Ψ 0 2 + Ψ 2 0) / 2)
      (min (-(Ψ 1 2 + Ψ 2 1) / 2)
        (min (-(Ψ 0 1 + Ψ 1 2 + Ψ 2 0) / 3) (-(Ψ 0 2 + Ψ 2 1 + Ψ 1 0) / 3))))

/-- Longest simple path from each vertex to 0, with reference level zero. -/
def levels (Ψ : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, max (Ψ 1 0) (Ψ 1 2 + Ψ 2 0), max (Ψ 2 0) (Ψ 2 1 + Ψ 1 0)]

/-- Removing a repeated segment of a path cannot lower its weight. On three
vertices the only nontrivial cases are the two ways of using the 1–2 pair. -/
theorem levels_spec (h : Five Ψ) (i j : Fin 3) (ne : i ≠ j) :
    Ψ i j ≤ levels Ψ i - levels Ψ j := by
  obtain ⟨h01, h02, h12, h012, h021⟩ := h
  fin_cases i <;> fin_cases j <;> simp [levels] at ne ⊢
  · apply le_neg_of_le_neg
    exact max_le (by linarith) (by linarith)
  · apply le_neg_of_le_neg
    exact max_le (by linarith) (by linarith)
  · rw [le_sub_iff_add_le, add_max]
    exact max_le (le_max_right _ _) (le_trans (by linarith : _ ≤ Ψ 1 0) (le_max_left _ _))
  · rw [le_sub_iff_add_le, add_max]
    exact max_le (le_max_right _ _) (le_trans (by linarith : _ ≤ Ψ 2 0) (le_max_left _ _))

/-- The forward implication uses Chain, with the diagonal normalized to zero. -/
theorem five_of_compatible (h : Compatible Ψ) : Five Ψ := by
  obtain ⟨c, hc⟩ := h
  let A (i j : Fin 3) := if i = j then 0 else Ψ i j
  have hA (i j : Fin 3) : A i j ≤ c i - c j := by
    by_cases e : i = j
    · simp [A, e]
    simpa [A, e] using hc i j e
  simpa [Five, A] using And.intro (Chain.two_cycle c A hA 0 1)
    ⟨Chain.two_cycle c A hA 0 2, Chain.two_cycle c A hA 1 2,
      Chain.three_cycle c A hA 0 1 2, Chain.three_cycle c A hA 0 2 1⟩

/-- Exact weak compatibility. There is no condition on the three diagonal entries. -/
theorem compatible_iff : Compatible Ψ ↔ Five Ψ := by
  refine ⟨five_of_compatible, fun h => ⟨levels Ψ, fun i j hij => ?_⟩⟩
  simpa only [add_zero] using levels_spec h i j hij

/-- Exact common slack, with the upper endpoint attained. -/
theorem compatible_iff_margin (r : ℝ) : Compatible Ψ r ↔ r ≤ margin Ψ := by
  have h : Compatible Ψ r ↔ Compatible (fun i j => Ψ i j + r) := by
    simp [Compatible]
  rw [h, compatible_iff]
  simp only [Five, margin, le_min_iff]
  constructor <;> rintro ⟨a, b, c, d, e⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The smallest of the five bounds on the slack is positive exactly in the strict case. -/
theorem margin_pos : 0 < margin Ψ ↔ FiveStrict Ψ := by
  simp only [margin, FiveStrict, lt_min_iff]
  constructor <;> rintro ⟨a, b, c, d, e⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Strict compatibility is equivalent to the five strict cycle tests. -/
theorem strict_iff : Strict Ψ ↔ FiveStrict Ψ := by
  constructor
  · rintro ⟨c, hc⟩
    have a := hc 0 1 (by decide)
    have b := hc 0 2 (by decide)
    have d := hc 1 0 (by decide)
    have e := hc 1 2 (by decide)
    have f := hc 2 0 (by decide)
    have g := hc 2 1 (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  intro h
  have hpos := margin_pos.mpr h
  obtain ⟨c, hc⟩ := (compatible_iff_margin (Ψ := Ψ) (margin Ψ)).mpr le_rfl
  exact ⟨c, fun i j hij => lt_of_lt_of_le (lt_add_of_pos_right _ hpos) (hc i j hij)⟩

/-- For a defect vanishing on the diagonal this is compatibility at every ordered pair,
as used by the arbitrary-path lemmas in Chain. -/
theorem full_iff (diag : ∀ i, Ψ i i ≤ 0) :
    (∃ c : Fin 3 → ℝ, ∀ i j, Ψ i j ≤ c i - c j) ↔ Five Ψ := by
  rw [← compatible_iff]
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c, fun i j _ => by simpa using h i j⟩
  rintro ⟨c, h⟩
  refine ⟨c, fun i j => ?_⟩
  by_cases e : i = j
  · simpa [e] using diag j
  simpa using h i j e

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Cycles
