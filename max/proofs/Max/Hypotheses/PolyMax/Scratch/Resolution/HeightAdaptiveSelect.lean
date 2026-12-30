import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveHarmonic

/-! # A common third-order chart at radius gap / 2^(K+164)

First select a third-derivative level k ≤ K. Then select a second
level j ≤ 2k+74. If no test of a given order succeeds, use its last
level. At either level zero the corresponding absolute remainder
bound applies. The resulting chart is valid for arbitrary neighbouring
samples, with no flatness, size or visibility test away from the centre.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveSelect

open Electrostatics BranchSpectrum HeightAdaptiveKernelCover HeightAdaptiveThird
open HeightAdaptiveScale

set_option autoImplicit false
noncomputable section

variable {n K J k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {c : Space}

theorem third (good : Good p q K c) :
    ∃ k ≤ K, HeightAdaptiveCubic.Weak p q c k ∧ Good p q k c := by
  induction K with
  | zero => exact ⟨0,le_rfl,.inl rfl,good⟩
  | succ k ih =>
    by_cases high : BranchQuarticNormal.Large p q c k
    · obtain ⟨j,le,h⟩ := ih (.inr (.inr high))
      exact ⟨j,Nat.le_succ_of_le le,h⟩
    exact ⟨k+1,le_rfl,.inr high,good⟩

theorem second (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (J : ℕ) :
    ∃ j ≤ J, HeightAdaptiveCost.Weak p q c j ∧ (BranchBinarySlice.Large p q c j ∨ j = J) := by
  induction J with
  | zero => exact ⟨0,le_rfl,.inl rfl,.inr rfl⟩
  | succ j ih =>
    by_cases high : BranchBinarySlice.Large p q c j
    · obtain ⟨i,le,weak,big|rfl⟩ := ih
      · exact ⟨i,Nat.le_succ_of_le le,weak,.inl big⟩
      exact ⟨_,Nat.le_succ_of_le le,weak,.inl high⟩
    exact ⟨j+1,le_rfl,.inr high,.inr rfl⟩

theorem blend (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c)
    (weak : HeightAdaptiveCubic.Weak p q c k) (good : Good p q k c) :
    Chart p q (grid k) 0 c := by
  obtain ⟨j,order,small,choice⟩ := second p q c (2*k+74)
  by_cases flat : Flat p q c (level k j)
  · by_cases high : BranchBinarySlice.Large p q c j
    · exact HeightAdaptiveHarmonic.chart live root weak order flat high
    obtain rfl := choice.resolve_left high
    have early : Flat p q c (3*k+121) := by
      by_contra miss
      exact HeightAdaptiveQuartic.strong miss (by unfold level; omega) flat
    exact HeightAdaptiveQuartic.small live root early high
      ((good.resolve_left (not_not.mpr early)).resolve_left high) (by unfold grid; omega)
  exact HeightAdaptiveLinear.chart live root weak small order flat

theorem chart (live : ∃ i, q i ≠ 0) (root : Equilibrium p q c) (good : Good p q K c) :
    Chart p q (grid K) 0 c := by
  obtain ⟨k,le,weak,yes⟩ := third good
  exact HeightAdaptiveQuartic.narrow root.1 (by unfold grid; omega) (blend live root weak yes)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveSelect
