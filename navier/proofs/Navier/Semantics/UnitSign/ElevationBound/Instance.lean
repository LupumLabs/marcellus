import Navier.Semantics.UnitSign.LeafCount
import Navier.Semantics.UnitSign.Elevation
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! A counterexample to the elevation saving bound `|S| ⌈log₂ (R / d)⌉` and the cell bound
at relative depth `⌈log₂ (R / d)⌉`. The cubic is
`p = 7 + 750000 X - 3750000 X^2 + 7500000 X^3`, positive on `[0, 1]`, one upper root in the
disc on `[0, 1]`. At formal degree `6` the cell `[0, 1]` passes (coefficients
`7, 125007, 7, 7, 500007, 1875007, 4500007`), so `L_6 = 1`. At degree `3` the cells `[0, 1]` and
`[0, 1/2]` fail (coefficient 2 is `-749993`, resp. `-62493`) and `[0, 1/4]`, `[1/4, 1/2]`,
`[1/2, 1]` pass, so `L_3 = 3`. The saving `2` exceeds `1 · ⌈log₂ 2⌉ = 1`, and `[0, 1/2]`, at
relative depth `1` below the degree-`6` leaf `[0, 1]`, fails at degree `3`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure Greedy

set_option autoImplicit false

noncomputable section

namespace ElevationBound

/-- The audit's cubic. -/
def ratioPoly : ℝ[X] := C 7 + C 750000 * X - C 3750000 * X ^ 2 + C 7500000 * X ^ 3

theorem ratioPoly_coeff (n : ℕ) :
    ratioPoly.coeff n = if n = 0 then 7 else if n = 1 then 750000 else
      if n = 2 then -3750000 else if n = 3 then 7500000 else 0 := by
  simp only [ratioPoly, coeff_add, coeff_sub, coeff_C, coeff_C_mul, coeff_X_pow, coeff_X]
  rcases n with _ | _ | _ | _ | n <;> simp

theorem ratioPoly_natDegree : ratioPoly.natDegree = 3 := by
  unfold ratioPoly
  compute_degree!

theorem ratioPoly_eval (u : ℝ) :
    ratioPoly.eval u = 7 + 750000 * u - 3750000 * u ^ 2 + 7500000 * u ^ 3 := by
  simp [ratioPoly]

theorem ratioPoly_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < ratioPoly.eval u := by
  intro u hu
  rw [ratioPoly_eval]
  have h : 0 ≤ u * ((u - 1 / 4) ^ 2 + 3 / 80) := mul_nonneg hu.1 (by positivity)
  nlinarith

theorem restricted_three (low width : ℝ) (k : Fin 4) :
    restricted 3 ratioPoly low width k =
      ![7 + 750000 * low - 3750000 * low ^ 2 + 7500000 * low ^ 3,
        7 + 750000 * low - 3750000 * low ^ 2 + 7500000 * low ^ 3 +
          width * (750000 - 7500000 * low + 22500000 * low ^ 2) / 3,
        7 + 750000 * low - 3750000 * low ^ 2 + 7500000 * low ^ 3 +
          2 * width * (750000 - 7500000 * low + 22500000 * low ^ 2) / 3 +
          width ^ 2 * (-3750000 + 22500000 * low) / 3,
        7 + 750000 * (low + width) - 3750000 * (low + width) ^ 2 +
          7500000 * (low + width) ^ 3] k := by
  fin_cases k <;>
  · simp [restricted, controls, restrictAxis, powers, Fin.sum_univ_succ, ratioPoly_coeff,
      Nat.choose]
    ring

theorem bernstein_six (k : Fin 7) :
    bernstein 6 ratioPoly k = ![7, 125007, 7, 7, 500007, 1875007, 4500007] k := by
  fin_cases k <;>
  · norm_num [bernstein, controls, powers, Fin.sum_univ_succ, ratioPoly_coeff, Nat.choose]

theorem passes_six : Passes 6 ratioPoly 0 1 := by
  unfold Passes
  simp only [restricted_unit, bernstein_six]
  refine ⟨fun k => ?_, by norm_num, by norm_num [Fin.last]⟩
  fin_cases k <;> norm_num

theorem leaf_quarter_left : LeafPositive 3 ratioPoly ⟨2, 0⟩ := by
  unfold LeafPositive Passes
  simp only [restricted_three, Leaf.low, Leaf.width]
  refine ⟨fun k => ?_, by norm_num, by norm_num [Fin.last]⟩
  fin_cases k <;> norm_num

theorem leaf_quarter_right : LeafPositive 3 ratioPoly ⟨2, 1⟩ := by
  unfold LeafPositive Passes
  simp only [restricted_three, Leaf.low, Leaf.width]
  refine ⟨fun k => ?_, by norm_num, by norm_num [Fin.last]⟩
  fin_cases k <;> norm_num

theorem leaf_half_right : LeafPositive 3 ratioPoly ⟨1, 1⟩ := by
  unfold LeafPositive Passes
  simp only [restricted_three, Leaf.low, Leaf.width]
  refine ⟨fun k => ?_, by norm_num, by norm_num [Fin.last]⟩
  fin_cases k <;> norm_num

theorem root_fails_three : ¬ LeafPositive 3 ratioPoly root := by
  intro h
  have := h.1 2
  rw [restricted_three] at this
  simp [root, Leaf.low, Leaf.width] at this
  norm_num at this

theorem half_fails_three : ¬ LeafPositive 3 ratioPoly ⟨1, 0⟩ := by
  intro h
  have := h.1 2
  rw [restricted_three] at this
  simp [Leaf.low, Leaf.width] at this
  norm_num at this

/-- The three-leaf tiling `[0, 1/4], [1/4, 1/2], [1/2, 1]`. -/
def threeLeaves : List Leaf := [⟨2, 0⟩, ⟨2, 1⟩, ⟨1, 1⟩]

theorem threeLeaves_tiling : DyadicTiling threeLeaves := by
  simp only [DyadicTiling, threeLeaves, Contiguous, Leaf.high, Leaf.low, Leaf.width]
  norm_num

theorem rejected_three_card : (Rejected 3 ratioPoly).ncard = 2 := by
  have hdeg : ratioPoly.natDegree ≤ 3 := ratioPoly_natDegree.le
  have hacc : ∀ l ∈ threeLeaves, LeafPositive 3 ratioPoly l := by
    intro l hl
    simp only [threeLeaves, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact leaf_quarter_left
    · exact leaf_quarter_right
    · exact leaf_half_right
  obtain ⟨hfin, hle, -⟩ := accepting_length hdeg threeLeaves_tiling hacc
  have hsub : ({root, ⟨1, 0⟩} : Set Leaf) ⊆ Rejected 3 ratioPoly := by
    intro c hc
    rcases hc with rfl | rfl
    · exact ⟨by simp [root], root_fails_three⟩
    · exact ⟨by norm_num, half_fails_three⟩
  have hpair : ({root, ⟨1, 0⟩} : Set Leaf).ncard = 2 :=
    Set.ncard_pair (by simp [root])
  have := Set.ncard_le_ncard hsub hfin
  simp only [threeLeaves, List.length_cons, List.length_nil] at hle
  omega

theorem rejected_six_empty : Rejected 6 ratioPoly = ∅ := by
  have hdeg : ratioPoly.natDegree ≤ 6 := by rw [ratioPoly_natDegree]; norm_num
  have hroot : LeafPositive 6 ratioPoly root := by
    unfold LeafPositive
    simpa [root, Leaf.low, Leaf.width] using passes_six
  refine Set.eq_empty_of_forall_notMem fun c hc => hc.2 ?_
  have hb := below_root_iff.mpr hc.1
  exact leafPositive_sub hdeg hroot hb.within.1 hb.within.2

theorem roots_card : (Charge.roots ratioPoly).card = 1 := by
  have hle := charge_roots_card ratioPoly
  rw [ratioPoly_natDegree] at hle
  have hdeg : ratioPoly.natDegree ≤ 3 := ratioPoly_natDegree.le
  obtain ⟨z, hz, -⟩ := Charge.exists_blame ratioPoly_pos (LeafCount.hcircle hdeg ratioPoly_pos)
    (c := root) ⟨by simp [root], root_fails_three⟩
  have := Finset.card_pos.mpr ⟨z, hz⟩
  omega

theorem logb_ratio : ⌈Real.logb 2 ((6 : ℕ) / (3 : ℕ))⌉₊ = 1 := by
  norm_num [Real.logb_self_eq_one]

end ElevationBound

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.rejected_three_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.rejected_three_card

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.rejected_six_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.rejected_six_empty

/-- info: 'Navier.Semantics.UnitSign.ElevationBound.roots_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.ElevationBound.roots_card
