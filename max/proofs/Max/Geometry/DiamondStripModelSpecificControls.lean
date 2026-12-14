import Max.Geometry.DiamondStripModelControls

/-! # Read specificity of constant one in the diamond strip model

The control is an exact statement about the model of `Max.DiamondStripModel` for one fixture, in
doubled coordinates, at centers outside `[-1/4, 1/4]`.

`read_specific`: the fixture is the word with targets `mesh (7/8)`, `mesh (-7/8)`, `mesh (-3/8)`,
`mesh (-7/8)`, closing at `-7/8`, and the input
`x = jumpField (-7/8) 0 + (10/9) jumpField (-7/8) 1`, which `mesh (-7/8)` fixes. For this fixture
the return is not firmly nonexpansive at `x`, and the bound of `closed_read_le` with the read
`p = wordMap w x - x` in place of `read` fails. So constant one fails for some read at centers
outside `[-1/4, 1/4]`.
-/

namespace Max.DiamondStripModelSpecificControls

open Set RemeshingProjectionCycle RemeshingProjectionGramOrder RemeshingProjectionDiamondOrder
  SimplexBernsteinDiamond DiamondStripModel DiamondStripModelControls
open Matrix hiding gram
open scoped InnerProductSpace

set_option autoImplicit false
set_option Elab.async false

section Specific

/-- The step matrix between the centers `-7/8` and `7/8`, in either direction. -/
private noncomputable def specificStep : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2577301 / 51473535, 9254 / 176885; -2868068 / 17157845, 82949 / 530655]

/-- The step matrix from the center `-7/8` to the center `-3/8`. -/
private noncomputable def specificThird : Matrix (Fin 2) (Fin 2) ℝ :=
  !![38509 / 11146045, 5070772 / 33438135; -3410664 / 11146045, 4719193 / 11146045]

/-- The step matrix from the center `-3/8` to the center `-7/8`. -/
private noncomputable def specificFourth : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2066207 / 3027855, 331804 / 51473535; 276936 / 1009285, 10555721 / 17157845]

/-- The coefficients `(1, 10/9)` of the input in `jumpField (-7/8)`. -/
private noncomputable def specificInput : Fin 2 → ℝ := ![1, 10 / 9]

private theorem far_mem : (7 / 8 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem neg_far_mem : (-7 / 8 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem mid_mem : (-3 / 8 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem gram_far : gram (7 / 8) (7 / 8) =
    !![205935 / 2097152, -278255 / 4194304;
      -278255 / 4194304, 429295 / 8388608] := by
  gram_value

private theorem gram_neg_far : gram (-7 / 8) (-7 / 8) =
    !![205935 / 2097152, -278255 / 4194304;
      -278255 / 4194304, 429295 / 8388608] := by
  gram_value

private theorem gram_mid : gram (-3 / 8) (-3 / 8) =
    !![486695 / 2097152, -1974005 / 12582912; -1974005 / 12582912, 9779935 / 75497472] := by
  gram_value

private theorem gram_far_cross : gram (-7 / 8) (7 / 8) =
    !![12945 / 2097152, -65843 / 12582912; -65843 / 12582912, 113971 / 25165824] := by
  gram_value

private theorem gram_far_mid : gram (-7 / 8) (-3 / 8) =
    !![102355 / 2097152, -168531 / 4194304; -392953 / 12582912, 781561 / 25165824] := by
  gram_value

private theorem specific_first : gram (7 / 8) (7 / 8) * specificStep =
    (crossGram (-7 / 8) (7 / 8))ᵀ := by
  rw [crossGram_of_le (show (-7 / 8 : ℝ) ≤ 7 / 8 by norm_num), gram_far, gram_far_cross]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [specificStep, Matrix.mul_apply, Fin.sum_univ_two]

private theorem specific_second : gram (-7 / 8) (-7 / 8) * specificStep =
    (crossGram (7 / 8) (-7 / 8))ᵀ := by
  rw [crossGram_of_lt (show (-7 / 8 : ℝ) < 7 / 8 by norm_num), transpose_transpose, gram_neg_far,
    gram_far_cross]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [specificStep, Matrix.mul_apply, Fin.sum_univ_two]

private theorem specific_third : gram (-3 / 8) (-3 / 8) * specificThird =
    (crossGram (-7 / 8) (-3 / 8))ᵀ := by
  rw [crossGram_of_le (show (-7 / 8 : ℝ) ≤ -3 / 8 by norm_num), gram_mid, gram_far_mid]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [specificThird, Matrix.mul_apply, Fin.sum_univ_two]

private theorem specific_fourth : gram (-7 / 8) (-7 / 8) * specificFourth =
    (crossGram (-3 / 8) (-7 / 8))ᵀ := by
  rw [crossGram_of_lt (show (-7 / 8 : ℝ) < -3 / 8 by norm_num), transpose_transpose, gram_neg_far,
    gram_far_mid]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [specificFourth, Matrix.mul_apply, Fin.sum_univ_two]

/-- `7/8` at `1`, `-3/8` at `3`, and `-7/8` at every other natural number. -/
noncomputable def specificLoop (n : ℕ) : ℝ :=
  if n = 1 then 7 / 8 else if n = 3 then -3 / 8 else -7 / 8

/-- The fixture is the word `[mesh (7/8), mesh (-7/8), mesh (-3/8), mesh (-7/8)]` with the centers
`specificLoop`, all in `[-1, 1]` and closing at `-7/8`, and the input
`x = jumpField (-7/8) 0 + (10/9) • jumpField (-7/8) 1`, which `mesh (-7/8)` fixes. For this
fixture `⟪wordMap w x, x⟫_ℝ < ‖wordMap w x‖ ^ 2`, so the return is not firmly nonexpansive at `x`,
and the bound of `closed_read_le` with the read `p = wordMap w x - x` in place of `read` fails. -/
theorem read_specific :
    let w := [mesh (7 / 8), mesh (-7 / 8), mesh (-3 / 8), mesh (-7 / 8)]
    let x := jumpField (-7 / 8) 0 + (10 / 9 : ℝ) • jumpField (-7 / 8) 1
    Visits (Icc (-1) 1) mesh specificLoop w ∧ specificLoop w.length = -7 / 8 ∧
      mesh (-7 / 8) x = x ∧ ⟪wordMap w x, x⟫_ℝ < ‖wordMap w x‖ ^ 2 ∧
      ¬ |⟪wordMap w x - x, wordMap w x - x⟫_ℝ| ≤
        ‖(Submodule.span ℝ (Set.range (jumpField (-7 / 8)))).starProjection (wordMap w x - x)‖ *
          Real.sqrt (2 * loss w x) := by
  intro w x
  set k := specificFourth *ᵥ (specificThird *ᵥ (specificStep *ᵥ (specificStep *ᵥ specificInput)))
    with hk
  have s1 : specificStep *ᵥ specificInput = ![1244477 / 154420605, 3022694 / 463261815] := by
    funext i
    fin_cases i <;> norm_num [specificStep, specificInput, mulVec, dotProduct, Fin.sum_univ_two]
  have s2 : specificStep *ᵥ ![1244477 / 154420605, 3022694 / 463261815] =
      ![-98821363961 / 1589714883237735, -7802445817142 / 23845723248566025] := by
    funext i
    fin_cases i <;> norm_num [specificStep, mulVec, dotProduct, Fin.sum_univ_two]
  have s3 : specificThird *ᵥ
      ![-98821363961 / 1589714883237735, -7802445817142 / 23845723248566025] =
      ![-409646101204078457 / 8220170238744219591375,
        -31765550655745604846 / 265785504386063100121125] := by
    funext i
    fin_cases i <;> norm_num [specificThird, mulVec, dotProduct, Fin.sum_univ_two]
  have s4 : specificFourth *ᵥ ![-409646101204078457 / 8220170238744219591375,
        -31765550655745604846 / 265785504386063100121125] =
      ![-1427355905687955773738852303 / 41042758387526017488879695780625,
        -132555212952734090067454994 / 1520102162500963610699247991875] := by
    funext i
    fin_cases i <;> norm_num [specificFourth, mulVec, dotProduct, Fin.sum_univ_two]
  have kval : k = ![-1427355905687955773738852303 / 41042758387526017488879695780625,
      -132555212952734090067454994 / 1520102162500963610699247991875] := by
    rw [hk, s1, s2, s3, s4]
  have input : x = ∑ j, specificInput j • jumpField (-7 / 8) j := by
    simp [x, specificInput, Fin.sum_univ_two]
  have word : wordMap w x = ∑ j, k j • jumpField (-7 / 8) j := by
    simp only [w, wordMap_cons, wordMap_nil]
    rw [input, mesh_sum neg_far_mem far_mem _ specific_first,
      mesh_sum far_mem neg_far_mem _ specific_second, mesh_sum neg_far_mem mid_mem _ specific_third,
      mesh_sum mid_mem neg_far_mem _ specific_fourth]
  have diff : wordMap w x - x = ∑ j, (k - specificInput) j • jumpField (-7 / 8) j := by
    rw [word, input, sum_sub_fields]
  have fixedx : mesh (-7 / 8) x = x := by
    rw [input]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_sup_right
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
  have inSpan : wordMap w x - x ∈ Submodule.span ℝ (Set.range (jumpField (-7 / 8))) := by
    rw [diff]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have pp : ⟪wordMap w x - x, wordMap w x - x⟫_ℝ =
      (k - specificInput) ⬝ᵥ (gram (-7 / 8) (-7 / 8) *ᵥ (k - specificInput)) := by
    rw [diff, inner_sum_jumpField neg_far_mem]
  have twice : 2 * loss w x = specificInput ⬝ᵥ (gram (-7 / 8) (-7 / 8) *ᵥ specificInput) -
      k ⬝ᵥ (gram (-7 / 8) (-7 / 8) *ᵥ k) := by
    rw [word_loss, word, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sum_jumpField neg_far_mem, input, inner_sum_jumpField neg_far_mem]
  have cross : ⟪wordMap w x, x⟫_ℝ = k ⬝ᵥ (gram (-7 / 8) (-7 / 8) *ᵥ specificInput) := by
    rw [word, input, inner_sum_jumpField neg_far_mem]
  have normW : ‖wordMap w x‖ ^ 2 = k ⬝ᵥ (gram (-7 / 8) (-7 / 8) *ᵥ k) := by
    rw [← real_inner_self_eq_norm_sq, word, inner_sum_jumpField neg_far_mem]
  have hp : 0 ≤ (k - specificInput) ⬝ᵥ (gram (-7 / 8) (-7 / 8) *ᵥ (k - specificInput)) := by
    rw [← pp]
    exact real_inner_self_nonneg
  have hL : 0 ≤ 2 * loss w x := by linarith [loss_nonnegative w x]
  refine ⟨fun n hn => ?_, by norm_num [w, specificLoop], fixedx, ?_, ?_⟩
  · simp only [w, List.length_cons, List.length_nil] at hn
    interval_cases n <;> norm_num [w, specificLoop]
  · rw [cross, normW, kval, gram_neg_far]
    norm_num [specificInput, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Submodule.starProjection_eq_self_iff.mpr inSpan, norm_eq_sqrt,
      ← real_inner_self_eq_norm_sq, pp, bound_iff_sq hp hL, twice, kval, gram_neg_far]
    norm_num [specificInput, mulVec, dotProduct, Fin.sum_univ_two]

end Specific

end Max.DiamondStripModelSpecificControls

/-- info: 'Max.DiamondStripModelSpecificControls.read_specific' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelSpecificControls.read_specific
