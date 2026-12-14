import Max.Geometry.DiamondStripModel

/-! # Controls for the diamond strip model

Each control is an exact statement about the model of `Max.DiamondStripModel` for one fixture, in
doubled coordinates. `Max.DiamondStripModelOutsideControls` and
`Max.DiamondStripModelSpecificControls` hold the controls at centers outside `[-1/4, 1/4]`, and
`Max.DiamondStripModelFirmControls` the failure of firm nonexpansiveness inside it. The tactic
`gram_value` proves `gram s t = M` for rational `s`, `t` and a literal matrix `M`.

`base_needed`: the fixture is the word with targets `mesh (-1/4)`, `mesh (1/4)`, `mesh (-1/4)`,
`mesh (1/4)`, closing at `1/4`, with every center in `[-1/4, 1/4]`, and the input `read`, which
`mesh (1/4)` does not fix. For this fixture the bound of `closed_read_le` fails, so its hypothesis
`mesh a x = x` cannot be dropped.

`into_fails_enlarged`: with `mesh` replaced by the projectors onto `meshSpace t` plus the span of
`read`, the image of `jumpField 0 0` under the projector at `1/8` is not in the span of
`jumpField (1/8)`, so `Into` fails for this fixture on `{0, 1/8}`.

`lower_entries_matter`: for the fixture `(s, t) = (1/8, 0)`,
`⟪jumpField (1/8) i, jumpField 0 j⟫_ℝ - gram (1/8) 0 i j` is the entry `(i, j)` of
`!![-1/16, 43/1024; 1/24, -193/6144]`, while `⟪jumpField (1/8) i, jumpField 0 j⟫_ℝ` is
`crossGram (1/8) 0 i j`. The formula of `gram` is the cross Gram only for `s ≤ t`.

## Open statement

Constant one for every closed word with centers in `(-1, 1)`, for `read`, is open; Lean does not
prove it:
`∀ (w : List (Projection Model)) (τ : ℕ → ℝ) (a : ℝ) (x : Model), Visits (Ioo (-1) 1) mesh τ w →
τ w.length = a → mesh a x = x → |⟪read, wordMap w x - x⟫_ℝ| ≤
‖(Submodule.span ℝ (Set.range (jumpField a))).starProjection read‖ * Real.sqrt (2 * loss w x)`.
Firm nonexpansiveness of every return inside the interval is false:
`Max.DiamondStripModelFirmControls.firm_fails_inside` gives a word with centers in `[-1/4, 1/4]`
and an input fixed by the closing projector with `⟪wordMap w x, x⟫_ℝ < 0`.
-/

namespace Max.DiamondStripModelControls

open Set RemeshingProjectionCycle RemeshingProjectionGramOrder RemeshingProjectionDiamondOrder
  SimplexBernsteinDiamond DiamondStripModel
open Matrix hiding gram
open scoped InnerProductSpace

set_option autoImplicit false
set_option Elab.async false

section Common

/-- `∑ j, u j • jumpField t j - ∑ j, v j • jumpField t j = ∑ j, (u - v) j • jumpField t j`, for
every real `t` and all `u`, `v`. -/
theorem sum_sub_fields (t : ℝ) (u v : Fin 2 → ℝ) :
    ∑ j, u j • jumpField t j - ∑ j, v j • jumpField t j = ∑ j, (u - v) j • jumpField t j := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.sub_apply, sub_smul]

/-- For `0 ≤ K` and `0 ≤ L`, `|r| ≤ √K * √L` if and only if `r ^ 2 ≤ K * L`. -/
theorem bound_iff_sq {r K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) :
    |r| ≤ Real.sqrt K * Real.sqrt L ↔ r ^ 2 ≤ K * L := by
  rw [← Real.sqrt_mul hK, Real.le_sqrt (abs_nonneg r) (mul_nonneg hK hL), sq_abs]

/-- `‖y‖ = √(‖y‖ ^ 2)` for every `y : Model`. -/
theorem norm_eq_sqrt (y : Model) : ‖y‖ = Real.sqrt (‖y‖ ^ 2) :=
  (Real.sqrt_sq (norm_nonneg y)).symm

end Common

/-- Proves `gram s t = M` for rational `s`, `t` and a literal matrix `M`, through `gram_eq` and
`jump_entry`. -/
macro "gram_value" : tactic =>
  `(tactic| (ext i j; rw [gram_eq, jump_entry]; fin_cases i <;> fin_cases j <;>
    norm_num [jumpColumn, jump, moment, momentInverse, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]))

section Base

/-- The step matrix `(gram t t)⁻¹ (crossGram s t)ᵀ` between the centers `1/4` and `-1/4`, in
either direction. -/
noncomputable def quarterStep : Matrix (Fin 2) (Fin 2) ℝ :=
  !![78513 / 168005, 21838 / 168005; -26388 / 168005, 132951 / 168005]

/-- The coefficients of `mesh (-1/4) read` in `jumpField (-1/4)`. -/
private noncomputable def quarterStart : Fin 2 → ℝ := ![10960 / 33601, -15968 / 33601]

private theorem gram_quarter : gram (1 / 4) (1 / 4) =
    !![7935 / 32768, -10655 / 65536;
      -10655 / 65536, 17695 / 131072] := by
  gram_value

private theorem gram_neg_quarter : gram (-1 / 4) (-1 / 4) =
    !![7935 / 32768, -10655 / 65536;
      -10655 / 65536, 17695 / 131072] := by
  gram_value

private theorem gram_quarter_cross : gram (-1 / 4) (1 / 4) =
    !![4545 / 32768, -6369 / 65536;
      -6369 / 65536, 11233 / 131072] := by
  gram_value

/-- `gram (1/4) (1/4) * quarterStep = (crossGram (-1/4) (1/4))ᵀ`. -/
theorem quarter_step_up : gram (1 / 4) (1 / 4) * quarterStep =
    (crossGram (-1 / 4) (1 / 4))ᵀ := by
  rw [crossGram_of_le (show (-1 / 4 : ℝ) ≤ 1 / 4 by norm_num), gram_quarter, gram_quarter_cross]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarterStep, Matrix.mul_apply, Fin.sum_univ_two]

/-- `gram (-1/4) (-1/4) * quarterStep = (crossGram (1/4) (-1/4))ᵀ`. -/
theorem quarter_step_down : gram (-1 / 4) (-1 / 4) * quarterStep =
    (crossGram (1 / 4) (-1 / 4))ᵀ := by
  rw [crossGram_of_lt (show (-1 / 4 : ℝ) < 1 / 4 by norm_num), transpose_transpose,
    gram_neg_quarter, gram_quarter_cross]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarterStep, Matrix.mul_apply, Fin.sum_univ_two]

/-- `1/4` at even `n` and `-1/4` at odd `n`, for every natural `n`. -/
noncomputable def quarterLoop (n : ℕ) : ℝ := if n % 2 = 0 then 1 / 4 else -1 / 4

private theorem quarter_mem : (1 / 4 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem neg_quarter_mem : (-1 / 4 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- The fixture is the word `[mesh (-1/4), mesh (1/4), mesh (-1/4), mesh (1/4)]` with the centers
`quarterLoop`, all in `[-1/4, 1/4]` and closing at `1/4`, and the input `read`. For this fixture
`mesh (1/4) read ≠ read`, and the absolute signed read of `read` exceeds the norm of the
orthogonal projection of `read` onto the span of `jumpField (1/4)` times the root of twice the
loss: the bound of `closed_read_le` fails without its hypothesis `mesh a x = x`. -/
theorem base_needed :
    let w := [mesh (-1 / 4), mesh (1 / 4), mesh (-1 / 4), mesh (1 / 4)]
    Visits centers mesh quarterLoop w ∧ quarterLoop w.length = 1 / 4 ∧
      mesh (1 / 4) read ≠ read ∧
      ¬ |⟪read, wordMap w read - read⟫_ℝ| ≤
        ‖(Submodule.span ℝ (Set.range (jumpField (1 / 4)))).starProjection read‖ *
          Real.sqrt (2 * loss w read) := by
  intro w
  have start : mesh (-1 / 4) read = ∑ j, quarterStart j • jumpField (-1 / 4) j := by
    refine mesh_read neg_quarter_mem _ ?_
    rw [gram_neg_quarter, load_eq]
    funext i
    fin_cases i <;> norm_num [quarterStart, mulVec, dotProduct, Fin.sum_univ_two]
  have word : wordMap w read = ∑ j, (quarterStep *ᵥ (quarterStep *ᵥ (quarterStep *ᵥ
      quarterStart))) j • jumpField (1 / 4) j := by
    simp only [w, wordMap_cons, wordMap_nil]
    rw [start, mesh_sum neg_quarter_mem quarter_mem _ quarter_step_up,
      mesh_sum quarter_mem neg_quarter_mem _ quarter_step_down,
      mesh_sum neg_quarter_mem quarter_mem _ quarter_step_up]
  have s1 : quarterStep *ᵥ quarterStart = ![511793296 / 5645136005, -2412174048 / 5645136005] := by
    funext i
    fin_cases i <;> norm_num [quarterStep, quarterStart, mulVec, dotProduct, Fin.sum_univ_two]
  have s2 : quarterStep *ᵥ ![511793296 / 5645136005, -2412174048 / 5645136005] =
      ![-12494629811376 / 948411074520025, -334206153350496 / 948411074520025] := by
    funext i
    fin_cases i <;> norm_num [quarterStep, mulVec, dotProduct, Fin.sum_univ_two]
  have s3 : quarterStep *ᵥ
      ![-12494629811376 / 948411074520025, -334206153350496 / 948411074520025] =
      ![-8279384847248695536 / 159337802574736800125,
        -44103334002639203808 / 159337802574736800125] := by
    funext i
    fin_cases i <;> norm_num [quarterStep, mulVec, dotProduct, Fin.sum_univ_two]
  rw [s1, s2, s3] at word
  have value : ⟪read, wordMap w read - read⟫_ℝ =
      -10887165531874140961 / 76482145235873664060 := by
    rw [inner_sub_right, word, inner_read_sum quarter_mem, real_inner_self_eq_norm_sq,
      read_norm_sq, load_eq]
    norm_num [dotProduct, Fin.sum_univ_two]
  have twice : 2 * loss w read =
      290774442483262229340868002302770393 / 1813412838618788815893625064820037500 := by
    rw [word_loss, word, read_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sum_jumpField quarter_mem, gram_quarter]
    norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  have constant :
      ‖(Submodule.span ℝ (Set.range (jumpField (1 / 4)))).starProjection read‖ ^ 2 =
        14335 / 134404 := by
    rw [activeNorm_sq quarter_mem, activeNormSq]
    norm_num
  refine ⟨fun n hn => ?_, by norm_num [w, quarterLoop], fun fixed => ?_, ?_⟩
  · simp only [w, List.length_cons, List.length_nil] at hn
    interval_cases n <;> norm_num [w, quarterLoop, centers]
  · have h := congrArg (fun y => ‖y‖ ^ 2) fixed
    rw [mesh_eq_of_mem_orthogonal quarter_mem read_mem_orthogonal, constant, read_norm_sq] at h
    norm_num at h
  · have hK : (0 : ℝ) ≤ 14335 / 134404 := by norm_num
    have hL : (0 : ℝ) ≤
        290774442483262229340868002302770393 / 1813412838618788815893625064820037500 := by
      norm_num
    rw [norm_eq_sqrt, constant, value, twice, bound_iff_sq hK hL]
    norm_num

end Base

section Enlarged

/-- `meshSpace t` plus the span of `read`, for every real `t`. -/
noncomputable def enlargedSpace (t : ℝ) : Submodule ℝ Model :=
  meshSpace t ⊔ Submodule.span ℝ {read}

/-- `enlargedSpace t` has an orthogonal projection, for every real `t`. -/
instance enlargedSpace_hasOrthogonalProjection (t : ℝ) :
    (enlargedSpace t).HasOrthogonalProjection := by
  unfold enlargedSpace
  infer_instance

/-- The orthogonal projection onto `enlargedSpace t`, for every real `t`. -/
noncomputable def enlarged (t : ℝ) : Projection Model := Projection.ofSubmodule (enlargedSpace t)

private theorem eighth_mem : (1 / 8 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem zero_center : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem gram_eighth : gram (1 / 8) (1 / 8) =
    !![520191 / 2097152, -694911 / 4194304; -694911 / 4194304, 1157247 / 8388608] := by
  gram_value

private theorem gram_zero_eighth :
    gram 0 (1 / 8) = !![7 / 32, -7 / 48; -301 / 2048, 1519 / 12288] := by
  gram_value

private theorem gram_eighth_zero :
    gram (1 / 8) 0 = !![9 / 32, -387 / 2048; -3 / 16, 635 / 4096] := by
  gram_value

/-- The coefficients of the projection of `read` onto the span of `jumpField (1/8)`. -/
private noncomputable def eighthStart : Fin 2 → ℝ := ![700224 / 2109697, -1040768 / 2109697]

/-- For the fixture `(s, t) = (0, 1/8)`, the image of `jumpField 0 0` under `enlarged (1/8)` is not
in the span of `jumpField (1/8)`; so `Into` fails on `{0, 1/8}` for `enlarged` and
`jumpField`. -/
theorem into_fails_enlarged :
    enlarged (1 / 8) (jumpField 0 0) ∉ Submodule.span ℝ (Set.range (jumpField (1 / 8))) ∧
      ¬ Into ({0, 1 / 8} : Set ℝ) enlarged jumpField := by
  set B := Submodule.span ℝ (Set.range (jumpField (1 / 8)))
  have proj : B.starProjection read = ∑ j, eighthStart j • jumpField (1 / 8) j := by
    rw [starProjection_eq realizes eighth_mem (fun _ => eighthStart) 1 read (fun j => ?_),
      one_smul]
    rw [read_jumpField eighth_mem, one_mul, gram_eighth, load_eq]
    fin_cases j <;> norm_num [eighthStart, mulVec, dotProduct, Fin.sum_univ_two]
  set u := read - B.starProjection read with hu
  have uMem : u ∈ enlargedSpace (1 / 8) := by
    refine (enlargedSpace (1 / 8)).sub_mem
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self read)) ?_
    exact Submodule.mem_sup_left
      (Submodule.mem_sup_right (Submodule.starProjection_apply_mem B read))
  have value : ⟪u, jumpField 0 0⟫_ℝ = 93327 / 4219394 := by
    rw [hu, inner_sub_left, read_jumpField zero_center, proj, sum_inner]
    simp only [real_inner_smul_left, inner_jumpField eighth_mem zero_center]
    rw [crossGram_of_lt (show (0 : ℝ) < 1 / 8 by norm_num), load_eq]
    simp only [transpose_apply, Fin.sum_univ_two]
    rw [gram_zero_eighth]
    norm_num [eighthStart]
  have notIn : enlarged (1 / 8) (jumpField 0 0) ∉ B := by
    intro mem
    have orth : ⟪u, enlarged (1 / 8) (jumpField 0 0)⟫_ℝ = 0 :=
      B.starProjection_inner_eq_zero read _ mem
    rw [← (enlarged (1 / 8)).symmetric, show enlarged (1 / 8) u = u from
      Submodule.starProjection_eq_self_iff.mpr uMem, value] at orth
    norm_num at orth
  exact ⟨notIn, fun into => notIn (into 0 (by simp) (1 / 8) (by simp) 0)⟩

end Enlarged

section Lower

/-- For the fixture `(s, t) = (1/8, 0)`, with `s > t`: `⟪jumpField (1/8) i, jumpField 0 j⟫_ℝ` is
`crossGram (1/8) 0 i j`, and it differs from `gram (1/8) 0 i j` by the entry `(i, j)` of
`!![-1/16, 43/1024; 1/24, -193/6144]`, for all `i` and `j`. -/
theorem lower_entries_matter (i j : Fin 2) :
    ⟪jumpField (1 / 8) i, jumpField 0 j⟫_ℝ = crossGram (1 / 8) 0 i j ∧
      ⟪jumpField (1 / 8) i, jumpField 0 j⟫_ℝ - gram (1 / 8) 0 i j =
        (!![-1 / 16, 43 / 1024; 1 / 24, -193 / 6144] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  refine ⟨inner_jumpField eighth_mem zero_center i j, ?_⟩
  rw [inner_jumpField eighth_mem zero_center, crossGram_of_lt (show (0 : ℝ) < 1 / 8 by norm_num),
    transpose_apply, gram_zero_eighth, gram_eighth_zero]
  fin_cases i <;> fin_cases j <;> norm_num

end Lower

end Max.DiamondStripModelControls

/-- info: 'Max.DiamondStripModelControls.base_needed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelControls.base_needed

/-- info: 'Max.DiamondStripModelControls.into_fails_enlarged' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelControls.into_fails_enlarged

/-- info: 'Max.DiamondStripModelControls.lower_entries_matter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelControls.lower_entries_matter
