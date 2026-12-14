import Max.Geometry.DiamondStripModelControls

/-! # Controls for the diamond strip model at centers outside the interval

Each control is an exact statement about the model of `Max.DiamondStripModel` for one fixture, in
doubled coordinates.

`outside_bound_holds`: the fixture is the word with targets `mesh (499/1000)`, `mesh 0`,
`mesh (1/2)`, closing at `1/2`. The frame entry `crossFrame (499/1000) (1/2) 0 1` is strictly
negative, so the nonnegativity condition of the certificate fails for the pair
`(499/1000, 1/2)`, and for this fixture the bound of
`closed_read_le` still holds for every input fixed by `mesh (1/2)`. So the interval `[-1/4, 1/4]`
is a hypothesis of the certificate; it is not known to be needed for the bound.
-/

namespace Max.DiamondStripModelOutsideControls

open Set RemeshingProjectionCycle RemeshingProjectionGramOrder RemeshingProjectionDiamondOrder
  SimplexBernsteinDiamond DiamondStripModel DiamondStripModelControls
open Matrix hiding gram
open scoped InnerProductSpace

set_option autoImplicit false
set_option Elab.async false

section Outside

/-- The step matrix from the center `1/2` to the center `499/1000`. -/
private noncomputable def outsideFirst : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4500396310376124250000 / 4514234160930881247501, 5125876957000750000 / 4514234160930881247501;
    -2841875499500500000 / 1504744720310293749167, 4512997375873376500000 / 4514234160930881247501]

/-- The step matrix from the center `499/1000` to the center `0`. -/
private noncomputable def outsideSecond : Matrix (Fin 2) (Fin 2) ℝ :=
  !![125750499 / 500000000, 208082501 / 1000000000;
    -374248503 / 1000000000, 1626247503 / 2000000000]

/-- The step matrix from the center `0` to the center `1/2`. -/
private noncomputable def outsideThird : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1096 / 1731, 28 / 577; 48 / 577, 408 / 577]

/-- The product `outsideThird * outsideSecond * outsideFirst` (`outside_return`). -/
private noncomputable def outsideReturn : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4377273886728323574389 / 31194168992300820117462,
      32065326160644557364943 / 187165013953804920704772;
    -1268992682893571583165 / 5199028165383470019577,
      6153940021397134201715 / 10398056330766940039154]

private theorem outside_return : outsideThird * outsideSecond * outsideFirst = outsideReturn := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [outsideFirst, outsideSecond, outsideThird, outsideReturn, Matrix.mul_apply,
      Fin.sum_univ_two]

private theorem half_mem : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem near_mem : (499 / 1000 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem zero_center : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private theorem gram_half :
    gram (1 / 2) (1 / 2) = !![111 / 512, -151 / 1024; -151 / 1024, 247 / 2048] := by
  gram_value

private theorem gram_near : gram (499 / 1000) (499 / 1000) =
    !![1735560564996252999 / 8000000000000000000, -2360892899662252999 / 16000000000000000000;
      -2360892899662252999 / 16000000000000000000, 3862224012550252999 / 32000000000000000000] := by
  gram_value

private theorem gram_near_half : gram (499 / 1000) (1 / 2) =
    !![13859758497 / 64000000000, -2262052459 / 15360000000;
      -56575271491 / 384000000000, 3701572139 / 30720000000] := by
  gram_value

private theorem gram_zero_near : gram 0 (499 / 1000) =
    !![501 / 4000, -167 / 2000; -375583167 / 4000000000, 1878082501 / 24000000000] := by
  gram_value

private theorem gram_zero_half : gram 0 (1 / 2) = !![1 / 8, -1 / 12; -3 / 32, 5 / 64] := by
  gram_value

private theorem outside_first : gram (499 / 1000) (499 / 1000) * outsideFirst =
    (crossGram (1 / 2) (499 / 1000))ᵀ := by
  rw [crossGram_of_lt (show (499 / 1000 : ℝ) < 1 / 2 by norm_num), transpose_transpose,
    gram_near, gram_near_half]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [outsideFirst, Matrix.mul_apply, Fin.sum_univ_two]

private theorem outside_second : gram 0 0 * outsideSecond = (crossGram (499 / 1000) 0)ᵀ := by
  rw [crossGram_of_lt (show (0 : ℝ) < 499 / 1000 by norm_num), transpose_transpose, gram_zero,
    gram_zero_near]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [outsideSecond, Matrix.mul_apply, Fin.sum_univ_two]

private theorem outside_third : gram (1 / 2) (1 / 2) * outsideThird = (crossGram 0 (1 / 2))ᵀ := by
  rw [crossGram_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num), gram_half, gram_zero_half]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [outsideThird, Matrix.mul_apply, Fin.sum_univ_two]

/-- The fixture is the word `[mesh (499/1000), mesh 0, mesh (1/2)]`, closing at `1/2`; the centers
`499/1000` and `1/2` lie outside `[-1/4, 1/4]`. The frame entry `crossFrame (499/1000) (1/2) 0 1`
is strictly negative, so the nonnegativity condition of the certificate fails for the pair
`(499/1000, 1/2)`, and for this fixture every input `x` with `mesh (1/2) x = x` satisfies the
bound of `closed_read_le`. -/
theorem outside_bound_holds :
    let w := [mesh (499 / 1000), mesh 0, mesh (1 / 2)]
    crossFrame (499 / 1000) (1 / 2) 0 1 < 0 ∧
      ∀ x : Model, mesh (1 / 2) x = x →
        |⟪read, wordMap w x - x⟫_ℝ| ≤
          ‖(Submodule.span ℝ (Set.range (jumpField (1 / 2)))).starProjection read‖ *
            Real.sqrt (2 * loss w x) := by
  intro w
  refine ⟨crossFrame_01_neg, fun x hx => ?_⟩
  have commute : ∀ p ∈ w, ∀ y, uncommon (p y) = p (uncommon y) := by
    intro p hp y
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact uncommon_mesh _ y
  refine RemeshingProjectionOrder.read_le_of_commuting uncommon w read x _ (norm_nonneg _) commute
    (Submodule.starProjection_eq_self_iff.mpr read_mem_orthogonal) ?_
  have inside := mem_span_of_fixed half_mem (by rw [← uncommon_mesh, hx])
    (uncommon.idempotent x)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp inside
  rw [← hc]
  set k := outsideReturn *ᵥ c with hk
  have word : wordMap w (∑ j, c j • jumpField (1 / 2) j) = ∑ j, k j • jumpField (1 / 2) j := by
    simp only [w, wordMap_cons, wordMap_nil]
    rw [mesh_sum half_mem near_mem _ outside_first, mesh_sum near_mem zero_center _ outside_second,
      mesh_sum zero_center half_mem _ outside_third, mulVec_mulVec, mulVec_mulVec, outside_return]
  have value : ⟪read, wordMap w (∑ j, c j • jumpField (1 / 2) j) -
      ∑ j, c j • jumpField (1 / 2) j⟫_ℝ = load (1 / 2) ⬝ᵥ k - load (1 / 2) ⬝ᵥ c := by
    rw [inner_sub_right, word, inner_read_sum half_mem, inner_read_sum half_mem]
  have twice : 2 * loss w (∑ j, c j • jumpField (1 / 2) j) =
      c ⬝ᵥ (gram (1 / 2) (1 / 2) *ᵥ c) - k ⬝ᵥ (gram (1 / 2) (1 / 2) *ᵥ k) := by
    rw [word_loss, word, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sum_jumpField half_mem, inner_sum_jumpField half_mem]
  have constant :
      ‖(Submodule.span ℝ (Set.range (jumpField (1 / 2)))).starProjection read‖ ^ 2 =
        175 / 2308 := by
    rw [activeNorm_sq half_mem, activeNormSq]
    norm_num
  have key : 175 / 2308 * (c ⬝ᵥ (gram (1 / 2) (1 / 2) *ᵥ c) - k ⬝ᵥ (gram (1 / 2) (1 / 2) *ᵥ k)) -
      (load (1 / 2) ⬝ᵥ k - load (1 / 2) ⬝ᵥ c) ^ 2 =
      3811646045799738963518308163279208248192816833 /
          498215003709553645171044520458075059956388579328 *
        (c 0 + -14188747975896043313048182509171430538308612567 /
          22869876274798433781109848979675249489156900998 * c 1) ^ 2 +
      1030255589733788281855890267619023694820946152575 /
          844538791075756562668824503121447613135586040054144 * c 1 ^ 2 := by
    rw [hk, gram_half, load_eq]
    simp [mulVec, dotProduct, Fin.sum_univ_two, outsideReturn]
    ring
  have hK : (0 : ℝ) ≤ 175 / 2308 := by norm_num
  have hL : 0 ≤ 2 * loss w (∑ j, c j • jumpField (1 / 2) j) := by
    linarith [loss_nonnegative w (∑ j, c j • jumpField (1 / 2) j)]
  rw [norm_eq_sqrt, constant, value, bound_iff_sq hK hL, twice]
  nlinarith [key, sq_nonneg (c 0 + -14188747975896043313048182509171430538308612567 /
    22869876274798433781109848979675249489156900998 * c 1), sq_nonneg (c 1)]

end Outside

end Max.DiamondStripModelOutsideControls

/-- info: 'Max.DiamondStripModelOutsideControls.outside_bound_holds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModelOutsideControls.outside_bound_holds
