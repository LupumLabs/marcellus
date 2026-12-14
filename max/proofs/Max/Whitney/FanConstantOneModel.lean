import Mathlib.Analysis.InnerProductSpace.PiL2
import Max.Whitney.FanConstantOne

/-! # Fields that realize the square fan tables

For a rational matrix `L : Matrix (Fin 20) (Fin r) ℚ` and pivots `d : Fin r → ℚ`, the model space
is `Space r = EuclideanSpace ℝ (Option (Fin r))`. `field L d a` has coordinate `0` at `none` and
`L a m * √(d m)` at `some m`, and `axis r` is the unit vector of the coordinate `none`. For
`0 ≤ d`, `inner_field` gives `⟪field L d a, field L d a'⟫_ℝ = (L * diagonal d * Lᵀ) a a'`, and every
field is orthogonal to `axis r`.

For the middle tables, `middleFields i k = field middleFactor middlePivots (5 i + k)`, the common
space `middleCommon` is the span of `axis 14`, and the read is
`middleRead = ∑ k, middleProjection k • middleFields 0 k + axis 14`, which has a nonzero component
in `middleCommon`. The kernel checks `middleFactor * diagonal middlePivots * middleFactorᵀ =
middleGram` and `0 < middlePivots m`, so `middle_realized` gives `Tables middleGram middleLoad
middleFields middleRead`, and every field is orthogonal to `middleCommon`. The corner tables have
the same construction with `cornerFactor`, `cornerPivots`, `axis 16` and the read
`∑ k, cornerOrbit 0 k • cornerFields 0 k + axis 16`.

`model_constant_one_fails` and `model_constant_one_fails_corner` state `constant_one_fails` and
`constant_one_fails_corner` for these models, with no hypothesis left. The models realize the
tables; they are not the Whitney fan. Lean does not check that the tables are the Gram data of the
Whitney fields of the square fan. `proofs/fan-constant-one-tables.py` computes them from that
geometry and asserts that its patch cross Grams at the centers `(1/3, 2/5)` and `(3/5, 1/3)` equal
`fanMassF`, `fanMassG` and `crossGF` of `WhitneyDriftTableData`, that its exterior Schur complement
and boundary load equal those computed from `fullMass`, `fullLoad`, `squareMassA` and
`startSection` there, and that the outside block equals `outsideMass`.
-/

namespace Max.FanConstantOneModel

open Matrix RemeshingProjectionCycle FanConstantOneData FanConstantOne
open scoped InnerProductSpace

set_option autoImplicit false

section Construction

/-- The model space for `r` pivots. -/
abbrev Space (r : ℕ) := EuclideanSpace ℝ (Option (Fin r))

variable {r : ℕ}

/-- Field `a`: coordinate `0` at `none` and `L a m * √(d m)` at `some m`. -/
noncomputable def field (L : Matrix (Fin 20) (Fin r) ℚ) (d : Fin r → ℚ) (a : Fin 20) : Space r :=
  WithLp.toLp 2 fun o => o.elim 0 fun m => (L a m : ℝ) * Real.sqrt (d m)

/-- The unit vector of the coordinate `none`. -/
noncomputable def axis (r : ℕ) : Space r := WithLp.toLp 2 fun o => o.elim 1 fun _ => 0

/-- For `0 ≤ d`, the fields have the Gram `L * diagonal d * Lᵀ`. -/
theorem inner_field {L : Matrix (Fin 20) (Fin r) ℚ} {d : Fin r → ℚ} (hd : ∀ m, 0 ≤ d m)
    (a a' : Fin 20) : ⟪field L d a, field L d a'⟫_ℝ = ((L * diagonal d * Lᵀ) a a' : ℚ) := by
  have entry : ((L * diagonal d * Lᵀ) a a' : ℝ) = ∑ m, (L a m : ℝ) * d m * L a' m := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Rat.cast_sum, Rat.cast_mul]
  rw [entry]
  simp only [field, EuclideanSpace.inner_toLp_toLp, dotProduct, Fintype.sum_option, Option.elim,
    Pi.star_apply, star_trivial, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : (0 : ℝ) ≤ d m := by exact_mod_cast hd m
  rw [show (L a' m : ℝ) * Real.sqrt (d m) * ((L a m : ℝ) * Real.sqrt (d m)) =
      L a m * L a' m * (Real.sqrt (d m) * Real.sqrt (d m)) by ring, Real.mul_self_sqrt hm]
  ring

/-- Every field is orthogonal to `axis r`. -/
theorem inner_axis_field (L : Matrix (Fin 20) (Fin r) ℚ) (d : Fin r → ℚ) (a : Fin 20) :
    ⟪axis r, field L d a⟫_ℝ = 0 := by
  simp [axis, field, EuclideanSpace.inner_toLp_toLp, dotProduct, Fintype.sum_option]

/-- Every field lies in the orthogonal complement of the span of `axis r`. -/
theorem field_mem_orthogonal (L : Matrix (Fin 20) (Fin r) ℚ) (d : Fin r → ℚ) (a : Fin 20) :
    field L d a ∈ (Submodule.span ℝ {axis r})ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_axis_field L d a)

/-- Let `L * diagonal d * Lᵀ = G` with `0 ≤ d` and `p ᵥ* block G 0 0 = f`. The fields
`field L d (5 i + k)` and the read `∑ k, p k • field L d k + axis r` realize the tables `G`, `f`. -/
theorem realized {L : Matrix (Fin 20) (Fin r) ℚ} {d : Fin r → ℚ} {G : Matrix (Fin 20) (Fin 20) ℚ}
    {f p : Fin 5 → ℚ} (hd : ∀ m, 0 ≤ d m) (factor : L * diagonal d * Lᵀ = G)
    (read : p ᵥ* block G 0 0 = f) :
    Tables G f (fun i k => field L d ⟨5 * i.val + k.val, by omega⟩)
      (∑ k, (p k : ℝ) • field L d ⟨5 * (0 : Fin 4).val + k.val, by omega⟩ + axis r) := by
  have gram : ∀ a a', ⟪field L d a, field L d a'⟫_ℝ = (G a a' : ℝ) := fun a a' => by
    rw [inner_field hd, factor]
  refine ⟨fun i k l => gram _ _, fun i k l => gram _ _, fun k => ?_⟩
  have e := congrArg (fun v : Fin 5 → ℚ => (v k : ℝ)) read
  simp only [vecMul, dotProduct, block, Matrix.of_apply, Rat.cast_sum, Rat.cast_mul] at e
  rw [inner_add_left, inner_axis_field, add_zero, sum_inner]
  simp only [real_inner_smul_left, gram]
  exact e

end Construction

section Middle

/-- The middle fields: `middleFields i k = field middleFactor middlePivots (5 i + k)`. -/
noncomputable def middleFields (i : Fin 4) (k : Fin 5) : Space 14 :=
  field middleFactor middlePivots ⟨5 * i.val + k.val, by omega⟩

/-- The middle read `∑ k, middleProjection k • middleFields 0 k + axis 14`. -/
noncomputable def middleRead : Space 14 :=
  ∑ k, (middleProjection k : ℝ) • middleFields 0 k + axis 14

/-- The common space of the middle model: the span of `axis 14`. -/
noncomputable def middleCommon : Submodule ℝ (Space 14) := Submodule.span ℝ {axis 14}

private theorem middle_factor :
    middleFactor * diagonal middlePivots * middleFactorᵀ = middleGram := by
  decide +kernel

private theorem middle_pivots : ∀ m, 0 < middlePivots m := by
  decide +kernel

private theorem middle_read : middleProjection ᵥ* block middleGram 0 0 = middleLoad := by
  decide +kernel

/-- The middle model realizes `middleGram` and `middleLoad`. -/
theorem middle_realized : Tables middleGram middleLoad middleFields middleRead :=
  realized (fun m => (middle_pivots m).le) middle_factor middle_read

/-- In the middle model, `constant_one_fails` holds with no hypothesis: for the word with targets
`mesh middleCommon middleFields` at the centers `1, 2, 3, 2, 3, 0` and the input
`x = ∑ k, middleWitness k • middleFields 0 k`, the absolute read of `middleRead` exceeds
`‖P g - Q g‖ * √(2 * loss w x)`. -/
theorem model_constant_one_fails :
    let x := ∑ k, (middleWitness k : ℝ) • middleFields 0 k
    let w := middlePath.map (mesh middleCommon middleFields)
    mesh middleCommon middleFields 0 x = x ∧
      ‖(middleCommon ⊔ Submodule.span ℝ (Set.range (middleFields 0))).starProjection middleRead -
          middleCommon.starProjection middleRead‖ * Real.sqrt (2 * loss w x) <
        |⟪middleRead, wordMap w x - x⟫_ℝ| :=
  constant_one_fails middleCommon middle_realized fun _ _ => field_mem_orthogonal _ _ _

end Middle

section Corner

/-- The corner fields: `cornerFields i k = field cornerFactor cornerPivots (5 i + k)`. -/
noncomputable def cornerFields (i : Fin 4) (k : Fin 5) : Space 16 :=
  field cornerFactor cornerPivots ⟨5 * i.val + k.val, by omega⟩

/-- The corner read `∑ k, cornerOrbit 0 k • cornerFields 0 k + axis 16`. -/
noncomputable def cornerRead : Space 16 :=
  ∑ k, (cornerOrbit 0 k : ℝ) • cornerFields 0 k + axis 16

/-- The common space of the corner model: the span of `axis 16`. -/
noncomputable def cornerCommon : Submodule ℝ (Space 16) := Submodule.span ℝ {axis 16}

private theorem corner_factor :
    cornerFactor * diagonal cornerPivots * cornerFactorᵀ = cornerGram := by
  decide +kernel

private theorem corner_pivots : ∀ m, 0 < cornerPivots m := by
  decide +kernel

private theorem corner_read : cornerOrbit 0 ᵥ* block cornerGram 0 0 = cornerLoad := by
  decide +kernel

/-- The corner model realizes `cornerGram` and `cornerLoad`. -/
theorem corner_realized : Tables cornerGram cornerLoad cornerFields cornerRead :=
  realized (fun m => (corner_pivots m).le) corner_factor corner_read

/-- In the corner model, `constant_one_fails_corner` holds with no hypothesis: for the word with
targets `mesh cornerCommon cornerFields` at the centers `1, 2, 3, 0, 3, 0, 3, 0` and the input
`x = P g - Q g`, the absolute read of `cornerRead` exceeds `‖x‖ * √(2 * loss w x)`. -/
theorem model_constant_one_fails_corner :
    let x := (cornerCommon ⊔ Submodule.span ℝ (Set.range (cornerFields 0))).starProjection
        cornerRead - cornerCommon.starProjection cornerRead
    let w := cornerPath.map (mesh cornerCommon cornerFields)
    mesh cornerCommon cornerFields 0 x = x ∧
      ‖x‖ * Real.sqrt (2 * loss w x) < |⟪cornerRead, wordMap w x - x⟫_ℝ| :=
  constant_one_fails_corner cornerCommon corner_realized fun _ _ => field_mem_orthogonal _ _ _

end Corner

end Max.FanConstantOneModel

/-- info: 'Max.FanConstantOneModel.model_constant_one_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanConstantOneModel.model_constant_one_fails

/-- info: 'Max.FanConstantOneModel.model_constant_one_fails_corner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FanConstantOneModel.model_constant_one_fails_corner
