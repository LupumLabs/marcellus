import Max.Geometry.DiamondStripModelFields
import Max.Whitney.FanConstantOne

/-! # A bridge kernel without constant one

The model is `Model = L²(μ)⁴` of `Max.DiamondStripModelFields`, with `μ` Lebesgue measure on
`[-1, 1]`. For real `r` and `n : Fin 4 → ℝ`, `bridgeTail r n = field r n 0` is the class of
`w ↦ 1_{w ≥ r} n`, and for `r, s ∈ [-1, 1]`
`⟪bridgeTail r n, bridgeTail s n'⟫_ℝ = n ⬝ᵥ (bridgeMoment (max r s) *ᵥ n')` with
`bridgeMoment r = (1 - r) • 1` (`inner_bridgeTail`). `bridgeMoment` decreases in the positive
semidefinite order (`bridgeMoment_antitone`), and `bridgeMomentInverse = (1/2) • 1` is the inverse
of `bridgeMoment (-1)` (`bridgeMoment_neg_one_inverse`). `bridgeCommon` is spanned by the four
fields `bridgeTail (-1) (Pi.single k 1)`.

For real `a`, `bridgeColumn a = (1, 4 a, 0, 0)`, affine in `a` and never zero
(`bridgeColumn_ne_zero`), and `bridgeField a` is
`bridgeTail a (bridgeColumn a) - bridgeTail (-1) (bridgeMomentInverse *ᵥ (bridgeMoment a *ᵥ
bridgeColumn a))`, the construction of the strip model's `jumpField` with the factor `Λ(w)`
replaced by the identity and the jump matrix replaced by the column `bridgeColumn a`. For
`a ∈ [-1, 1]` it is orthogonal to `bridgeCommon` (`bridgeField_mem_orthogonal`), and for
`s, t ∈ [-1, 1]` the cross Gram has the bridge form
`⟪bridgeField s, bridgeField t⟫_ℝ = bridgeColumn s ⬝ᵥ ((bridgeMoment (max s t) -
bridgeMoment s * bridgeMomentInverse * bridgeMoment t) *ᵥ bridgeColumn t)` (`bridge_form`), with
the scalar value `bridgeGram s t = (bridgeColumn s ⬝ᵥ bridgeColumn t) *
((1 - max s t) - (1 - s) (1 - t) / 2)` (`inner_bridgeField`).

`bridgeMesh a` projects onto `bridgeCommon` plus the span of `bridgeField a`. The closed word
`bridgeWord` has targets `bridgeMesh 0`, `bridgeMesh (1/2)`, `bridgeMesh (-1/2)`, and
`bridge_return` gives `wordMap bridgeWord (bridgeField (-1/2)) = (-1/75) • bridgeField (-1/2)`.
`bridge_constant_one_fails`: for every read `g` whose orthogonal projection `x` onto the span of
`bridgeField (-1/2)` is nonzero, `bridgeMesh (-1/2) x = x` and
`‖x‖ * √(2 * loss bridgeWord x) < |⟪g, wordMap bridgeWord x - x⟫_ℝ|`. This is the bound of
`Max.DiamondStripModel.closed_read_le`, reversed, for this family. So a cross Gram of the bridge
form with a moment decreasing in the positive semidefinite order does not by itself give the bound
with constant one; `closed_read_le` uses the strip model's own moment and jump matrix, which this
family replaces by `(1 - r) • 1` and an affine column.
-/

namespace Max.BridgeKernelControls

open MeasureTheory Set Matrix
open Max.DiamondStripModel Max.RemeshingProjectionCycle Max.FanConstantOne
open scoped InnerProductSpace

set_option autoImplicit false

section Kernel

/-- `(1 - r) • 1`, for every real `r`. -/
noncomputable def bridgeMoment (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := (1 - r) • 1

/-- `(1/2) • 1`, the inverse of `bridgeMoment (-1)`. -/
noncomputable def bridgeMomentInverse : Matrix (Fin 4) (Fin 4) ℝ := (1 / 2 : ℝ) • 1

/-- `bridgeMoment (-1) * bridgeMomentInverse = 1`. -/
theorem bridgeMoment_neg_one_inverse : bridgeMoment (-1) * bridgeMomentInverse = 1 := by
  rw [bridgeMoment, bridgeMomentInverse, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul]
  norm_num

/-- `bridgeMoment s - bridgeMoment t` is positive semidefinite whenever `s ≤ t`. -/
theorem bridgeMoment_antitone {s t : ℝ} (hst : s ≤ t) :
    (bridgeMoment s - bridgeMoment t).PosSemidef := by
  rw [bridgeMoment, bridgeMoment, ← sub_smul]
  exact Matrix.PosSemidef.one.smul (by linarith)

/-- `(1, 4 a, 0, 0)`, for every real `a`. -/
noncomputable def bridgeColumn (a : ℝ) : Fin 4 → ℝ := ![1, 4 * a, 0, 0]

/-- `bridgeColumn a ≠ 0` for every real `a`. -/
theorem bridgeColumn_ne_zero (a : ℝ) : bridgeColumn a ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [bridgeColumn, Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- `(bridgeColumn s ⬝ᵥ bridgeColumn t) * ((1 - max s t) - (1 - s) (1 - t) / 2)`. -/
noncomputable def bridgeGram (s t : ℝ) : ℝ :=
  (bridgeColumn s ⬝ᵥ bridgeColumn t) * ((1 - max s t) - (1 - s) * (1 - t) / 2)

/-- `bridgeGram s t` is the bridge form of `bridgeMoment`, `bridgeMomentInverse` and the columns. -/
theorem bridge_form (s t : ℝ) :
    bridgeGram s t = bridgeColumn s ⬝ᵥ ((bridgeMoment (max s t) -
      bridgeMoment s * bridgeMomentInverse * bridgeMoment t) *ᵥ bridgeColumn t) := by
  simp only [bridgeGram, bridgeMoment, bridgeMomentInverse, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

end Kernel

section Fields

/-- `field r n 0`, the class of `w ↦ 1_{w ≥ r} n`, for every real `r` and every `n`. -/
noncomputable def bridgeTail (r : ℝ) (n : Fin 4 → ℝ) : Model := field r n 0

/-- For `r, s ∈ [-1, 1]`, `⟪bridgeTail r n, bridgeTail s n'⟫_ℝ =
n ⬝ᵥ (bridgeMoment (max r s) *ᵥ n')`. -/
theorem inner_bridgeTail {r s : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1)
    (n n' : Fin 4 → ℝ) :
    ⟪bridgeTail r n, bridgeTail s n'⟫_ℝ = n ⬝ᵥ (bridgeMoment (max r s) *ᵥ n') := by
  rw [bridgeTail, bridgeTail, inner_field hr hs, bridgeMoment, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul]
  simp only [pairing, Pi.zero_apply, dotProduct, Fin.sum_univ_four, smul_eq_mul]
  ring

/-- The span of the four fields `bridgeTail (-1) (Pi.single k 1)`. -/
noncomputable def bridgeCommon : Submodule ℝ Model :=
  Submodule.span ℝ (Set.range fun k : Fin 4 => bridgeTail (-1) (Pi.single k 1))

instance bridgeCommon_finiteDimensional : FiniteDimensional ℝ bridgeCommon :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- `bridgeTail a (bridgeColumn a) -
bridgeTail (-1) (bridgeMomentInverse *ᵥ (bridgeMoment a *ᵥ bridgeColumn a))`. -/
noncomputable def bridgeField (a : ℝ) : Model :=
  bridgeTail a (bridgeColumn a) -
    bridgeTail (-1) (bridgeMomentInverse *ᵥ (bridgeMoment a *ᵥ bridgeColumn a))

private theorem commonPart (a : ℝ) (v : Fin 4 → ℝ) :
    bridgeMomentInverse *ᵥ (bridgeMoment a *ᵥ v) = ((1 - a) / 2) • v := by
  rw [bridgeMoment, bridgeMomentInverse, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  congr 1
  ring

/-- For `s, t ∈ [-1, 1]`, `⟪bridgeField s, bridgeField t⟫_ℝ = bridgeGram s t`. -/
theorem inner_bridgeField {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ⟪bridgeField s, bridgeField t⟫_ℝ = bridgeGram s t := by
  rw [bridgeField, bridgeField, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_bridgeTail hs ht, inner_bridgeTail hs neg_one_mem,
    inner_bridgeTail neg_one_mem ht, inner_bridgeTail neg_one_mem neg_one_mem,
    max_eq_left hs.1, max_eq_right ht.1, max_self, commonPart, commonPart]
  simp only [bridgeGram, bridgeMoment, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

private theorem mem_orthogonal_common {y : Model}
    (h : ∀ k : Fin 4, ⟪bridgeTail (-1) (Pi.single k 1), y⟫_ℝ = 0) : y ∈ bridgeCommonᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction (fun z hz => ?_) (by simp) (fun u v _ _ hu hv => by
    rw [inner_add_left, hu, hv, add_zero]) (fun r u _ hu => by
    rw [real_inner_smul_left, hu, mul_zero]) hu
  obtain ⟨k, rfl⟩ := hz
  exact h k

/-- For `a ∈ [-1, 1]`, `bridgeField a` is orthogonal to `bridgeCommon`. -/
theorem bridgeField_mem_orthogonal {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    bridgeField a ∈ bridgeCommonᗮ := by
  refine mem_orthogonal_common fun k => ?_
  rw [bridgeField, inner_sub_right, inner_bridgeTail neg_one_mem ha,
    inner_bridgeTail neg_one_mem neg_one_mem, max_eq_right ha.1, max_self, commonPart]
  simp only [bridgeMoment, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    single_dotProduct, smul_eq_mul]
  ring

end Fields

section Word

/-- `bridgeCommon` plus the span of `bridgeField a`. -/
noncomputable def bridgeSpace (a : ℝ) : Submodule ℝ Model := bridgeCommon ⊔ ℝ ∙ bridgeField a

instance bridgeSpace_finiteDimensional (a : ℝ) : FiniteDimensional ℝ (bridgeSpace a) := by
  unfold bridgeSpace
  infer_instance

instance bridgeSpace_hasOrthogonalProjection (a : ℝ) :
    (bridgeSpace a).HasOrthogonalProjection :=
  inferInstance

/-- The orthogonal projection onto `bridgeSpace a`. -/
noncomputable def bridgeMesh (a : ℝ) : Projection Model := Projection.ofSubmodule (bridgeSpace a)

/-- For `a ∈ [-1, 1]` and `y` orthogonal to `bridgeCommon`,
`bridgeMesh a y = (⟪bridgeField a, y⟫_ℝ / ⟪bridgeField a, bridgeField a⟫_ℝ) • bridgeField a`. -/
theorem bridgeMesh_apply {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) {y : Model} (hy : y ∈ bridgeCommonᗮ) :
    bridgeMesh a y =
      (⟪bridgeField a, y⟫_ℝ / ⟪bridgeField a, bridgeField a⟫_ℝ) • bridgeField a := by
  set B := ℝ ∙ bridgeField a
  have le : B ≤ bridgeCommonᗮ :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (bridgeField_mem_orthogonal ha)
  have line : bridgeMesh a y = B.starProjection y := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.mem_sup_right (Submodule.starProjection_apply_mem B y)) fun v hv => ?_
    obtain ⟨c, hc, β, hβ, rfl⟩ := Submodule.mem_sup.mp hv
    rw [inner_add_right, B.starProjection_inner_eq_zero y β hβ, add_zero, inner_sub_left,
      Submodule.inner_left_of_mem_orthogonal hc hy,
      Submodule.inner_left_of_mem_orthogonal hc (le (Submodule.starProjection_apply_mem B y)),
      sub_zero]
  rw [line, Submodule.starProjection_singleton ℝ y, real_inner_self_eq_norm_sq]
  simp

/-- For `a, s ∈ [-1, 1]` and real `c`,
`bridgeMesh a (c • bridgeField s) = (c * (bridgeGram a s / bridgeGram a a)) • bridgeField a`. -/
theorem bridgeMesh_smul_field {a s : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1)
    (c : ℝ) :
    bridgeMesh a (c • bridgeField s) = (c * (bridgeGram a s / bridgeGram a a)) • bridgeField a := by
  rw [bridgeMesh_apply ha (Submodule.smul_mem _ c (bridgeField_mem_orthogonal hs)),
    real_inner_smul_right, inner_bridgeField ha hs, inner_bridgeField ha ha, mul_div_assoc]

/-- The closed word with targets `bridgeMesh 0`, `bridgeMesh (1/2)`, `bridgeMesh (-1/2)`. -/
noncomputable def bridgeWord : List (Projection Model) :=
  [bridgeMesh 0, bridgeMesh (1 / 2), bridgeMesh (-1 / 2)]

private theorem gram_values :
    bridgeGram 0 (-1 / 2) = 1 / 4 ∧ bridgeGram 0 0 = 1 / 2 ∧ bridgeGram (1 / 2) 0 = 1 / 4 ∧
      bridgeGram (1 / 2) (1 / 2) = 15 / 8 ∧ bridgeGram (-1 / 2) (1 / 2) = -3 / 8 ∧
      bridgeGram (-1 / 2) (-1 / 2) = 15 / 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [bridgeGram, bridgeColumn, dotProduct, Fin.sum_univ_succ, max_def]

/-- `wordMap bridgeWord (bridgeField (-1/2)) = (-1/75) • bridgeField (-1/2)`. -/
theorem bridge_return :
    wordMap bridgeWord (bridgeField (-1 / 2)) = (-1 / 75 : ℝ) • bridgeField (-1 / 2) := by
  have hm : (-1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hh : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gram_values
  have start : wordMap bridgeWord (bridgeField (-1 / 2)) =
      wordMap bridgeWord ((1 : ℝ) • bridgeField (-1 / 2)) := by
    rw [one_smul]
  rw [start]
  simp only [bridgeWord, wordMap_cons, wordMap_nil]
  rw [bridgeMesh_smul_field h0 hm, bridgeMesh_smul_field hh h0, bridgeMesh_smul_field hm hh,
    g1, g2, g3, g4, g5, g6]
  norm_num

/-- For every read `g` whose orthogonal projection `x` onto the span of `bridgeField (-1/2)` is
nonzero, `bridgeMesh (-1/2) x = x` and
`‖x‖ * √(2 * loss bridgeWord x) < |⟪g, wordMap bridgeWord x - x⟫_ℝ|`. -/
theorem bridge_constant_one_fails (g : Model)
    (nonzero : (ℝ ∙ bridgeField (-1 / 2)).starProjection g ≠ 0) :
    bridgeMesh (-1 / 2) ((ℝ ∙ bridgeField (-1 / 2)).starProjection g) =
        (ℝ ∙ bridgeField (-1 / 2)).starProjection g ∧
      ‖(ℝ ∙ bridgeField (-1 / 2)).starProjection g‖ *
          Real.sqrt (2 * loss bridgeWord ((ℝ ∙ bridgeField (-1 / 2)).starProjection g)) <
        |⟪g, wordMap bridgeWord ((ℝ ∙ bridgeField (-1 / 2)).starProjection g) -
          (ℝ ∙ bridgeField (-1 / 2)).starProjection g⟫_ℝ| := by
  set K := ℝ ∙ bridgeField (-1 / 2)
  have mem : K.starProjection g ∈ K := K.starProjection_apply_mem g
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mem
  have image : wordMap bridgeWord (K.starProjection g) =
      (-1 / 75 : ℝ) • K.starProjection g := by
    rw [← hc, map_smul, bridge_return, smul_comm]
  refine ⟨Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_sup_right mem),
    negative_return_refutes K g bridgeWord ?_ ?_⟩
  · rw [image]
    exact K.smul_mem _ mem
  · rw [image, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have : 0 < ‖K.starProjection g‖ ^ 2 := pow_pos (norm_pos_iff.mpr nonzero) 2
    linarith

end Word

end Max.BridgeKernelControls

/-- info: 'Max.BridgeKernelControls.bridge_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BridgeKernelControls.bridge_form

/-- info: 'Max.BridgeKernelControls.bridge_constant_one_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BridgeKernelControls.bridge_constant_one_fails
