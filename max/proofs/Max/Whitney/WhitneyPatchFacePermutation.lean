import Max.Remeshing.TetrahedronGreen
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Permutations of the common ordered reference triangle. The same affine
formula evaluates over rational evidence and real face coordinates. -/

namespace Max.WhitneyPatchFacePermutation

open MeasureTheory TetrahedronGreen

set_option autoImplicit false

/-- The three reference corners in the order of the retained vertices. -/
def corner {R : Type*} [Zero R] [One R] : Fin 3 → R × R := ![(0, 0), (1, 0), (0, 1)]

/-- Barycentric coordinates of the reference triangle. -/
def weights {R : Type*} [CommRing R] (q : R × R) : Fin 3 → R :=
  ![1 - q.1 - q.2, q.1, q.2]

/-- Move each old weight into the coordinate of its image under the permutation. -/
def permute {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 3)) (q : R × R) : R × R :=
  (weights q (σ.symm 1), weights q (σ.symm 2))

section Ring

variable {R : Type*} [CommRing R]

private theorem weights_sum (q : R × R) : ∑ i, weights q i = 1 := by
  simp [Fin.sum_univ_three, weights, Matrix.cons_val]
  ring

theorem weights_permute (σ : Equiv.Perm (Fin 3)) (q : R × R) (i : Fin 3) :
    weights (permute σ q) i = weights q (σ.symm i) := by
  fin_cases i
  · have total := (σ.symm.sum_comp (weights q)).trans (weights_sum q)
    rw [Fin.sum_univ_three] at total
    change 1 - weights q (σ.symm 1) - weights q (σ.symm 2) = weights q (σ.symm 0)
    linear_combination -total
  · rfl
  · rfl

@[simp] theorem permute_one (q : R × R) : permute (1 : Equiv.Perm (Fin 3)) q = q := rfl

theorem permute_mul (σ τ : Equiv.Perm (Fin 3)) (q : R × R) :
    permute (σ * τ) q = permute σ (permute τ q) := by
  apply Prod.ext
  · change weights q ((σ * τ).symm 1) = weights (permute τ q) (σ.symm 1)
    rw [weights_permute]
    rfl
  · change weights q ((σ * τ).symm 2) = weights (permute τ q) (σ.symm 2)
    rw [weights_permute]
    rfl

private theorem weights_corner (i j : Fin 3) :
    weights (corner (R := R) i) j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [weights, corner, Matrix.cons_val]

@[simp] theorem permute_corner (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    permute σ (corner (R := R) i) = corner (σ i) := by
  have entry (j : Fin 3) : weights (permute σ (corner (R := R) i)) j =
      weights (corner (σ i)) j := by
    rw [weights_permute, weights_corner, weights_corner]
    simp only [Equiv.symm_apply_eq]
  exact Prod.ext (entry 1) (entry 2)

private theorem weights_affine (i : Fin 3) (q : R × R) :
    weights q i = weights (0, 0) i + q.1 * (weights (1, 0) i - weights (0, 0) i) +
      q.2 * (weights (0, 1) i - weights (0, 0) i) := by
  fin_cases i <;> simp [weights, Matrix.cons_val]
  ring

/-- Three corner values determine the affine reparametrization. -/
theorem permute_affine (σ : Equiv.Perm (Fin 3)) (q : R × R) :
    permute σ q = permute σ (0, 0) +
      q.1 • (permute σ (1, 0) - permute σ (0, 0)) +
      q.2 • (permute σ (0, 1) - permute σ (0, 0)) := by
  exact Prod.ext (weights_affine (σ.symm 1) q) (weights_affine (σ.symm 2) q)

/-- The rational and real formulas agree under the coordinate embedding. -/
theorem permute_map {S : Type*} [CommRing S] (f : R →+* S)
    (σ : Equiv.Perm (Fin 3)) (q : R × R) :
    permute σ (Prod.map f f q) = Prod.map f f (permute σ q) := by
  have entry (i : Fin 3) : weights (Prod.map f f q) i = f (weights q i) := by
    fin_cases i <;> simp [weights, Matrix.cons_val]
  exact Prod.ext (entry (σ.symm 1)) (entry (σ.symm 2))

end Ring

/-- Corner j of the reference facet is vertex j of the increasing retained list. -/
theorem referenceFacet_corner (i : Fin 4) (j : Fin 3) :
    referenceFacet i (corner (R := ℝ) j) =
      (![(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)] :
        Fin 4 → TetrahedronMoments.Point) (i.succAbove j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [referenceFacet, corner, Fin.succAbove, Fin.lt_def, Matrix.cons_val]
  all_goals rfl

private theorem continuous_weight (i : Fin 3) :
    Continuous (fun q : FacePoint => weights q i) := by
  fin_cases i
  · change Continuous (fun q : FacePoint => 1 - q.1 - q.2)
    fun_prop
  · exact continuous_fst
  · exact continuous_snd

theorem continuous_permute (σ : Equiv.Perm (Fin 3)) :
    Continuous (permute (R := ℝ) σ) :=
  (continuous_weight (σ.symm 1)).prodMk (continuous_weight (σ.symm 2))

/-- The permutation acts on the ambient plane and restricts to the face. -/
def reparam (σ : Equiv.Perm (Fin 3)) : FacePoint ≃ᵐ FacePoint where
  toFun := permute σ
  invFun := permute σ.symm
  left_inv q := by
    rw [← permute_mul, show σ.symm * σ = 1 from inv_mul_cancel σ, permute_one]
  right_inv q := by
    rw [← permute_mul, show σ * σ.symm = 1 from mul_inv_cancel σ, permute_one]
  measurable_toFun := (continuous_permute σ).measurable
  measurable_invFun := (continuous_permute σ.symm).measurable

@[simp] theorem reparam_apply (σ : Equiv.Perm (Fin 3)) (q : FacePoint) :
    reparam σ q = permute σ q := rfl

@[simp] theorem reparam_corner (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    reparam σ (corner (R := ℝ) i) = corner (σ i) :=
  permute_corner σ i

theorem reparam_affine (σ : Equiv.Perm (Fin 3)) (q : FacePoint) :
    reparam σ q = reparam σ (0, 0) +
      q.1 • (reparam σ (1, 0) - reparam σ (0, 0)) +
      q.2 • (reparam σ (0, 1) - reparam σ (0, 0)) :=
  permute_affine σ q

private theorem measurePreserving_reflectSecond :
    MeasurePreserving (fun q : FacePoint => (q.1, 1 - q.1 - q.2)) := by
  let μ : Measure ℝ := volume
  change MeasurePreserving _ (μ.prod μ) (μ.prod μ)
  refine (MeasurePreserving.id μ).skew_product (g := fun x y => 1 - x - y) ?_ ?_
  · change Measurable (fun q : FacePoint => 1 - q.1 - q.2)
    fun_prop
  · exact Filter.Eventually.of_forall fun x =>
      ((volume : Measure ℝ).measurePreserving_sub_left (1 - x)).map_eq

private theorem measurePreserving_reflectFirst :
    MeasurePreserving (fun q : FacePoint => (1 - q.1 - q.2, q.2)) := by
  have swap : MeasurePreserving (Prod.swap : FacePoint → FacePoint) :=
    Measure.measurePreserving_swap
  convert swap.comp (measurePreserving_reflectSecond.comp swap) using 1
  funext q
  apply Prod.ext
  · change 1 - q.1 - q.2 = 1 - q.2 - q.1
    ring
  · rfl

private theorem measurePreserving_swapCorners (i j : Fin 3) :
    MeasurePreserving (permute (R := ℝ) (Equiv.swap i j)) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact MeasurePreserving.id volume
    | exact measurePreserving_reflectFirst
    | exact measurePreserving_reflectSecond
    | exact Measure.measurePreserving_swap

private theorem measurePreserving_permute (σ : Equiv.Perm (Fin 3)) :
    MeasurePreserving (permute (R := ℝ) σ) := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · exact MeasurePreserving.id volume
  · intro τ i j _ ih
    rw [show permute (R := ℝ) (Equiv.swap i j * τ) =
      permute (Equiv.swap i j) ∘ permute τ from funext (permute_mul _ _)]
    exact (measurePreserving_swapCorners i j).comp ih

private theorem mem_face_weights (q : FacePoint) :
    q ∈ faceReference ↔ ∀ i, 0 ≤ weights q i := by
  constructor
  · rintro ⟨hx, hy, hsum⟩ i
    fin_cases i
    · change 0 ≤ 1 - q.1 - q.2
      linarith
    · exact hx
    · exact hy
  · intro nonneg
    have h : 0 ≤ 1 - q.1 - q.2 := nonneg 0
    exact ⟨nonneg 1, nonneg 2, by linarith⟩

@[simp] theorem corner_mem_face (i : Fin 3) : corner (R := ℝ) i ∈ faceReference := by
  rw [mem_face_weights]
  intro j
  rw [weights_corner]
  split <;> norm_num

@[simp] theorem reparam_mem_face (σ : Equiv.Perm (Fin 3)) (q : FacePoint) :
    reparam σ q ∈ faceReference ↔ q ∈ faceReference := by
  simp only [reparam_apply, mem_face_weights, weights_permute]
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h (σ i)
  · intro h i
    exact h (σ.symm i)

/-- Vertex permutations preserve the restricted Lebesgue measure of the face. -/
theorem measurePreserving_reparam (σ : Equiv.Perm (Fin 3)) :
    MeasurePreserving (reparam σ)
      (volume.restrict faceReference) (volume.restrict faceReference) := by
  have full : MeasurePreserving (reparam σ) := measurePreserving_permute σ
  have preimage : reparam σ ⁻¹' faceReference = faceReference :=
    Set.ext (reparam_mem_face σ)
  simpa only [preimage] using full.restrict_preimage_emb (reparam σ).measurableEmbedding faceReference

private def rotate : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 2

/-- The integer-coefficient formulas evaluate directly at rational points. -/
theorem rational_controls :
    permute (R := ℚ) rotate (1 / 4, 1 / 8) = (5 / 8, 1 / 4) ∧
    permute (R := ℚ) (Equiv.swap 0 2) (1 / 4, 1 / 8) = (1 / 4, 5 / 8) := by decide +kernel

end Max.WhitneyPatchFacePermutation

/-- info: 'Max.WhitneyPatchFacePermutation.measurePreserving_reparam' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchFacePermutation.measurePreserving_reparam

/-- info: 'Max.WhitneyPatchFacePermutation.reparam_affine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchFacePermutation.reparam_affine

/-- info: 'Max.WhitneyPatchFacePermutation.rational_controls' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchFacePermutation.rational_controls
