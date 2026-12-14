import Mathlib.Algebra.Order.Chebyshev
import Max.Remeshing.RemeshingWhitneyNoDwellGeometry

/-!
# Elementwise P1 cutoff interpolation

The nodal product is split at one vertex into a multiple of the original
gradient and a correction controlled by the cutoff oscillation. The exact
triangle mass converts the correction into an area-weighted potential bound.
-/

namespace Max.RemeshingCutoffInterpolation

open MeasureTheory
open RemeshingWhitneyNoDwellGeometry (referenceBarycentric referenceMoment integral_referenceMoment)
open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-- The squared gradient of the nodal cutoff product in terms of the original gradient and the
three nodal potential values. The vectors `g` may include a material square-root weight. -/
theorem nodal_product_gradient_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fin 3 → E) (u χ : Fin 3 → ℝ) {L : ℝ} (hL : 0 ≤ L) (hχ : |χ 0| ≤ 1)
    (hosc : ∀ i, |χ i - χ 0| * ‖g i‖ ≤ L) :
    ‖∑ i, (χ i * u i) • g i‖ ^ 2 ≤ 2 * ‖∑ i, u i • g i‖ ^ 2 +
      6 * L ^ 2 * ∑ i, (u i) ^ 2 := by
  let grad : E := ∑ i, u i • g i
  let correction (i : Fin 3) : E := ((χ i - χ 0) * u i) • g i
  have split : (∑ i, (χ i * u i) • g i) = χ 0 • grad + ∑ i, correction i := by
    dsimp only [grad]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [correction, ← mul_smul, ← add_smul]
    congr 1
    ring
  have gradBound : ‖χ 0 • grad‖ ≤ ‖grad‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ (norm_nonneg grad)
  have correctionBound : ‖∑ i, correction i‖ ≤ L * ∑ i, |u i| := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [correction, norm_smul, Real.norm_eq_abs, abs_mul]
    calc
      _ = (|χ i - χ 0| * ‖g i‖) * |u i| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hosc i) (abs_nonneg _)
  have correctionSq : ‖∑ i, correction i‖ ^ 2 ≤ 3 * L ^ 2 * ∑ i, (u i) ^ 2 := by
    have cs : (∑ i, |u i|) ^ 2 ≤ 3 * ∑ i, (u i) ^ 2 := by
      simpa [sq_abs] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |u i|))
    have nonneg : 0 ≤ L * ∑ i, |u i| :=
      mul_nonneg hL (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    calc
      _ ≤ (L * ∑ i, |u i|) ^ 2 := (sq_le_sq₀ (norm_nonneg _) nonneg).mpr correctionBound
      _ = L ^ 2 * (∑ i, |u i|) ^ 2 := mul_pow _ _ _
      _ ≤ L ^ 2 * (3 * ∑ i, (u i) ^ 2) := mul_le_mul_of_nonneg_left cs (sq_nonneg _)
      _ = _ := by ring
  rw [split]
  calc
    _ ≤ (‖χ 0 • grad‖ + ‖∑ i, correction i‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_add_le _ _)
    _ ≤ 2 * (‖χ 0 • grad‖ ^ 2 + ‖∑ i, correction i‖ ^ 2) := add_sq_le
    _ ≤ 2 * (‖grad‖ ^ 2 + 3 * L ^ 2 * ∑ i, (u i) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr gradBound) correctionSq)
        (by norm_num)
    _ = _ := by dsimp [grad]; ring

/-- The area-normalized consistent P1 mass of the nodal potential on a triangle. -/
def triangleMeanSquare (u : Fin 3 → ℝ) : ℝ :=
  ((∑ i, u i) ^ 2 + ∑ i, (u i) ^ 2) / 12

/-- The cutoff product estimate in terms of the area-normalized P1 mass. -/
theorem nodal_product_gradient_sq_le_mean_square {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fin 3 → E) (u χ : Fin 3 → ℝ) {L : ℝ} (hL : 0 ≤ L) (hχ : |χ 0| ≤ 1)
    (hosc : ∀ i, |χ i - χ 0| * ‖g i‖ ≤ L) :
    ‖∑ i, (χ i * u i) • g i‖ ^ 2 ≤ 2 * ‖∑ i, u i • g i‖ ^ 2 +
      72 * L ^ 2 * triangleMeanSquare u := by
  have mass : (∑ i, (u i) ^ 2) ≤ 12 * triangleMeanSquare u := by
    unfold triangleMeanSquare
    linarith only [sq_nonneg (∑ i, u i)]
  calc
    _ ≤ 2 * ‖∑ i, u i • g i‖ ^ 2 + 6 * L ^ 2 * ∑ i, (u i) ^ 2 :=
      nodal_product_gradient_sq_le g u χ hL hχ hosc
    _ ≤ 2 * ‖∑ i, u i • g i‖ ^ 2 + 6 * L ^ 2 * (12 * triangleMeanSquare u) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left mass (by positivity))
    _ = _ := by ring

/-- The area-weighted local bound for summation over transition cells. -/
theorem weighted_nodal_product_gradient_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fin 3 → E) (u χ : Fin 3 → ℝ) {L area : ℝ} (hL : 0 ≤ L) (harea : 0 ≤ area)
    (hχ : |χ 0| ≤ 1) (hosc : ∀ i, |χ i - χ 0| * ‖g i‖ ≤ L) :
    area * ‖∑ i, (χ i * u i) • g i‖ ^ 2 ≤ 2 * (area * ‖∑ i, u i • g i‖ ^ 2) +
      72 * L ^ 2 * (area * triangleMeanSquare u) := by
  calc
    _ ≤ area * (2 * ‖∑ i, u i • g i‖ ^ 2 + 72 * L ^ 2 * triangleMeanSquare u) :=
      mul_le_mul_of_nonneg_left (nodal_product_gradient_sq_le_mean_square g u χ hL hχ hosc) harea
    _ = _ := by ring

private theorem referenceTriangle_compact : IsCompact (TetrahedronMoments.triangle 1) := by
  have box := isCompact_Icc (a := (0 : ℝ)) (b := 1)
  apply (box.prod box).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · intro p ⟨hx, hy, hsum⟩
    exact ⟨⟨hx, by linarith⟩, hy, by linarith⟩

/-- The exact Lebesgue integral on the reference triangle, whose area is one half. -/
theorem integral_reference_nodal_square (u : Fin 3 → ℝ) :
    (∫ p in TetrahedronMoments.triangle 1, (∑ i, u i * referenceBarycentric p i) ^ 2) =
      triangleMeanSquare u / 2 := by
  have barycentricContinuous (i : Fin 3) : Continuous (fun p => referenceBarycentric p i) := by
    fin_cases i <;> simp [referenceBarycentric, Matrix.cons_val] <;> fun_prop
  have continuousTerm (i j : Fin 3) : Continuous (fun p =>
      (u i * u j) * (referenceBarycentric p i * referenceBarycentric p j)) :=
    continuous_const.mul ((barycentricContinuous i).mul (barycentricContinuous j))
  have expand (p : ℝ × ℝ) : (∑ i, u i * referenceBarycentric p i) ^ 2 =
      ∑ i, ∑ j, (u i * u j) * (referenceBarycentric p i * referenceBarycentric p j) := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc
    _ = ∑ i, ∑ j, (u i * u j) * (referenceMoment i j : ℝ) := by
      simp_rw [expand]
      rw [integral_finsetSum _ (fun i _ =>
        (continuous_finsetSum _ fun j _ => continuousTerm i j).continuousOn.integrableOn_compact
          referenceTriangle_compact)]
      simp_rw [integral_finsetSum _ (fun j _ =>
        (continuousTerm _ j).continuousOn.integrableOn_compact referenceTriangle_compact),
        integral_const_mul, integral_referenceMoment]
    _ = _ := by
      have moment (i j : Fin 3) : (referenceMoment i j : ℝ) =
          if i = j then 1 / 12 else 1 / 24 := by
        by_cases hij : i = j <;> norm_num [referenceMoment, hij]
      simp only [triangleMeanSquare, moment, Fin.sum_univ_three]
      norm_num [Fin.ext_iff]
      ring

/-- The integral of the squared affine potential equals the physical triangle area times its
area-normalized P1 mass. The pullback specifies its real nodal values on any nonsingular chart. -/
theorem integral_affine_nodal_square (A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (o : ℝ × ℝ)
    (u : Fin 3 → ℝ) (f : (ℝ × ℝ) → ℝ)
    (hf : ∀ p ∈ TetrahedronMoments.triangle 1, f (A p + o) = ∑ i, u i * referenceBarycentric p i) :
    (∫ p in (fun q => A q + o) '' TetrahedronMoments.triangle 1, (f p) ^ 2) =
      (|A.toContinuousLinearMap.det| / 2) * triangleMeanSquare u := by
  have measurable : MeasurableSet (TetrahedronMoments.triangle 1) :=
    referenceTriangle_compact.isClosed.measurableSet
  have pullback : (∫ p in TetrahedronMoments.triangle 1, (f (A p + o)) ^ 2) =
      triangleMeanSquare u / 2 := by
    rw [← integral_reference_nodal_square u]
    exact setIntegral_congr_fun measurable fun p hp => congrArg (fun x : ℝ => x ^ 2) (hf p hp)
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurable
    (f := fun p => A p + o) (f' := fun _ => A.toContinuousLinearMap)
    (fun p _ => (A.toContinuousLinearMap.hasFDerivAt.add_const o).hasFDerivWithinAt)
    (fun _ _ _ _ h => A.injective (add_right_cancel h)) (fun p => (f p) ^ 2)]
  simp only [smul_eq_mul, integral_const_mul, pullback]
  ring

end

end Max.RemeshingCutoffInterpolation

/-- info: 'Max.RemeshingCutoffInterpolation.nodal_product_gradient_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingCutoffInterpolation.nodal_product_gradient_sq_le

/-- info: 'Max.RemeshingCutoffInterpolation.weighted_nodal_product_gradient_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingCutoffInterpolation.weighted_nodal_product_gradient_sq_le

/-- info: 'Max.RemeshingCutoffInterpolation.integral_affine_nodal_square' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingCutoffInterpolation.integral_affine_nodal_square
