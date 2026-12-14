import Navier.WeightedBarycentric.Taylor

namespace Navier.WeightedBarycentric

noncomputable section

/-- The weighted residual is the mass times the barycentre displacement. -/
theorem weighted_center_relation {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (c : Slope) (hA : (∑ i ∈ s, a i) ≠ 0) :
    ∑ i ∈ s, a i • (X i - c) =
      (∑ i ∈ s, a i) • (s.centerMass a X - c) := by
  classical
  rw [Finset.centerMass, smul_sub, smul_smul, mul_inv_cancel₀ hA, one_smul]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]

/-- First-derivative admission gives the Lipschitz response used below. -/
theorem response_lipschitz_of_gradient {K U : Set Slope} {f : Slope → ℝ} {L : ℝ}
    (hK : Convex ℝ K) (hKU : K ⊆ U) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hL : ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ L)
    {x y : Slope} (hx : x ∈ K) (hy : y ∈ K) :
    |f y - f x| ≤ L * ‖y - x‖ := by
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hf.contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt (by norm_num))
      hL hK hx hy

/-- Positive mass, true barycentre, central variance, and a stored point in the support.
No normalization is applied to the weighted response. -/
theorem finite_weighted_response {ι : Type*} (s : Finset ι) (a : ι → ℝ) (X : ι → Slope)
    {K U : Set Slope} {f : Slope → ℝ} {H L : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hA : 0 < ∑ i ∈ s, a i)
    (hK : Convex ℝ K) (hKU : K ⊆ U) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hH : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H)
    (hLip : ∀ x ∈ K, ∀ y ∈ K, |f y - f x| ≤ L * ‖y - x‖)
    (hX : ∀ i ∈ s, X i ∈ K) {c : Slope} (hc : c ∈ K) :
    let A := ∑ i ∈ s, a i
    let b := s.centerMass a X
    let W := ∑ i ∈ s, a i * ‖X i - b‖ ^ 2
    let r := ∑ i ∈ s, a i • (X i - c)
    |(∑ i ∈ s, a i * f (X i)) - A * f c| ≤ H * W / 2 + L * ‖r‖ := by
  classical
  let A := ∑ i ∈ s, a i
  let b := s.centerMass a X
  let W := ∑ i ∈ s, a i * ‖X i - b‖ ^ 2
  let r := ∑ i ∈ s, a i • (X i - c)
  change |(∑ i ∈ s, a i * f (X i)) - A * f c| ≤ H * W / 2 + L * ‖r‖
  have hb : b ∈ K := hK.centerMass_mem ha hA hX
  have hcenter : ∑ i ∈ s, a i • (X i - b) = 0 := by
    simpa only [b, sub_self, smul_zero] using weighted_center_relation s a X b (ne_of_gt hA)
  have hlinear : ∑ i ∈ s, a i * fderiv ℝ f b (X i - b) = 0 := by
    calc
      _ = fderiv ℝ f b (∑ i ∈ s, a i • (X i - b)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = 0 := by rw [hcenter, map_zero]
  have hrepr : (∑ i ∈ s, a i * (f (X i) - f b - fderiv ℝ f b (X i - b))) =
      (∑ i ∈ s, a i * f (X i)) - A * f b := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hlinear, sub_zero, ← Finset.sum_mul]
  have hsum : |(∑ i ∈ s, a i * f (X i)) - A * f b| ≤ H / 2 * W := by
    rw [← hrepr]
    calc
      _ ≤ ∑ i ∈ s, |a i * (f (X i) - f b - fderiv ℝ f b (X i - b))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, a i * |f (X i) - f b - fderiv ℝ f b (X i - b)| := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_mul, abs_of_nonneg (ha i hi)]
      _ ≤ ∑ i ∈ s, a i * (H / 2 * ‖X i - b‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (sharp_response hK hKU hU hf hH hb (hX i hi)) (ha i hi)
      _ = H / 2 * W := by
        dsimp only [W]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hdrift : |A * (f b - f c)| ≤ L * ‖r‖ := by
    calc
      _ = A * |f b - f c| := by rw [abs_mul, abs_of_nonneg hA.le]
      _ ≤ A * (L * ‖b - c‖) := mul_le_mul_of_nonneg_left (hLip c hc b hb) hA.le
      _ = L * ‖r‖ := by
        dsimp only [r]
        rw [weighted_center_relation s a X c (ne_of_gt hA), norm_smul_of_nonneg hA.le]
        dsimp only [A, b]
        ring
  calc
    _ = |((∑ i ∈ s, a i * f (X i)) - A * f b) + A * (f b - f c)| := by
      congr 1; ring
    _ ≤ |(∑ i ∈ s, a i * f (X i)) - A * f b| + |A * (f b - f c)| := abs_add_le _ _
    _ ≤ H / 2 * W + L * ‖r‖ := add_le_add hsum hdrift
    _ = H * W / 2 + L * ‖r‖ := by ring

/-- Zero nonnegative mass makes the response and stored-point moments exactly zero. -/
theorem weighted_zero_mass {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (f : Slope → ℝ) (c : Slope)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hA : ∑ i ∈ s, a i = 0) :
    (∑ i ∈ s, a i * f (X i)) = 0 ∧
      (∑ i ∈ s, a i • (X i - c)) = 0 ∧
      (∑ i ∈ s, a i * ‖X i - c‖ ^ 2) = 0 := by
  have hz : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA
  constructor
  · exact Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])
  constructor
  · exact Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_smul])
  · exact Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])


end
end Navier.WeightedBarycentric
