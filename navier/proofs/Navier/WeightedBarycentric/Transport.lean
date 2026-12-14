import Navier.WeightedBarycentric.Moments

namespace Navier.WeightedBarycentric

noncomputable section

/-- Scaling coordinates scales the exact weighted residual by the same scalar. -/
theorem scaled_residual {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (c : Slope) (t : ℝ) :
    (∑ i ∈ s, a i • (t • X i - t • c)) =
      t • (∑ i ∈ s, a i • (X i - c)) := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← smul_sub, smul_comm]

/-- The stored-point second moment uses the square of the coordinate scale. -/
theorem scaled_total_moment {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (c : Slope) {S : ℝ} (hS : 0 < S) :
    (∑ i ∈ s, a i * ‖S⁻¹ • X i - S⁻¹ • c‖ ^ 2) =
      (∑ i ∈ s, a i * ‖X i - c‖ ^ 2) / S ^ 2 := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr hS.le)]
  simp only [div_eq_mul_inv]
  ring

/-- The squared residual also scales by the square of the coordinate scale. -/
theorem scaled_residual_norm_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (c : Slope) {S : ℝ} (hS : 0 < S) :
    ‖∑ i ∈ s, a i • (S⁻¹ • X i - S⁻¹ • c)‖ ^ 2 =
      ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2 / S ^ 2 := by
  rw [scaled_residual, norm_smul_of_nonneg (inv_nonneg.mpr hS.le)]
  simp only [div_eq_mul_inv]
  ring

/-- One-group transport from coordinate witnesses to a response divided by the original mass.
`D` stays the denominator even when the retained weight sum differs from `D`. -/
theorem scaled_original_mass_response {ι : Type*} (s : Finset ι) (a : ι → ℝ) (X : ι → Slope)
    {K U : Set Slope} {f : Slope → ℝ} {H L v e D S : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hD : 0 < D) (hS : 0 < S)
    (hK : Convex ℝ K) (hKU : K ⊆ U) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hH : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H)
    (hLip : ∀ x ∈ K, ∀ y ∈ K, |f y - f x| ≤ L * ‖y - x‖)
    (hH0 : 0 ≤ H) (hL0 : 0 ≤ L)
    (hX : ∀ i ∈ s, S⁻¹ • X i ∈ K) {c : Slope} (hc : S⁻¹ • c ∈ K)
    (hv : 0 ≤ v ∧ v ≤ ∑ i ∈ s, a i * ‖X i - c‖ ^ 2)
    (hvariance : (∑ i ∈ s, a i) * ((∑ i ∈ s, a i * ‖X i - c‖ ^ 2) - v) ≤
      ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2)
    (he : 0 ≤ e) (hresidual : ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2 ≤ e ^ 2) :
    |(∑ i ∈ s, a i * f (S⁻¹ • X i)) / D -
      ((∑ i ∈ s, a i) / D) * f (S⁻¹ • c)| ≤
      L * e / (D * S) + H * v / (2 * D * S ^ 2) := by
  classical
  by_cases hAz : (∑ i ∈ s, a i) = 0
  · obtain ⟨hsum, _, _⟩ := weighted_zero_mass s a (fun i => S⁻¹ • X i) f (S⁻¹ • c) ha hAz
    rw [hsum, hAz]
    simp only [zero_div, zero_mul, sub_zero, abs_zero]
    have hv0 := hv.1
    positivity
  have hA : 0 < ∑ i ∈ s, a i :=
    lt_of_le_of_ne (Finset.sum_nonneg ha) (Ne.symm hAz)
  have hvScaled : 0 ≤ v / S ^ 2 ∧
      v / S ^ 2 ≤ ∑ i ∈ s, a i * ‖S⁻¹ • X i - S⁻¹ • c‖ ^ 2 := by
    constructor
    · exact div_nonneg hv.1 (sq_nonneg S)
    · rw [scaled_total_moment s a X c hS]
      exact div_le_div_of_nonneg_right hv.2 (sq_nonneg S)
  have hvarianceScaled : (∑ i ∈ s, a i) *
      ((∑ i ∈ s, a i * ‖S⁻¹ • X i - S⁻¹ • c‖ ^ 2) - v / S ^ 2) ≤
        ‖∑ i ∈ s, a i • (S⁻¹ • X i - S⁻¹ • c)‖ ^ 2 := by
    rw [scaled_total_moment s a X c hS, scaled_residual_norm_sq s a X c hS]
    calc
      _ = ((∑ i ∈ s, a i) * ((∑ i ∈ s, a i * ‖X i - c‖ ^ 2) - v)) / S ^ 2 := by ring
      _ ≤ ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2 / S ^ 2 :=
        div_le_div_of_nonneg_right hvariance (sq_nonneg S)
  have hresidualScaled : ‖∑ i ∈ s, a i • (S⁻¹ • X i - S⁻¹ • c)‖ ^ 2 ≤ (e / S) ^ 2 := by
    rw [scaled_residual_norm_sq s a X c hS]
    simpa only [div_pow] using div_le_div_of_nonneg_right hresidual (sq_nonneg S)
  have hresponse := finite_weighted_witness_response s a (fun i => S⁻¹ • X i)
    ha hA hK hKU hU hf hH hLip hH0 hL0 hX hc hvScaled hvarianceScaled
      (div_nonneg he hS.le) hresidualScaled
  calc
    _ = |((∑ i ∈ s, a i * f (S⁻¹ • X i)) - (∑ i ∈ s, a i) * f (S⁻¹ • c)) / D| := by
      congr 1; ring
    _ = |(∑ i ∈ s, a i * f (S⁻¹ • X i)) - (∑ i ∈ s, a i) * f (S⁻¹ • c)| / D := by
      rw [abs_div, abs_of_pos hD]
    _ ≤ (H * (v / S ^ 2) / 2 + L * (e / S)) / D :=
      div_le_div_of_nonneg_right hresponse hD.le
    _ = L * e / (D * S) + H * v / (2 * D * S ^ 2) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- Componentwise integer-coordinate uncertainty bounds physical Euclidean displacement. -/
theorem coordinate_uncertainty {X y : Slope} {u : Fin 2 → ℝ} {S : ℝ}
    (hS : 0 < S) (hcoord : ∀ j, |S * y j - X j| ≤ u j) :
    ‖y - S⁻¹ • X‖ ≤ (u 0 + u 1) / S := by
  let z : Slope := S • y - X
  have hz (j : Fin 2) : |z j| ≤ u j := by simpa [z] using hcoord j
  have hu (j : Fin 2) : 0 ≤ u j := (abs_nonneg _).trans (hz j)
  have hnorm : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hsq (j : Fin 2) : (z j) ^ 2 ≤ (u j) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (z j)) (hu j)).mpr (hz j)
  have hbound : ‖z‖ ≤ u 0 + u 1 := by
    nlinarith [hnorm, hsq 0, hsq 1, norm_nonneg z, hu 0, hu 1,
      mul_nonneg (hu 0) (hu 1)]
  have hscale : y - S⁻¹ • X = S⁻¹ • z := by
    dsimp only [z]
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hS), one_smul]
  rw [hscale, norm_smul_of_nonneg (inv_nonneg.mpr hS.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hS.le)

/-- Coordinate uncertainty is charged before grouping, with the original denominator. -/
theorem coordinate_uncertainty_response {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X Y : ι → Slope) (u : ι → Fin 2 → ℝ) {K : Set Slope} {f : Slope → ℝ}
    {L D S : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (hD : 0 < D) (hS : 0 < S)
    (hL : 0 ≤ L) (hLip : ∀ x ∈ K, ∀ y ∈ K, |f y - f x| ≤ L * ‖y - x‖)
    (hX : ∀ i ∈ s, S⁻¹ • X i ∈ K) (hY : ∀ i ∈ s, Y i ∈ K)
    (hcoord : ∀ i ∈ s, ∀ j, |S * Y i j - X i j| ≤ u i j) :
    |(∑ i ∈ s, a i * f (Y i)) / D - (∑ i ∈ s, a i * f (S⁻¹ • X i)) / D| ≤
      L * (∑ i ∈ s, a i * (u i 0 + u i 1)) / (D * S) := by
  have hsum : |(∑ i ∈ s, a i * f (Y i)) - (∑ i ∈ s, a i * f (S⁻¹ • X i))| ≤
      L * (∑ i ∈ s, a i * (u i 0 + u i 1)) / S := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ s, |a i * f (Y i) - a i * f (S⁻¹ • X i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, a i * |f (Y i) - f (S⁻¹ • X i)| := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← mul_sub, abs_mul, abs_of_nonneg (ha i hi)]
      _ ≤ ∑ i ∈ s, a i * (L * ((u i 0 + u i 1) / S)) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          ((hLip _ (hX i hi) _ (hY i hi)).trans
            (mul_le_mul_of_nonneg_left (coordinate_uncertainty hS (hcoord i hi)) hL)) (ha i hi)
      _ = L * (∑ i ∈ s, a i * (u i 0 + u i 1)) / S := by
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  calc
    _ = |((∑ i ∈ s, a i * f (Y i)) - (∑ i ∈ s, a i * f (S⁻¹ • X i))) / D| := by
      rw [sub_div]
    _ = |(∑ i ∈ s, a i * f (Y i)) - (∑ i ∈ s, a i * f (S⁻¹ • X i))| / D := by
      rw [abs_div, abs_of_pos hD]
    _ ≤ (L * (∑ i ∈ s, a i * (u i 0 + u i 1)) / S) / D :=
      div_le_div_of_nonneg_right hsum hD.le
    _ = L * (∑ i ∈ s, a i * (u i 0 + u i 1)) / (D * S) := by ring


end
end Navier.WeightedBarycentric
