import Navier.WeightedBarycentric.Transport

/-! Conditional finite response bounds. These premises carry no physical admission. -/

namespace Navier.WeightedBarycentric

noncomputable section

/-- A partition of the retained samples preserves the original denominator. -/
theorem retained_to_grouped_response {ι β : Type*} [DecidableEq ι]
    (s : Finset ι) (bs : Finset β) (members : β → Finset ι)
    (a : ι → ℝ) (X Y : ι → Slope) (c : β → Slope) (v e : β → ℝ)
    (u : ι → Fin 2 → ℝ) {K U : Set Slope} {f : Slope → ℝ} {L H D S : ℝ}
    (hdisjoint : Set.PairwiseDisjoint (↑bs) members)
    (hcover : bs.biUnion members = s)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hD : 0 < D) (hS : 0 < S)
    (hL0 : 0 ≤ L) (hH0 : 0 ≤ H)
    (hK : Convex ℝ K) (hKU : K ⊆ U) (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hL : ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ L)
    (hH : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H)
    (hX : ∀ i ∈ s, S⁻¹ • X i ∈ K) (hY : ∀ i ∈ s, Y i ∈ K)
    (hc : ∀ b ∈ bs, S⁻¹ • c b ∈ K)
    (hcoord : ∀ i ∈ s, ∀ j, |S * Y i j - X i j| ≤ u i j)
    (hv : ∀ b ∈ bs, 0 ≤ v b ∧ v b ≤ ∑ i ∈ members b, a i * ‖X i - c b‖ ^ 2)
    (hvariance : ∀ b ∈ bs,
      (∑ i ∈ members b, a i) * ((∑ i ∈ members b, a i * ‖X i - c b‖ ^ 2) - v b) ≤
        ‖∑ i ∈ members b, a i • (X i - c b)‖ ^ 2)
    (he : ∀ b ∈ bs, 0 ≤ e b)
    (hresidual : ∀ b ∈ bs, ‖∑ i ∈ members b, a i • (X i - c b)‖ ^ 2 ≤ (e b) ^ 2) :
    |(∑ i ∈ s, a i * f (Y i)) / D -
      (∑ b ∈ bs, (∑ i ∈ members b, a i) * f (S⁻¹ • c b)) / D| ≤
        L * ((∑ b ∈ bs, e b) + (∑ i ∈ s, a i * (u i 0 + u i 1))) / (D * S) +
          H * (∑ b ∈ bs, v b) / (2 * D * S ^ 2) := by
  classical
  have hmem {b : β} (hb : b ∈ bs) {i : ι} (hi : i ∈ members b) : i ∈ s := by
    rw [← hcover]
    exact Finset.mem_biUnion.mpr ⟨b, hb, hi⟩
  have hLip : ∀ x ∈ K, ∀ y ∈ K, |f y - f x| ≤ L * ‖y - x‖ :=
    fun _ hx _ hy => response_lipschitz_of_gradient hK hKU hU hf hL hx hy
  have hgroup (b : β) (hb : b ∈ bs) :
      |(∑ i ∈ members b, a i * f (S⁻¹ • X i)) / D -
        ((∑ i ∈ members b, a i) / D) * f (S⁻¹ • c b)| ≤
          L * e b / (D * S) + H * v b / (2 * D * S ^ 2) :=
    scaled_original_mass_response (members b) a X (fun i hi => ha i (hmem hb hi)) hD hS
      hK hKU hU hf hH hLip hH0 hL0 (fun i hi => hX i (hmem hb hi)) (hc b hb)
      (hv b hb) (hvariance b hb) (he b hb) (hresidual b hb)
  have hflatten : (∑ i ∈ s, a i * f (S⁻¹ • X i)) =
      ∑ b ∈ bs, ∑ i ∈ members b, a i * f (S⁻¹ • X i) := by
    rw [← hcover, Finset.sum_biUnion hdisjoint]
  have hnominal : |(∑ i ∈ s, a i * f (S⁻¹ • X i)) / D -
      (∑ b ∈ bs, (∑ i ∈ members b, a i) * f (S⁻¹ • c b)) / D| ≤
        L * (∑ b ∈ bs, e b) / (D * S) + H * (∑ b ∈ bs, v b) / (2 * D * S ^ 2) := by
    rw [hflatten, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ b ∈ bs, |(∑ i ∈ members b, a i * f (S⁻¹ • X i)) / D -
          ((∑ i ∈ members b, a i) * f (S⁻¹ • c b)) / D| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ bs, (L * e b / (D * S) + H * v b / (2 * D * S ^ 2)) := by
        apply Finset.sum_le_sum
        intro b hb
        simpa only [div_mul_eq_mul_div] using hgroup b hb
      _ = L * (∑ b ∈ bs, e b) / (D * S) + H * (∑ b ∈ bs, v b) / (2 * D * S ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
          ← Finset.mul_sum, ← Finset.mul_sum]
  have huncertainty := coordinate_uncertainty_response s a X Y u ha hD hS hL0 hLip hX hY hcoord
  calc
    _ ≤ |(∑ i ∈ s, a i * f (Y i)) / D - (∑ i ∈ s, a i * f (S⁻¹ • X i)) / D| +
        |(∑ i ∈ s, a i * f (S⁻¹ • X i)) / D -
          (∑ b ∈ bs, (∑ i ∈ members b, a i) * f (S⁻¹ • c b)) / D| :=
      abs_sub_le _ _ _
    _ ≤ L * (∑ i ∈ s, a i * (u i 0 + u i 1)) / (D * S) +
        (L * (∑ b ∈ bs, e b) / (D * S) + H * (∑ b ∈ bs, v b) / (2 * D * S ^ 2)) :=
      add_le_add huncertainty hnominal
    _ = _ := by ring

end
end Navier.WeightedBarycentric
