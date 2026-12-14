import Navier.WeightedBarycentric.Finite

namespace Navier.WeightedBarycentric

noncomputable section
open scoped InnerProductSpace

/-- The central moment identity is exact; the norm is Euclidean. -/
theorem central_moment_identity {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (c : Slope) (hA : 0 < ∑ i ∈ s, a i) :
    let A := ∑ i ∈ s, a i
    let b := s.centerMass a X
    let T := ∑ i ∈ s, a i * ‖X i - c‖ ^ 2
    let W := ∑ i ∈ s, a i * ‖X i - b‖ ^ 2
    let r := ∑ i ∈ s, a i • (X i - c)
    A * T = A * W + ‖r‖ ^ 2 := by
  classical
  let A := ∑ i ∈ s, a i
  let b := s.centerMass a X
  let T := ∑ i ∈ s, a i * ‖X i - c‖ ^ 2
  let W := ∑ i ∈ s, a i * ‖X i - b‖ ^ 2
  let r := ∑ i ∈ s, a i • (X i - c)
  change A * T = A * W + ‖r‖ ^ 2
  have hcenter : ∑ i ∈ s, a i • (X i - b) = 0 := by
    simpa only [b, sub_self, smul_zero] using weighted_center_relation s a X b (ne_of_gt hA)
  have hcross : ∑ i ∈ s, a i * ⟪X i - b, b - c⟫_ℝ = 0 := by
    calc
      _ = ⟪∑ i ∈ s, a i • (X i - b), b - c⟫_ℝ := by
        simp only [sum_inner, real_inner_smul_left]
      _ = 0 := by rw [hcenter, inner_zero_left]
  have hsplit : T = W + A * ‖b - c‖ ^ 2 := by
    dsimp only [T, W, A]
    calc
      _ = ∑ i ∈ s, (a i * ‖X i - b‖ ^ 2 +
          2 * (a i * ⟪X i - b, b - c⟫_ℝ) + a i * ‖b - c‖ ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hsub : X i - c = (X i - b) + (b - c) := by abel
        rw [hsub, norm_add_sq_real]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          hcross, ← Finset.sum_mul]
        ring
  have hr : ‖r‖ ^ 2 = A ^ 2 * ‖b - c‖ ^ 2 := by
    dsimp only [r]
    rw [weighted_center_relation s a X c (ne_of_gt hA), norm_smul_of_nonneg hA.le]
    change (A * ‖b - c‖) ^ 2 = A ^ 2 * ‖b - c‖ ^ 2
    ring
  rw [hsplit, hr]
  ring

/-- The central moment is the stored-point moment minus the residual correction. -/
theorem central_moment_sub_residual {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (c : Slope) (hA : 0 < ∑ i ∈ s, a i) :
    (∑ i ∈ s, a i * ‖X i - s.centerMass a X‖ ^ 2) =
      (∑ i ∈ s, a i * ‖X i - c‖ ^ 2) -
        ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2 / (∑ i ∈ s, a i) := by
  have hidentity := central_moment_identity s a X c hA
  dsimp only at hidentity
  calc
    _ = ((∑ i ∈ s, a i) * (∑ i ∈ s, a i * ‖X i - c‖ ^ 2) -
        ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2) / (∑ i ∈ s, a i) :=
      (eq_div_iff (ne_of_gt hA)).mpr (by nlinarith [hidentity])
    _ = _ := by rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hA)]

/-- The certificate inequalities imply central-variance and residual bounds.
The interval admission for `v` is explicit, although these two deductions need only the other data. -/
theorem moment_witness_bounds {A T W v e : ℝ} {r : Slope}
    (hA : 0 < A) (hidentity : A * T = A * W + ‖r‖ ^ 2)
    (_hv : 0 ≤ v ∧ v ≤ T) (hvariance : A * (T - v) ≤ ‖r‖ ^ 2)
    (he : 0 ≤ e) (hresidual : ‖r‖ ^ 2 ≤ e ^ 2) :
    W ≤ v ∧ ‖r‖ ≤ e := by
  constructor
  · apply (mul_le_mul_iff_left₀ hA).mp
    nlinarith [hidentity, hvariance]
  · exact (sq_le_sq₀ (norm_nonneg r) he).mp hresidual

/-- Exact moment witnesses compose with the proved smooth finite response theorem. -/
theorem finite_weighted_witness_response {ι : Type*} (s : Finset ι) (a : ι → ℝ) (X : ι → Slope)
    {K U : Set Slope} {f : Slope → ℝ} {H L v e : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hA : 0 < ∑ i ∈ s, a i)
    (hK : Convex ℝ K) (hKU : K ⊆ U) (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hH : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ H)
    (hLip : ∀ x ∈ K, ∀ y ∈ K, |f y - f x| ≤ L * ‖y - x‖)
    (hH0 : 0 ≤ H) (hL0 : 0 ≤ L)
    (hX : ∀ i ∈ s, X i ∈ K) {c : Slope} (hc : c ∈ K)
    (hv : 0 ≤ v ∧ v ≤ ∑ i ∈ s, a i * ‖X i - c‖ ^ 2)
    (hvariance : (∑ i ∈ s, a i) * ((∑ i ∈ s, a i * ‖X i - c‖ ^ 2) - v) ≤
      ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2)
    (he : 0 ≤ e) (hresidual : ‖∑ i ∈ s, a i • (X i - c)‖ ^ 2 ≤ e ^ 2) :
    |(∑ i ∈ s, a i * f (X i)) - (∑ i ∈ s, a i) * f c| ≤ H * v / 2 + L * e := by
  let A := ∑ i ∈ s, a i
  let b := s.centerMass a X
  let T := ∑ i ∈ s, a i * ‖X i - c‖ ^ 2
  let W := ∑ i ∈ s, a i * ‖X i - b‖ ^ 2
  let r := ∑ i ∈ s, a i • (X i - c)
  have hid : A * T = A * W + ‖r‖ ^ 2 := central_moment_identity s a X c hA
  obtain ⟨hW, hr⟩ := moment_witness_bounds hA hid hv hvariance he hresidual
  have hbound : |(∑ i ∈ s, a i * f (X i)) - A * f c| ≤ H * W / 2 + L * ‖r‖ :=
    finite_weighted_response s a X ha hA hK hKU hU hf hH hLip hX hc
  calc
    _ ≤ H * W / 2 + L * ‖r‖ := hbound
    _ ≤ H * v / 2 + L * e := add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW hH0) (by norm_num))
      (mul_le_mul_of_nonneg_left hr hL0)

/-- The zero-mass branch reuses the already proved exact zero theorem. -/
theorem zero_mass_witness_response {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (X : ι → Slope) (f : Slope → ℝ) (c : Slope) {H L v e : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hA : ∑ i ∈ s, a i = 0)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hv : 0 ≤ v) (he : 0 ≤ e) :
    |(∑ i ∈ s, a i * f (X i)) - (∑ i ∈ s, a i) * f c| ≤ H * v / 2 + L * e := by
  obtain ⟨hsum, _, _⟩ := weighted_zero_mass s a X f c ha hA
  rw [hsum, hA, zero_mul, sub_zero, abs_zero]
  positivity


end
end Navier.WeightedBarycentric
