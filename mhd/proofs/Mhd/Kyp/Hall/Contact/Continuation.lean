import Mhd.Kyp.Hall.Contact.Optimal
import Mhd.Kyp.Hall.Contact.Gap

/-!
# Uniform finite error for the optimal live Hall rate

The support at the validated root gives the global rate. The fixed
support at zero penalty controls the signed error. The contrast gap
itself parametrizes the construction, including the upper endpoint.
-/

namespace Mhd.HallContrast.Continuation

open HallSixLayer.Locality

/-- Every positive gap through one ten-thousandth has a globally optimal
contact satisfying the signed quadratic estimate. -/
theorem quadratic_gap (A : SplitContact) (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 0.0001) :
    ∃ (ε : ℝ) (P : SplitDesign) (W : SplitSupport),
      0 < ε ∧ W.Contact P (splitCritical - δ) ε ∧
      A.coefficientSq * ε < δ ∧ δ ≤ A.coefficientSq * ε + 5.37 * ε^2 := by
  obtain ⟨B,_,hb⟩ := splitContact_bracket
  obtain ⟨v,hv,hr,W,hw,_⟩ := supported_root B hb δ hd hu
  rw [A.coefficient_unique B]
  exact ⟨_,_,_,penalty_pos hd hv, hw, gap B hb δ hd hu v hv hr⟩

/-- The leading law strictly underestimates the minimum weak rate. -/
theorem uniform_finite_error (A : SplitContact) (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 0.0001) :
    let r := minimumRate (splitCritical - δ) * Real.sqrt δ / Real.sqrt A.coefficientSq
    0 < r - 1 ∧ r - 1 < 103/250 * δ := by
  obtain ⟨ε,P,W,he,hw,lo,hi⟩ := quadratic_gap A δ hd hu
  simpa only [sub_sub_cancel] using hw.finite_error (contrast_nonneg hu) he A
    (by rwa [sub_sub_cancel]) (by rwa [sub_sub_cancel])

open Filter Topology in
/-- The same constant governs the limit and the uniform finite estimate. -/
theorem uniform_rate :
    ∃ K : ℝ, (1.5983644044866342804305846349 < K ∧ K < 1.5983644044866342804305846350) ∧
      Tendsto (fun c => minimumRate c * Real.sqrt (splitCritical-c)) (𝓝[<] splitCritical) (𝓝 K) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 0.0001 →
        let r := minimumRate (splitCritical - δ) * Real.sqrt δ / K
        0 < r - 1 ∧ r - 1 < 103/250 * δ ∧ 103/250 * δ ≤ 0.0000412 := by
  obtain ⟨A⟩ := splitContact_exists
  refine ⟨_, A.coefficient_bounds, A.rate_limit, fun δ hd hu => ?_⟩
  obtain ⟨lo,hi⟩ := uniform_finite_error A δ hd hu
  exact ⟨lo, hi, by linarith only [hu]⟩

end Mhd.HallContrast.Continuation
