import Max.Hypotheses.PolyMax.Packing.Signed.Layers
import Max.Hypotheses.PolyMax.Packing.Spatial

/-! # Global packing for signed Coulomb equilibria

The squared length uses absolute charges. The cancellation fraction
controls the loss relative to the positive estimate. The dyadic,
logarithmic and power bounds apply to disjoint balls at arbitrary
equilibria, without any regularity assumption on the field zeros.
-/

namespace Max.Hypotheses.PolyMax.Packing

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {Z : Finset Space} {r : Space → ℝ}

/-- A dyadic lower bound for the cancellation fraction costs only a
linear factor in the number of levels. -/
theorem Selection.signed_threshold (sel : Selection p q Z r) (hp : Function.Injective p)
    (act : ∃ i, q i ≠ 0) (m : ℕ) (h : ∀ x ∈ Z, ((2:ℝ)^m)⁻¹ ≤ cancellation p q x) :
    ∑ x ∈ Z, r x ^ 2 / lengthSq p |q| x ≤
      320 * spatialConstant n * ((n:ℝ) - 1) * (m + 3 : ℝ) :=
  sel.threshold_of_local act (signed_local hp act) m h

/-- The contribution from roots with cancellation fraction at least η
is bounded by O(n³ log(2/η)). -/
theorem Selection.signed_log (sel : Selection p q Z r) (hp : Function.Injective p)
    (act : ∃ i, q i ≠ 0) {η : ℝ} (pos : 0 < η) (le : η ≤ 1) :
    (∑ x ∈ Z with η ≤ cancellation p q x, r x ^ 2 / lengthSq p |q| x) ≤
      320 * spatialConstant n * ((n:ℝ) - 1) * (Real.log (1/η) / Real.log 2 + 4) :=
  sel.log_of_local act (signed_local hp act) pos le

/-- Every positive power of the cancellation fraction suffices to
bound the weighted sum over the entire selection. -/
theorem Selection.signed_power (sel : Selection p q Z r) (hp : Function.Injective p)
    (act : ∃ i, q i ≠ 0) {α : ℝ} (ha : 0 < α) :
    (∑ x ∈ Z, cancellation p q x ^ α * (r x ^ 2 / lengthSq p |q| x)) ≤
      320 * spatialConstant n * ((n:ℝ) - 1) * (3 + 1 / (1 - (1/2:ℝ)^α)) :=
  sel.power_of_local act (signed_local hp act) ha

end
end Max.Hypotheses.PolyMax.Packing
