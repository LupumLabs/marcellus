import Max.Hypotheses.PolyMax.Packing.Rotation
import Max.Hypotheses.PolyMax.Packing.Coulomb

/-! # Intrinsic packing for arbitrary positive configurations

Positive charges allow repeated sites. The local estimate has quadratic
dependence on the site count. Summing over scales costs one more factor.
-/

namespace Max.Hypotheses.PolyMax.Packing

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}

theorem positive_local (p : Fin n → Space) (pos : ∀ i, 0 < q i) :
    LocalBound p q (spatialConstant n) :=
  local_of_component_lines (component_lines (v := WithLp.toLp 2 fun _ => (1 : ℝ))
    p pos (fun _ => zero_lt_one))

/-- Disjoint balls with twice-radius clearance, centered at any equilibria.
Neither nondegeneracy nor isolation is required. -/
theorem Selection.spatial {Z : Finset Space} {r : Space → ℝ}
    (sel : Selection p q Z r) (pos : ∀ i, 0 < q i) :
    ∑ x ∈ Z, r x ^ 2 / lengthSq p q x ≤
      800 * spatialConstant n * (((sites p).card : ℝ) - 1) :=
  sel.weighted_le pos (positive_local p pos)

end
end Max.Hypotheses.PolyMax.Packing
