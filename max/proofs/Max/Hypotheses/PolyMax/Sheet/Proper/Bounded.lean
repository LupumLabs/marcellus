import Max.Hypotheses.PolyMax.Sheet.Proper.Boundary
import Max.Hypotheses.PolyMax.Sheet.Proper.Perturb

/-! # Uniform compactness of the softened real roots -/

namespace Max.Hypotheses.PolyMax.Sheet.Proper

open Filter Topology Relative

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

/-- All real solutions to nearby bidegree-preserving deformations of
the softened lift remain in a common compact set. No genericity or
regularity hypotheses on the original data are required. -/
theorem bounded (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) {t : ℝ} (ht : 0 < t)
    (U W : Point j → (Spatial ⊕ Ratio j) → ℝ)
    (du : ∀ i, (fun z => U z i) ∈ Bidegree.level _ _ (degrees j i))
    (dw : ∀ i, (fun z => W z i) ∈ Bidegree.level _ _ (degrees j i)) :
    ∃ K : Set (Point j), IsCompact K ∧ ∀ᶠ r : ℝ in 𝓝 0, ∀ z,
      system p q j t z + r • U z + r^2 • W z = 0 → z ∈ K :=
  perturb (degrees j) (system p q j t) (homogeneous p q j t) (continuous_homogeneous p q j t)
    (homogeneous_chart p q j t) (boundary ht) U W du dw

end
end Max.Hypotheses.PolyMax.Sheet.Proper
