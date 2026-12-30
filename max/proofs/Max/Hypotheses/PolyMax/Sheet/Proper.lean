import Max.Hypotheses.PolyMax.Sheet.Proper.Bounded
import Max.Hypotheses.PolyMax.Sheet.Proper.Graph
import Max.Hypotheses.PolyMax.Sheet.Proper.Strength

/-! # Real compactness and generic regularity for the softened lift -/

namespace Max.Hypotheses.PolyMax.Sheet.Proper

open Filter Topology MeasureTheory Relative

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space}

/-- Almost every strength vector yields simple roots on all real sheets
of the relative polynomial system. -/
theorem ae_simple (full : affineSpan ℝ (Set.range p) = ⊤) (j : Fin n)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ q : Fin n → ℝ ∂volume, ∀ z, system p q j t z = 0 →
      Function.Bijective (fderiv ℝ (system p q j t) z) := by
  filter_upwards [ae_soft full j ht] with q reg z h
  obtain ⟨s,x,hs,rfl⟩ := graph p q j ht z h
  have zero : Soft.soft p (charges q s) j t x = 0 := by
    ext k
    have eq := congrFun h (.inl (some k))
    rw [graph_force ht hs,Pi.zero_apply] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero 3 (radial_pos ht p x j).ne')
  exact (simple ht hs zero (reg s x zero)).2

/-- The sites and softening parameter may be kept fixed. -/
theorem generic (full : affineSpan ℝ (Set.range p) = ⊤) (q : Fin n → ℝ)
    (j : Fin n) {t : ℝ} (ht : 0 < t) :
    ∃ᶠ q' in 𝓝 q, ∀ z, system p q' j t z = 0 →
      Function.Bijective (fderiv ℝ (system p q' j t) z) :=
  mem_closure_iff_frequently.mp (Measure.dense_of_ae (ae_simple full j ht) q)

end
end Max.Hypotheses.PolyMax.Sheet.Proper
