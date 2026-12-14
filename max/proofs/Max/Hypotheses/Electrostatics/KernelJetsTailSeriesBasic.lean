import Max.Hypotheses.Electrostatics.KernelJetsTailLegendre

/-! # Normalized Horner steps at a horizontal pole -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail

set_option autoImplicit false
noncomputable section

/-- Ratio of consecutive unsigned terms, with r the reciprocal eigenvalue. -/
def ratio (m j : ℕ) (r c : ℝ) : ℝ :=
  c/2 * (1 - ((j:ℝ)+m)*((j:ℝ)+m+1)*r) / (((j:ℝ)+1)*((j:ℝ)+m+1))

structure Series (m : ℕ) (r c : ℝ) (F : ℕ → ℝ) : Prop where
  step : ∀ j : ℕ, j < 13 → F j = 1 - ratio m j r c * F (j+1)
  tail : F 13 ∈ Set.Icc (0:ℝ) 1

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail
