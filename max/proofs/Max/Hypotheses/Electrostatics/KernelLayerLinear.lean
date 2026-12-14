import Max.Hypotheses.Electrostatics.SphereBandDensity

/-! # Linear combinations within one spherical harmonic layer -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.Band.Layer

set_option autoImplicit false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {n : ℕ} {f g : V → ℝ}

theorem smul (hf : Layer n f) (c : ℝ) : Layer n (c • f) := by
  refine ⟨Submodule.smul_mem _ _ hf.1, fun h hh => ?_⟩
  change pairing (c • restrict hf.1) (restrict hh) = 0
  rw [map_smul, LinearMap.smul_apply]
  exact (congrArg (c • ·) (hf.2 h hh)).trans (smul_zero _)

theorem add (hf : Layer n f) (hg : Layer n g) : Layer n (f + g) := by
  refine ⟨Submodule.add_mem _ hf.1 hg.1, fun h hh => ?_⟩
  change pairing (restrict hf.1 + restrict hg.1) (restrict hh) = 0
  rw [map_add, LinearMap.add_apply]
  exact (congrArg₂ (· + ·) (hf.2 h hh) (hg.2 h hh)).trans (add_zero _)

end Max.Hypotheses.Electrostatics.SpherePolynomial.Band.Layer
