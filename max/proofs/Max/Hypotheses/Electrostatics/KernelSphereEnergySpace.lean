import Max.Hypotheses.Electrostatics.RepresentedKernelWitness

/-! # Area inner product on spherical restrictions -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy

set_option autoImplicit false
noncomputable section

open MeasureTheory Module Finset

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m n b : ℕ}

def up (h : n ≤ b) : restrictions V n →ₗ[ℝ] restrictions V b :=
  Submodule.inclusion (Submodule.map_mono (mono h))

export Band (product)

variable (V m) in
@[reducible] private def core : InnerProductSpace.Core ℝ (restrictions V m) where
  inner f g := gram f g
  conj_inner_symm f g := gram_comm g f
  re_inner_nonneg f := gram_nonneg f
  add_left f g h := by change gram (f+g) h = _; rw [map_add]; rfl
  smul_left f g r := by change gram (r • f) g = _; rw [map_smul]; rfl
  definite _ h := gram_detects h

scoped instance (m : ℕ) : NormedAddCommGroup (restrictions V m) :=
  (core V m).toNormedAddCommGroup

scoped instance (m : ℕ) : InnerProductSpace ℝ (restrictions V m) :=
  InnerProductSpace.ofCore (core V m).toCore

/-- Use the area metric for continuous maps and their operator norms. -/
scoped instance (n : ℕ) : UniformSpace (restrictions V n) :=
  (inferInstance : MetricSpace (restrictions V n)).toPseudoMetricSpace.toUniformSpace

scoped instance (n : ℕ) : TopologicalSpace (restrictions V n) :=
  (inferInstance : UniformSpace (restrictions V n)).toTopologicalSpace

theorem inner_area (f g : restrictions V m) :
    inner ℝ f g = areaMoment V _ (product f g) := rfl

theorem inner_up (h : n ≤ b) (f g : restrictions V n) :
    inner ℝ (up h f) (up h g) = inner ℝ f g := rfl

theorem inner_restrict {f g : V → ℝ} (hf : f ∈ space V m) (hg : g ∈ space V m) :
    inner ℝ (restrict hf) (restrict hg) = Band.pair f g := rfl

theorem norm_restrict {f : V → ℝ} (hf : f ∈ space V m) :
    ‖restrict hf‖ = √(Band.pair f f) := by
  rw [← inner_restrict hf hf, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy
