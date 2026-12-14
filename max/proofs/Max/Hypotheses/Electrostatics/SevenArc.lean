import Max.Hypotheses.Electrostatics.CurveJetForm
import Max.Hypotheses.Electrostatics.SevenZero
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Separation.Connected

/-! # Seven-site arcs must have nonzero potential -/

namespace Max.Hypotheses.Electrostatics

open CurveJet

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {γ : ℝ → V} {I : Set ℝ}

/-- Only the field equation is needed for constancy on an open interval. -/
theorem equilibrium_potential_constant (ho : IsOpen I) (hc : IsPreconnected I)
    (hd : DifferentiableOn ℝ γ I) (he : ∀ t ∈ I, Equilibrium p q (γ t)) :
    ∃ c : ℝ, ∀ t ∈ I, Kelvin.potential p q (γ t) = c := by
  have zero (t) (ht : t ∈ I) : HasDerivAt (fun s => Kelvin.potential p q (γ s)) 0 t := by
    have diff := hd.differentiableAt (ho.mem_nhds ht)
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      hasDerivAt_mass (q := q) diff i ((he t ht).1 i)
    simp only [neg_mul, Finset.sum_neg_distrib, mean_rate_of_equilibrium (he t ht), neg_zero] at h
    exact h
  exact ho.exists_is_const_of_deriv_eq_zero hc
    (fun t ht => (zero t ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (zero _ ht).deriv)

/-- Nonconstant differentiable arcs suffice, even with stationary points. -/
theorem seven_arc_potential [FiniteDimensional ℝ V] (size : Fintype.card ι = 7)
    (dim : Module.finrank ℝ V = 3) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (span : affineSpan ℝ (Set.range p) = ⊤) (ho : IsOpen I) (hc : IsPreconnected I)
    (hd : DifferentiableOn ℝ γ I) (moves : (γ '' I).Nontrivial)
    (he : ∀ t ∈ I, Exceptional p q (γ t)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ I, Kelvin.potential p q (γ t) = c := by
  obtain ⟨c, eq⟩ := equilibrium_potential_constant ho hc hd fun t ht => (he t ht).1
  refine ⟨c, ?_, eq⟩
  rintro rfl
  apply (hc.image γ hd.continuousOn).infinite_of_nontrivial moves
  apply (seven_zero_finite size dim hp hq span).subset
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨he t ht, eq t ht⟩

end Max.Hypotheses.Electrostatics
