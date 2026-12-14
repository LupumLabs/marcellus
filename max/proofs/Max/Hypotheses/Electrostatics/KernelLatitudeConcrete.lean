import Max.Hypotheses.Electrostatics.KernelCircleShape
import Max.Hypotheses.Electrostatics.KernelLegendrePoisson
import Max.Hypotheses.Electrostatics.KernelLatitudeApproximation

/-! # Zonal exclusion for an offset inner plane

Averaging may be transferred to the height harmonic before applying
the axial Poisson identity. This needs no longitude data from the rule.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false
noncomputable section

open Polynomial Module MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {r c : ℝ}

namespace Latitude.Circle

/-- The actual circular integral supplies the required moments at every cutoff. -/
theorem poissonMoments (dim : finrank ℝ V = 3) (a : UnitNode V)
    (hr : 0 < r) (hr' : r < 1) (hc : c ∈ Set.Icc (-1:ℝ) 1) (N : ℕ) :
    PoissonMoments a (profile r c) r c N := by
  refine ⟨profile_cont hr hr' hc, ?_, ?_⟩
  · have eq := mean_adjoint dim a hc 1 (poisson_cont hr hr')
    simp only [eval_one, one_mul, mean_one, poisson_mass hr hr'] at eq
    exact eq
  intro n _ p deg layer
  obtain ⟨k, endpoint, mul⟩ := exists_multiplier dim a n p deg layer hc
  unfold profile
  rw [mean_adjoint dim a hc p (poisson_cont hr hr')]
  calc
    _ = ∫ t in (-1:ℝ)..1, k * (p.eval t * poisson r t) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      intro t ht
      dsimp only [mean, average]
      rw [mul _ ht, mul_assoc]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, poisson_reproduce dim a hr hr' n p layer, ← endpoint]
      ring

end Latitude.Circle

open Latitude

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {j D : ℕ}
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ} {a : UnitNode V}

/-- Through degree `2*j+2`, a positive rule on two distinct radii with
an offset inner latitude admits no nonzero outer height zero of degree ≤ j. -/
theorem TwoRadius.offset_zonal_eq_zero (mom : TwoRadius x y w v r D)
    (dim : finrank ℝ V = 3) (budget : 2*j+2 ≤ D)
    (outerMass : 0 < ∑ i, w i) (innerMass : 0 < ∑ i, v i)
    (inner : ∀ z ∈ Band.support y v, ⟪a.val, z.val⟫ = c)
    (hr : r < 1) (hc : 0 < c) (hc' : c < 1)
    {p : ℝ[X]} (deg : p.natDegree ≤ j)
    (outer : ∀ z ∈ Band.support x w, p.eval ⟪a.val, z.val⟫ = 0) : p = 0 := by
  have kernel := Circle.poissonMoments dim a mom.radius.1 hr ⟨by linarith, hc'.le⟩ (2*j+2)
  have shape := Shape.ordConnected_of_moments (by linarith [mom.radius.1])
    (by nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]) hc hc' kernel.cont
    (Circle.circleEquations mom.radius.1 hr hc hc') (1 / ∑ i, v i)
  exact by_contra fun ne => mom.no_zonal_annihilator dim budget outerMass innerMass inner
    kernel shape ne deg outer

/-- At least `j+1` distinct active outer heights, with arbitrary longitudes. -/
theorem TwoRadius.offset_outer_heights (mom : TwoRadius x y w v r D)
    (dim : finrank ℝ V = 3) (budget : 2*j+2 ≤ D)
    (outerMass : 0 < ∑ i, w i) (innerMass : 0 < ∑ i, v i)
    (inner : ∀ z ∈ Band.support y v, ⟪a.val, z.val⟫ = c)
    (hr : r < 1) (hc : 0 < c) (hc' : c < 1)
    (s : Finset ℝ) (cover : ∀ z ∈ Band.support x w, ⟪a.val, z.val⟫ ∈ s) :
    j < s.card :=
  mom.outer_latitudes_bound dim budget outerMass innerMass inner hr hc hc'
    (Circle.poissonMoments dim a mom.radius.1 hr ⟨by linarith, hc'.le⟩ _)
    (Circle.circleEquations mom.radius.1 hr hc hc') s cover

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
