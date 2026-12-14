import Max.Hypotheses.Electrostatics.KernelOuterRank
import Max.Hypotheses.Electrostatics.KernelLatitudeAlgebra
import Max.Hypotheses.Electrostatics.KernelLatitudeLayers
import Max.Hypotheses.Electrostatics.KernelMomentRule

/-! # Parallel latitude exclusion for finite two-radius rules -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false

open Finset Module
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {r c d : ℝ} {D : ℕ} {a : UnitNode V}

theorem Latitude.evaluate_eq (hw : ∀ i, 0 ≤ w i)
    (outer : ∀ z ∈ Band.support x w, ⟪a.val, z.val⟫ = c) (p : ℝ → ℝ) :
    evaluate x w (fun z => p ⟪a.val,z⟫) = (∑ i, w i) * p c := by
  classical
  rw [evaluate, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rcases (hw i).eq_or_lt with z | hi
  · rw [← z, zero_mul, zero_mul]
  rw [outer _ (active_node x hw hi)]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Exactness through degree four rules out one latitude per shell about a common
axis. Both supports are active supports and no angular symmetry is required. -/
theorem TwoRadius.no_parallel_latitudes (mom : TwoRadius x y w v r D)
    (dim : finrank ℝ V = 3) (budget : 4 ≤ D)
    (outer : ∀ z ∈ Band.support x w, ⟪a.val,z.val⟫ = c)
    (inner : ∀ z ∈ Band.support y v, ⟪a.val,z.val⟫ = d) : False := by
  have test (n : ℕ) (hn : n < D) (p : ℝ → ℝ)
      (hp : Band.Layer n (fun z => p ⟪a.val,z⟫)) :
      (∑ i, w i)*p c + r^(n+1)*((∑ i, v i)*p d) = 0 := by
    rw [← Latitude.evaluate_eq mom.outer outer, ← Latitude.evaluate_eq mom.inner inner]
    exact mom.balance n hn _ hp
  refine Latitude.incompatible (sum_nonneg fun i _ => mom.outer i)
    (sum_nonneg fun i _ => mom.inner i) (by rw [mom.mass]; exact zero_lt_one)
    mom.radius.1 (c := c) (d := d) ?_ ?_ ?_ ?_
  · simpa only [Nat.zero_add, pow_one, id_eq] using test 0 (by omega) id (Latitude.one dim a)
  · exact test 1 (by omega) (fun t => 3*t^2-1) (Latitude.two dim a)
  · exact test 2 (by omega) (fun t => 5*t^3-3*t) (Latitude.three dim a)
  · exact test 3 (by omega) (fun t => 35*t^4-30*t^2+3) (Latitude.four dim a)

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
