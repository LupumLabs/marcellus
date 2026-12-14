import Max.Hypotheses.Electrostatics.ParameterChart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactness.Lindelof

/-! # Almost every parameter has only regular zeros

The admissible set can omit singularities of the family. We require joint
smoothness and surjective total derivative only at the zeros under consideration.
-/

namespace Max.Hypotheses.Electrostatics.ParameterRegularity

set_option autoImplicit false
open MeasureTheory Filter Topology

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : P → V → V} {S : P → Set V}

section Measure

variable [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]

private theorem critical_null (π : P → P) : μ (π '' {t | Critical π t}) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := fderiv ℝ π) (fun _ h => h.1.hasFDerivAt.hasFDerivWithinAt) fun t ht => ?_
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    (fun h => ht.2 (LinearMap.ker_eq_bot.mp h))

theorem ae_regular
    (smooth : ∀ p x, x ∈ S p → F p x = 0 → ContDiffAt ℝ 1 (Function.uncurry F) (p, x))
    (onto : ∀ p x, x ∈ S p → F p x = 0 →
      Function.Surjective (fderiv ℝ (Function.uncurry F) (p, x))) :
    ∀ᵐ p ∂μ, ∀ x ∈ S p, F p x = 0 → Function.Bijective (fderiv ℝ (F p) x) := by
  let T := {z : P × V | z.2 ∈ S z.1 ∧ F z.1 z.2 = 0 ∧ ¬ Function.Injective (fderiv ℝ (F z.1) z.2)}
  have cover (z : P × V) : ∃ U ∈ 𝓝 z, z ∈ T → μ (Prod.fst '' (T ∩ U)) = 0 := by
    by_cases hz : z ∈ T
    · obtain ⟨π, hπ⟩ := local_chart (smooth _ _ hz.1 hz.2.1) (onto _ _ hz.1 hz.2.1)
      refine ⟨_, hπ, fun _ => measure_mono_null ?_ (critical_null μ π)⟩
      rintro _ ⟨w, ⟨hw, h⟩, rfl⟩
      exact h hw.2.1 hw.2.2
    exact ⟨Set.univ, univ_mem, fun h => (hz h).elim⟩
  choose U openU nullU using cover
  obtain ⟨I, count, sub, cov⟩ :=
    (HereditarilyLindelofSpace.isLindelof T).elim_nhds_subcover U (fun z _ => openU z)
  have hnull : μ (⋃ z ∈ I, Prod.fst '' (T ∩ U z)) = 0 :=
    (measure_biUnion_null_iff count).mpr fun z hz =>
      nullU z (sub z hz)
  have avoid : ∀ᵐ p ∂μ, p ∉ ⋃ z ∈ I, Prod.fst '' (T ∩ U z) :=
    ae_iff.mpr (by simpa only [not_not, Set.setOf_mem_eq] using hnull)
  filter_upwards [avoid] with p hp x hx he
  suffices hi : Function.Injective (fderiv ℝ (F p) x) from
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  by_contra bad
  have hm : (p, x) ∈ T := ⟨hx, he, bad⟩
  obtain ⟨z, hz, h⟩ := Set.mem_iUnion₂.mp (cov hm)
  exact hp (Set.mem_iUnion₂.mpr ⟨z, hz, (p, x), ⟨hm, h⟩, rfl⟩)

end Measure

theorem frequently_regular
    (smooth : ∀ p x, x ∈ S p → F p x = 0 → ContDiffAt ℝ 1 (Function.uncurry F) (p, x))
    (onto : ∀ p x, x ∈ S p → F p x = 0 →
      Function.Surjective (fderiv ℝ (Function.uncurry F) (p, x)))
    (p : P) : ∃ᶠ q in 𝓝 p, ∀ x ∈ S q, F q x = 0 → Function.Bijective (fderiv ℝ (F q) x) := by
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  exact mem_closure_iff_frequently.mp (Measure.dense_of_ae (ae_regular Measure.addHaar smooth onto) p)

end Max.Hypotheses.Electrostatics.ParameterRegularity
