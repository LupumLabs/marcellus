import Max.Hypotheses.PolyMax.Parametric.Chart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactness.Lindelof

/-! # Generic regularity for finite-dimensional families of square systems

It suffices that the joint derivative is onto at the relevant zeros.
Only the parameter projection in each local chart needs Sard's lemma.
-/

namespace Max.Hypotheses.PolyMax.Parametric

open Filter Topology MeasureTheory

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem critical_image (f : E → E) :
    μ (f '' {u | DifferentiableAt ℝ f u ∧ ¬ Function.Injective (fderiv ℝ f u)}) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ f) μ
    (fun u hu => hu.1.hasFDerivAt.hasFDerivWithinAt) (fun u hu => ?_)
  by_contra ne
  exact hu.2 (LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne))))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : E × V → V} {U : Set (E × V)}

private def bad (F : E × V → V) (U : Set (E × V)) :=
  {z ∈ U | F z = 0 ∧ ¬ Function.Bijective (fderiv ℝ (fun x => F (z.1,x)) z.2)}

private theorem local_null (smooth : ∀ z ∈ U, ContDiffAt ℝ 1 F z)
    (rank : ∀ z ∈ U, F z = 0 → Function.Surjective (fderiv ℝ F z))
    (z : E × V) (hz : z ∈ bad F U) :
    ∃ W ∈ 𝓝 z, μ (Prod.fst '' (W ∩ bad F U)) = 0 := by
  obtain ⟨A, H, inv⟩ := joint_coordinates (smooth z hz.1) (rank z hz.1 hz.2.1)
  refine ⟨_, inv.eventually_nhds, measure_mono_null ?_ (critical_image μ (projection H))⟩
  rintro _ ⟨y, ⟨hy, by'⟩, rfl⟩
  have near : ∀ᶠ w in 𝓝 y, H (A w, F w) = w ∧ DifferentiableAt ℝ H (A w, F w) := hy
  obtain ⟨left, hd⟩ := near.self_of_nhds
  have singular := mt (spatial_regular ((smooth y by'.1).differentiableAt one_ne_zero)
    by'.2.1 (near.mono fun _ h => h.1) hd) by'.2.2
  rw [by'.2.1] at left hd
  have diff : DifferentiableAt ℝ (fun t => H (t,0)) (A y) :=
    hd.comp (A y) (hasFDerivAt_prodMk_left (A y) (0 : V)).differentiableAt
  exact ⟨A y, ⟨diff.fst, singular⟩, congrArg Prod.fst left⟩

/-- For almost every parameter, every zero in the specified set is regular.
The set need not be open or measurable. -/
theorem ae_regular_joint (smooth : ∀ z ∈ U, ContDiffAt ℝ 1 F z)
    (rank : ∀ z ∈ U, F z = 0 → Function.Surjective (fderiv ℝ F z)) :
    ∀ᵐ t ∂μ, ∀ x, (t,x) ∈ U → F (t,x) = 0 →
      Function.Bijective (fderiv ℝ (fun y => F (t,y)) x) := by
  choose W nhds null using local_null μ smooth rank
  obtain ⟨T, count, cover⟩ := (HereditarilyLindelofSpace.isLindelof (bad F U)).elim_nhds_subcover'
    W nhds
  let S (z : bad F U) := Prod.fst '' (W z z.2 ∩ bad F U)
  have small : μ (⋃ z ∈ T, S z) = 0 :=
    (measure_biUnion_null_iff count).mpr fun z _ => null z z.2
  refine ae_iff.mpr (measure_mono_null ?_ small)
  intro t ht
  by_contra h
  apply ht
  intro x hx zero
  by_contra singular
  have b : (t,x) ∈ bad F U := ⟨hx, zero, singular⟩
  obtain ⟨z, hz, mem⟩ := Set.mem_iUnion₂.mp (cover b)
  exact h (Set.mem_iUnion₂.mpr ⟨z, hz, (t,x), ⟨mem,b⟩, rfl⟩)

/-- A sufficient test using only parameter motion. -/
theorem ae_regular (smooth : ∀ z ∈ U, ContDiffAt ℝ 1 F z)
    (rank : ∀ z ∈ U, F z = 0 → Function.Surjective (fderiv ℝ (fun t => F (t,z.2)) z.1)) :
    ∀ᵐ t ∂μ, ∀ x, (t,x) ∈ U → F (t,x) = 0 →
      Function.Bijective (fderiv ℝ (fun y => F (t,y)) x) :=
  ae_regular_joint μ smooth fun z hz h => joint_surjective (smooth z hz) (rank z hz h)

end
end Max.Hypotheses.PolyMax.Parametric
