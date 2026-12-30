import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointNull

/-! # Eliminating a two-parameter family by sections of the physical critical locus

We only need differentiability on the chosen parameter set and
countable sections after imposing criticality. The underlying spatial
set can have positive surface area and its parametrization may overlap.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointFubini

open Electrostatics RaySurface RayAtlas RayAngle RayIntegral RayPanels JointCurve
open MeasureTheory Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {F : Plane → Space}
  {D : Set Plane} {S : Set Space}

theorem measurable (m : MeasurableSet D) (f : ContinuousOn F D)
    (s : MeasurableSet S) : MeasurableSet (D ∩ F ⁻¹' S) := by
  classical
  have g : Measurable (D.piecewise F (fun _ => 0)) :=
    f.measurable_piecewise continuousOn_const m
  convert m.inter (g s) using 1
  ext x
  by_cases h : x ∈ D <;> simp [h]

theorem diff {a : Plane} (h : F a ∈ Domain p q) (f : DifferentiableAt ℝ F a) :
    DifferentiableAt ℝ (bearing p q ∘ F) a := by
  have T := (analyticAt_field h.1.1 q).differentiableAt.comp a f
  have c (i) : DifferentiableAt ℝ (fun z => field p q (F z) i) a :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).differentiableAt.comp a T
  have nz : (fun z => field p q (F z) 0) a ≠ 0 := h.2.ne'
  have r (i : Fin 3) :
      DifferentiableAt ℝ (fun z => field p q (F z) i / field p q (F z) 0) a :=
    by simpa only [div_eq_mul_inv] using! (c i).mul ((c 0).inv nz)
  exact (r 1).prodMk (r 2)

theorem sections (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (m : MeasurableSet D) (smooth : ∀ a ∈ D, DifferentiableAt ℝ F a)
    (thin : ∀ s : ℝ, {t | (s,t) ∈ D ∧ Discriminant.critical p q (F (s,t))}.Countable) :
    Absent p q (F '' D) := by
  let E := D ∩ F ⁻¹' Domain p q
  have ct : ContinuousOn F D := fun a ha => (smooth a ha).continuousAt.continuousWithinAt
  have small : volume E = 0 := by
    rw [Measure.volume_eq_prod]
    apply Measure.measure_prod_null_of_ae_null (measurable m ct (domain_measurable hp hq))
    refine Eventually.of_forall fun s => ?_
    have sub : Prod.mk s ⁻¹' E ⊆ {t | (s,t) ∈ D ∧ Discriminant.critical p q (F (s,t))} :=
      fun _ h => ⟨h.1,h.2.1⟩
    exact ((thin s).mono sub).measure_zero volume
  have der : DifferentiableOn ℝ (bearing p q ∘ F) E :=
    fun a ha => (diff ha.2 (smooth a ha.1)).differentiableWithinAt
  have low := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume der small
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp low] with a out
  rintro _ h eq ⟨b,hb,rfl⟩
  exact out ⟨b,⟨hb,h⟩,eq⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointFubini
