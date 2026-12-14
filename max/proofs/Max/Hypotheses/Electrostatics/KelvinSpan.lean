import Max.Hypotheses.Electrostatics.InvertedSites
import Max.Hypotheses.Electrostatics.Kelvin
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Affine span after Kelvin inversion

Retaining the center preserves the affine span. Removing it loses full span
precisely for a cospherical support. In the reverse direction, reflecting
the center across the affine span of the images constructs a perpendicular
bisector whose inverse gives the original sphere.
-/

namespace Max.Hypotheses.Electrostatics.Kelvin

open EuclideanGeometry AffineSubspace

set_option autoImplicit false

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : Option ι → V}

private theorem correctedSites_span_le (p : Option ι → V) :
    affineSpan ℝ (Set.range (correctedSites p)) ≤ affineSpan ℝ (Set.range p) := by
  apply affineSpan_le.mpr
  rintro _ ⟨i, rfl⟩
  exact mapsTo_inversion_affineSubspace_of_mem (mem_affineSpan ℝ (Set.mem_range_self none))
    (mem_affineSpan ℝ (Set.mem_range_self i))

/-- The corrected support has exactly the original affine span, even when
that span is proper. -/
theorem correctedSites_span (p : Option ι → V) :
    affineSpan ℝ (Set.range (correctedSites p)) = affineSpan ℝ (Set.range p) := by
  refine le_antisymm (correctedSites_span_le p) ?_
  have h : correctedSites (correctedSites p) = p := by
    funext i
    simp only [correctedSites, Function.comp_apply, inversion_self,
      inversion_inversion _ one_ne_zero]
  simpa only [h] using correctedSites_span_le (correctedSites p)

theorem correctedSites_span_eq_top (span : affineSpan ℝ (Set.range p) = ⊤) :
    affineSpan ℝ (Set.range (correctedSites p)) = ⊤ :=
  (correctedSites_span p).trans span

/-- When the original sites span, losing full span is equivalent to losing
the inversion center from the affine span. -/
theorem sites_span_eq_top_iff (span : affineSpan ℝ (Set.range p) = ⊤) :
    affineSpan ℝ (Set.range (sites p)) = ⊤ ↔ p none ∈ affineSpan ℝ (Set.range (sites p)) := by
  constructor
  · intro h
    rw [h]
    exact mem_top ℝ V _
  · intro h
    apply top_unique
    rw [← correctedSites_span_eq_top span]
    apply affineSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | none =>
      rw [SetLike.mem_coe]
      simpa only [correctedSites, Function.comp_apply, inversion_self] using h
    | some i => exact mem_affineSpan ℝ (Set.mem_range_self (f := sites p) i)

/-- Inversion of a sphere through the center puts every surviving site on
a perpendicular bisector that excludes the center. -/
theorem sites_span_ne_top_of_center (hp : Function.Injective p) {c : V} (hc : Center p c) :
    affineSpan ℝ (Set.range (sites p)) ≠ ⊤ := by
  rcases isEmpty_or_nonempty ι with hi | hi
  · intro h
    obtain ⟨_, i, _⟩ := nonempty_of_affineSpan_eq_top ℝ V V h
    exact isEmptyElim i
  have ha := hc.away hp none
  have h : affineSpan ℝ (Set.range (sites p)) ≤ perpBisector (p none) (inversion (p none) 1 c) := by
    apply affineSpan_le.mpr
    rintro _ ⟨i, rfl⟩
    apply (inversion_mem_perpBisector_inversion_iff one_ne_zero
      (hp.ne (Option.some_ne_none i)) ha).mpr
    rw [dist_comm]
    exact hc _ _
  intro hs
  rw [hs] at h
  exact ha ((center_eq_inversion one_ne_zero).mp
    (left_mem_perpBisector.mp (h (mem_top ℝ V _))))

/-- For finite support a missing center yields a sphere through all original
sites. The ambient space need not be finite-dimensional. -/
theorem exists_center_of_notMem_sites_span [Finite ι] (hp : Function.Injective p)
    (ha : p none ∉ affineSpan ℝ (Set.range (sites p))) : ∃ c, Center p c := by
  rcases isEmpty_or_nonempty ι with hi | hi
  · exact ⟨p none, fun i j => by rw [Subsingleton.elim i j]⟩
  let s := affineSpan ℝ (Set.range (sites p))
  let y := reflection s (p none)
  let c := inversion (p none) 1 y
  have hy : y ≠ p none := (reflection_eq_self_iff _).not.mpr ha
  have hc : c ≠ p none := (inversion_eq_center one_ne_zero).not.mpr hy
  have radius (i : Option ι) : dist c (p i) = dist c (p none) := by
    cases i with
    | none => rfl
    | some i =>
      rw [dist_comm]
      apply (inversion_mem_perpBisector_inversion_iff one_ne_zero
        (hp.ne (Option.some_ne_none i)) hc).mp
      rw [show inversion (p none) 1 c = y from inversion_inversion _ one_ne_zero _,
        mem_perpBisector_iff_dist_eq]
      exact (dist_reflection_eq_of_mem s (mem_affineSpan ℝ
        (Set.mem_range_self (f := sites p) i)) (p none)).symm
  exact ⟨c, fun i j => (radius i).trans (radius j).symm⟩

theorem sites_span_ne_top_iff [Finite ι] (hp : Function.Injective p)
    (span : affineSpan ℝ (Set.range p) = ⊤) :
    affineSpan ℝ (Set.range (sites p)) ≠ ⊤ ↔ ∃ c, Center p c := by
  constructor
  · intro h
    exact exists_center_of_notMem_sites_span hp ((sites_span_eq_top_iff span).not.mp h)
  · rintro ⟨c, hc⟩
    exact sites_span_ne_top_of_center hp hc

end Max.Hypotheses.Electrostatics.Kelvin
