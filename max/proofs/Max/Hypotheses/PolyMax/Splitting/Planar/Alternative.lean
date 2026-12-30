import Max.Hypotheses.PolyMax.Splitting.Planar.Critical
import Max.Hypotheses.PolyMax.Splitting.Planar.Hit
import Max.Hypotheses.PolyMax.Splitting.Leading
import Max.Hypotheses.PolyMax.Splitting.Singular

/-! # A regular hit or a transverse power section

An oblique zero gives a power section except on a line of targets.
A normal zero with no oblique zero gives a regular hit in the plane.
Without any directional zero we use regular values in ambient space.
-/

namespace Max.Hypotheses.PolyMax.PlaneTarget

open Electrostatics Filter Topology MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x n : Space} {k : ℕ} {E : Submodule ℝ Space}

private theorem oblique (a : Principal f x H k) {v : Space} (not_normal : v ∉ Eᗮ)
    (zero : H v = 0) : ∀ᵐ b : E, Nonempty (PowerSection H b) := by
  have hv : v ≠ 0 := by rintro rfl; exact not_normal (Submodule.zero_mem _)
  have nonzero : ∃ᶠ y in 𝓝 v, H y ≠ 0 := by
    by_contra! hz
    have ha : AnalyticOnNhd ℝ H Set.univ := fun y _ => a.analytic y
    obtain ⟨y,hy⟩ := a.nontrivial
    exact hy (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ v) hz (Set.mem_univ y))
  obtain ⟨K,l,h⟩ := exists_principal (a.analytic v) zero nonzero
    (Eventually.of_forall a.symm) (Eventually.of_forall a.trace)
  let L := (innerSL ℝ v).toLinearMap.comp E.subtype
  have proper : L.ker ≠ ⊤ := by
    intro eq
    refine not_normal ((E.mem_orthogonal' v).mpr fun u hu => ?_)
    have mem : (⟨u,hu⟩ : E) ∈ L.ker := by rw [eq]; exact Submodule.mem_top
    exact LinearMap.mem_ker.mp mem
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (Measure.addHaar_submodule volume L.ker proper)] with b hb
  refine singular_section a hv h ?_
  rw [real_inner_comm]
  exact fun eq => hb (LinearMap.mem_ker.mpr eq)

private theorem nowhere (a : Principal f x H k) (dim : Module.finrank ℝ E = 2)
    (plane : E = (ℝ ∙ n)ᗮ) (hn : H n ≠ 0) (nz : ∀ v, v ≠ 0 → H v ≠ 0) :
    ∀ᵐ b : E, b ≠ 0 → Nonempty (PowerSection H b) := by
  have good := regular a plane dim hn
  filter_upwards [good,ae_neg good] with b pos neg hb
  obtain ⟨v,hv,hit⟩ := normalized_hit a nz
    (show (b : Space) ≠ 0 from fun h => hb (Subtype.ext h))
  rcases hit with eq | eq
  · exact regular_section a hv one_ne_zero (by simpa using eq) (pos v eq)
  · exact regular_section a hv (neg_ne_zero.mpr one_ne_zero) (by simpa using eq) (neg v eq)

end
end Max.Hypotheses.PolyMax.PlaneTarget

namespace Max.Hypotheses.PolyMax

open MeasureTheory PlaneTarget

set_option autoImplicit false

/-- For any invariant plane of a principal field, almost every target
there admits either an ambient transverse section or a regular planar hit. -/
theorem Principal.ae_plane {f H : Space → Space} {x : Space} {k : ℕ} {E : Submodule ℝ Space}
    (a : Principal f x H k) (dim : Module.finrank ℝ E = 2)
    (horizontal : ∀ y : E, H y ∈ E) :
    ∀ᵐ b : E, b ≠ 0 ∧ (Nonempty (PowerSection H b) ∨ PlanarHit E H b) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have ne := volume.ae_ne (0 : E)
  by_cases h : ∃ v, v ∉ Eᗮ ∧ H v = 0
  · obtain ⟨v,hv,zero⟩ := h
    filter_upwards [ne,oblique a hv zero] with b hb hit
    exact ⟨hb,.inl hit⟩
  obtain ⟨n,unit,plane⟩ := normal E (by rw [dim]; simp [Space])
  have axis (u) (zero : H u = 0) : u ∈ Eᗮ :=
    by_contra fun out => h ⟨u,out,zero⟩
  by_cases hn : H n = 0
  · have nz (u : E) (hu : (u : Space) ≠ 0) : H u ≠ 0 := fun eq =>
      inner_self_ne_zero.mpr hu (Submodule.inner_right_of_mem_orthogonal u.property (axis _ eq))
    filter_upwards [ne,polar a dim horizontal plane unit hn nz] with b hb hit
    exact ⟨hb,.inr (hit hb)⟩
  · have nz (v) (hv : v ≠ 0) : H v ≠ 0 := by
      intro zero
      have hz := axis v zero
      rw [plane,Submodule.orthogonal_orthogonal] at hz
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [a.hom] at zero
      exact smul_ne_zero (pow_ne_zero k (show t ≠ 0 by rintro rfl; simp at hv)) hn zero
    filter_upwards [ne,nowhere a dim plane hn nz] with b hb hit
    exact ⟨hb,.inl (hit hb)⟩

end Max.Hypotheses.PolyMax
