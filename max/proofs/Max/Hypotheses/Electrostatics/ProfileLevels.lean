import Max.Hypotheses.Electrostatics.FourCapsProfile
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # Strictly intermediate levels on the two-sphere

A countable level cannot separate two points on opposite sides of it.
Project from a point on the level and apply the intermediate value theorem
in the complement of its planar image. With finitely many local extrema,
this characterizes all infinite levels by an open interval.
-/

namespace Max.Hypotheses.Electrostatics.ProfileLevels

open FourCaps (Point)
open Metric

set_option autoImplicit false
noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

local instance : Fact (Module.finrank ℝ Point = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private def chart (c : sphere (0 : Point) 1) (u : Plane) : Point :=
  (stereographic' 2 c).symm u

private theorem chart_injective (c : sphere (0 : Point) 1) : Function.Injective (chart c) := by
  intro x y eq
  exact (stereographic' 2 c).symm.injOn (by simp) (by simp) (Subtype.ext eq)

private theorem chart_continuous (c : sphere (0 : Point) 1) : Continuous (chart c) := by
  have h := (stereographic' 2 c).continuousOn_symm
  rw [stereographic'_target, continuousOn_univ] at h
  exact continuous_subtype_val.comp h

private theorem chart_hits {c : sphere (0 : Point) 1} {x : Point}
    (hx : x ∈ sphere 0 1) (ne : x ≠ c.val) : ∃ u, chart c u = x := by
  refine ⟨stereographic' 2 c ⟨x, hx⟩, ?_⟩
  have h : (⟨x, hx⟩ : sphere (0 : Point) 1) ∈ (stereographic' 2 c).source := by
    rw [stereographic'_source]
    exact fun e => ne (congrArg Subtype.val e)
  exact congrArg Subtype.val ((stereographic' 2 c).left_inv h)

variable {F : Point → ℝ} {t : ℝ}

/-- No smoothness, critical-point control or regularity of the level is required. -/
theorem uncountable (hf : ContinuousOn F (sphere 0 1)) {a b : Point}
    (ha : a ∈ sphere 0 1) (hb : b ∈ sphere 0 1) (lo : F a < t) (hi : t < F b) :
    ¬ Set.Countable {x | x ∈ sphere 0 1 ∧ F x = t} := by
  intro small
  have dim : 1 < Module.rank ℝ Point :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; decide)
  obtain ⟨c, hc, eq⟩ := (isPreconnected_sphere dim 0 1).intermediate_value ha hb hf
    (show t ∈ Set.Icc _ _ from ⟨lo.le, hi.le⟩)
  let v : sphere (0 : Point) 1 := ⟨c, hc⟩
  obtain ⟨u, hu⟩ := chart_hits (c := v) ha (fun e => lo.ne ((congrArg F e).trans eq))
  obtain ⟨w, hw⟩ := chart_hits (c := v) hb (fun e => hi.ne' ((congrArg F e).trans eq))
  have count : Set.Countable {z | F (chart v z) = t} := by
    apply (small.preimage (chart_injective v)).mono
    intro z hz
    exact ⟨((stereographic' 2 v).symm z).property, hz⟩
  have dim' : 1 < Module.rank ℝ Plane :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; decide)
  have conn := (count.isConnected_compl_of_one_lt_rank dim').isPreconnected
  have cont := hf.comp_continuous (chart_continuous v)
    (fun z => ((stereographic' 2 v).symm z).property)
  rw [← hu] at lo
  rw [← hw] at hi
  obtain ⟨_, avoid, hit⟩ := conn.intermediate_value (a := u) (b := w) lo.ne hi.ne' cont.continuousOn
    (show t ∈ Set.Icc _ _ from ⟨lo.le, hi.le⟩)
  exact avoid hit

/-- An endpoint fiber consists of local extrema. The converse direction
uses only continuity and the two strict inequalities. -/
theorem infinite_iff (hf : ContinuousOn F (sphere 0 1))
    (fin : Set.Finite {x | x ∈ sphere 0 1 ∧ IsLocalExtrOn F (sphere 0 1) x})
    {a b : Point} (ha : a ∈ sphere 0 1) (hb : b ∈ sphere 0 1)
    (hmin : IsMinOn F (sphere 0 1) a) (hmax : IsMaxOn F (sphere 0 1) b) :
    Set.Infinite {x | x ∈ sphere 0 1 ∧ F x = t} ↔ F a < t ∧ t < F b := by
  constructor
  · intro inf
    obtain ⟨x, ⟨hx, eq⟩, outside⟩ := inf.exists_notMem_finite fin
    rw [← eq]
    refine ⟨(hmin hx).lt_of_ne fun e => outside ⟨hx, Or.inl ?_⟩,
      (hmax hx).lt_of_ne fun e => outside ⟨hx, Or.inr ?_⟩⟩
    · exact IsMinOn.localize (fun _ hy => e.ge.trans (hmin hy))
    · exact IsMaxOn.localize (fun _ hy => (hmax hy).trans e.ge)
  · rintro ⟨lo, hi⟩ small
    exact uncountable hf ha hb lo hi small.countable

/-- Compactness supplies attained endpoints, and finiteness of the local
extrema forces the interval to have positive length. -/
theorem exists_interval (hf : ContinuousOn F (sphere 0 1))
    (fin : Set.Finite {x | x ∈ sphere 0 1 ∧ IsLocalExtrOn F (sphere 0 1) x}) :
    ∃ a ∈ sphere (0 : Point) 1, ∃ b ∈ sphere (0 : Point) 1,
      IsMinOn F (sphere 0 1) a ∧ IsMaxOn F (sphere 0 1) b ∧ F a < F b ∧
      ∀ t, Set.Infinite {x | x ∈ sphere 0 1 ∧ F x = t} ↔ F a < t ∧ t < F b := by
  have ne : (sphere (0 : Point) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨a, ha, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn ne hf
  obtain ⟨b, hb, hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn ne hf
  have iff (t : ℝ) := infinite_iff (t := t) hf fin ha hb hmin hmax
  refine ⟨a, ha, b, hb, hmin, hmax, ?_, iff⟩
  by_contra! le
  let v : sphere (0 : Point) 1 := ⟨a, ha⟩
  have inf : Set.Infinite {x | x ∈ sphere 0 1 ∧ F x = F a} := by
    apply (Set.infinite_range_of_injective (chart_injective v)).mono
    rintro _ ⟨z, rfl⟩
    have hz : chart v z ∈ sphere 0 1 := ((stereographic' 2 v).symm z).property
    exact ⟨hz, ((hmax hz).trans le).antisymm (hmin hz)⟩
  exact (lt_irrefl _ ((iff _).mp inf).1)

end
end Max.Hypotheses.Electrostatics.ProfileLevels
