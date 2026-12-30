import Max.Hypotheses.Electrostatics.ExteriorStability
import Mathlib.Analysis.Normed.Module.Connected
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar.Special

/-! # The number of planar magnetic nulls -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Set ExteriorStability

variable {V : Submodule ℝ Space} {e v w : V}

private theorem local_count (dim : Module.finrank ℝ V ≤ 2) (ne : e ≠ 0) (nv : v ≠ 0)
    (nw : w ∈ ({0,v} : Set V)ᶜ) :
    (locus e v w).Finite ∧ ∀ᶠ u in 𝓝 w, (locus e v u).ncard = (locus e v w).ncard := by
  obtain ⟨K,ck,away,bound⟩ := compact ne nv nw
  have eq (u) (b : locus e v u ⊆ interior K) : zeros K (difference e v u) = locus e v u := by
    ext X
    exact ⟨fun h => ⟨(away X h.1).1,(away X h.1).2,zero.mp h.2⟩,
      fun h => ⟨interior_subset (b h),zero.mpr h.2.2⟩⟩
  have base := eq w bound.self_of_nhds
  obtain ⟨fin,ev⟩ := exact_count (F := difference e v) (p := w) ck
    (fun X h => (smooth v w (away X h).1 (away X h).2).continuousAt)
    (by rw [base]; exact fun _ h => bound.self_of_nhds h)
    (fun X h => smooth v w (away X h.1).1 (away X h.1).2)
    (fun _ h => regular_at dim ne nv (base ▸ h))
  refine ⟨base ▸ fin,?_⟩
  filter_upwards [ev,bound] with u hu bu
  rw [← eq u bu,← base]
  exact hu.2.1

/-- The equality of two nonzero planar dipole fields has one solution
for identical dipole vectors and exactly two otherwise. -/
theorem count (dim : Module.finrank ℝ V = 2) (ne : e ≠ 0) (nv : v ≠ 0) (nw : w ≠ 0) :
    (locus e v w).Finite ∧ (locus e v w).ncard = if w = v then 1 else 2 := by
  by_cases eq : w = v
  · subst w
    simp [same dim.le ne nv]
  have reg : w ∈ ({0,v} : Set V)ᶜ := by simp [nw,eq]
  have other : (8:ℝ) • v ∈ ({0,v} : Set V)ᶜ := by
    have diff : (8:ℝ) • v ≠ v := by
      intro h
      have z : (7:ℝ) • v = 0 := by linear_combination (norm := module) h
      exact smul_ne_zero (by norm_num) nv z
    simp [diff,nv]
  have rank : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank,dim]
    norm_num
  have conn := (((finite_singleton v).insert 0).countable.isConnected_compl_of_one_lt_rank rank).2
  have c : ContinuousOn (fun z => (locus e v z).ncard) ({0,v} : Set V)ᶜ := by
    intro z h
    exact ((continuousAt_const (y := (locus e v z).ncard)).congr_of_eventuallyEq
      (local_count dim.le ne nv h).2).continuousWithinAt
  have diff : -e ≠ (1/3:ℝ) • e := by
    intro h
    have z : (-4/3:ℝ) • e = 0 := by linear_combination (norm := module) h
    exact smul_ne_zero (by norm_num) ne z
  refine ⟨(local_count dim.le ne nv reg).1,?_⟩
  exact (conn.constant c reg other).trans (by rw [special dim.le ne nv,ncard_pair diff,if_neg eq])

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar
