import Max.Hypotheses.PolyMax.Challenge.Folds.Pair
import Max.Hypotheses.PolyMax.Parametric.Submersion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # A generic translation of a path has only simple singular events

The seven normalized kernel equations are square in time, position and
kernel vector. Two copies have fourteen equations and only thirteen
variables because they share time. The second transversality application
can be restricted to pairs already satisfying the first one.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path MeasureTheory

variable {n : ℕ}

theorem volume_haar (n : ℕ) : (volume : Measure (P n)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin n → Space)) (volume : Measure (Fin n → ℝ))

theorem ae_simple_one (path : ℝ → P n) (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : P n ∂volume, ∀ t, Good (a+path t) → Simple (fun s => a + path s) t := by
  letI := volume_haar n
  let U := {u : P n × State | Good (u.1 + path u.2.1) ∧
    Critical (u.1 + path u.2.1) u.2.2.1 u.2.2.2}
  have one := Parametric.ae_regular_joint (F := family path) (U := U) volume
    (fun u hu => family_smooth sm u hu.2.root.1) (fun _ hu _ => family_rank sm hu.1 hu.2)
  let V := {u : P n × Twin | Good (u.1 + path u.2.1) ∧
    u.2.2.1.1 ≠ u.2.2.2.1 ∧
    Critical (u.1 + path u.2.1) u.2.2.1.1 u.2.2.1.2 ∧
    Critical (u.1 + path u.2.1) u.2.2.2.1 u.2.2.2.2 ∧
    Fold (shift path u.1) u.2.1 u.2.2.1.1 u.2.2.1.2 ∧
    Fold (shift path u.1) u.2.1 u.2.2.2.1 u.2.2.2.2}
  have dim : Module.finrank ℝ Twin < Module.finrank ℝ (State × State) := by
    norm_num [Twin,State,Space,Module.finrank_prod]
  have two := Parametric.ae_avoid (F := pair path) (U := V) volume dim
    (fun u hu => pair_smooth sm u hu.2.2.1.root.1 hu.2.2.2.1.root.1)
    (fun _ hu _ => pair_rank sm hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2)
  filter_upwards [one,two] with a fold avoid
  intro t good
  have reg (x v : Space) (h : Critical (a+path t) x v) : Fold (shift path a) t x v :=
    fold (t,x,v) ⟨good,h⟩ h.zero
  refine ⟨reg,fun x v y w hx hy => ?_⟩
  by_contra ne
  exact avoid (t,(x,v),y,w) ⟨good,ne,hx,hy,reg x v hx,reg y w hy⟩
    (Prod.ext hx.zero hy.zero)

theorem ae_simple (path : ℝ → P n) (sm : ContDiff ℝ 2 path) :
    ∀ᵐ a : P n ∂volume, ∀ t, Good (a+path t) → Simple (fun s => a + path s) t :=
  ae_simple_one path (sm.of_le (by norm_num))

end
end Max.Hypotheses.PolyMax.Challenge.Folds
