import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Twin

/-! # Generic paths with every strength fixed -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open MeasureTheory

variable {n : ℕ}

theorem ae_simple_one (hn : 6 ≤ n) (q : Fin n → ℝ) (hq : ∀ i, q i ≠ 0)
    (path : ℝ → Sites n) (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : Sites n ∂volume, ∀ t, Simple (fun s => (a+path s,q)) t := by
  let U := {u : Sites n × State | Clean (u.1 + path u.2.1) q ∧
    Critical (u.1 + path u.2.1,q) u.2.2.1 u.2.2.2}
  have single := Parametric.ae_regular_joint (F := family path q) (U := U) volume
    (fun u hu => family_smooth sm u hu.2.root.1) (fun _ hu _ => family_rank sm hu.1 hu.2)
  let V := {u : Sites n × Twin | Clean (u.1 + path u.2.1) q ∧
    u.2.2.1.1 ≠ u.2.2.2.1 ∧
    Critical (u.1 + path u.2.1,q) u.2.2.1.1 u.2.2.1.2 ∧
    Critical (u.1 + path u.2.1,q) u.2.2.2.1 u.2.2.2.2 ∧
    Fold (travel path q u.1) u.2.1 u.2.2.1.1 u.2.2.1.2 ∧
    Fold (travel path q u.1) u.2.1 u.2.2.2.1 u.2.2.2.2}
  have dim : Module.finrank ℝ Twin < Module.finrank ℝ (State × State) := by
    norm_num [Twin,State,Space,Module.finrank_prod]
  have double := Parametric.ae_avoid (F := pair path q) (U := V) volume dim
    (fun u hu => pair_smooth sm u hu.2.2.1.root.1 hu.2.2.2.1.root.1)
    (fun _ hu _ => pair_rank sm hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2)
  filter_upwards [ae_clean hn hq sm,single,double] with a clean fold avoid
  intro t
  have reg (x v : Space) (h : Critical (a+path t,q) x v) : Fold (travel path q a) t x v :=
    fold (t,x,v) ⟨clean t,h⟩ h.zero
  refine ⟨reg,fun x v y w hx hy => ?_⟩
  by_contra ne
  exact avoid (t,(x,v),y,w) ⟨clean t,ne,hx,hy,reg x v hx,reg y w hy⟩ (Prod.ext hx.zero hy.zero)

/-- For at least six active sites, almost every fixed translation of the
position path has only simple events. The charge vector is unchanged.
There is no sign, total mass or affine span restriction. -/
theorem ae_simple (hn : 6 ≤ n) (q : Fin n → ℝ) (hq : ∀ i, q i ≠ 0)
    (path : ℝ → Fin n → Space) (smooth : ContDiff ℝ 2 path) :
    ∀ᵐ a : Fin n → Space ∂volume, ∀ t, Simple (fun s => (a+path s,q)) t :=
  ae_simple_one hn q hq path (smooth.of_le (by norm_num))

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
