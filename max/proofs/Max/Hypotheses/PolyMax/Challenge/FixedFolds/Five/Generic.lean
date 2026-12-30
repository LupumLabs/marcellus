import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five.Transversality

/-! # Two genericity tests along a fixed-strength path -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open MeasureTheory

variable {n : ℕ} (q : Fin n → ℝ) {path : ℝ → Sites n}

theorem ae_first (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : Sites n ∂volume, ∀ t, First (a+path t) q →
      ∀ x v, Critical (a+path t,q) x v → Fold (travel path q a) t x v := by
  let U := {u : Sites n × State | First (u.1 + path u.2.1) q ∧
    Critical (u.1 + path u.2.1,q) u.2.2.1 u.2.2.2}
  have single := Parametric.ae_regular_joint (F := FixedFolds.family path q) (U := U) volume
    (fun u hu => FixedFolds.family_smooth sm u hu.2.root.1)
    (fun _ hu _ => First.onto sm hu.1 hu.2)
  filter_upwards [single] with a fold
  exact fun t h x v root => fold (t,x,v) ⟨h,root⟩ root.zero

theorem ae_both (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : Sites n ∂volume, ∀ t, First (a+path t) q → Second (a+path t) q →
      Simple (fun s => (a+path s,q)) t := by
  let V := {u : Sites n × Twin | Second (u.1 + path u.2.1) q ∧
    u.2.2.1.1 ≠ u.2.2.2.1 ∧
    Critical (u.1 + path u.2.1,q) u.2.2.1.1 u.2.2.1.2 ∧
    Critical (u.1 + path u.2.1,q) u.2.2.2.1 u.2.2.2.2 ∧
    Fold (travel path q u.1) u.2.1 u.2.2.1.1 u.2.2.1.2 ∧
    Fold (travel path q u.1) u.2.1 u.2.2.2.1 u.2.2.2.2}
  have dim : Module.finrank ℝ Twin < Module.finrank ℝ (State × State) := by
    norm_num [Twin,State,Space,Module.finrank_prod]
  have double := Parametric.ae_avoid (F := FixedFolds.pair path q) (U := V) volume dim
    (fun u hu => FixedFolds.pair_smooth sm u hu.2.2.1.root.1 hu.2.2.2.1.root.1)
    (fun _ hu _ => Second.onto sm hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2)
  filter_upwards [ae_first q sm,double] with a fold avoid
  intro t h₁ h₂
  have reg := fold t h₁
  refine ⟨reg,fun x v y w hx hy => ?_⟩
  by_contra ne
  exact avoid (t,(x,v),y,w) ⟨h₂,ne,hx,hy,reg x v hx,reg y w hy⟩ (Prod.ext hx.zero hy.zero)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five
