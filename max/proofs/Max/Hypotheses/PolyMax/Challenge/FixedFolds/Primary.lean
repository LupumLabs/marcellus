import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Primary.Rank

/-! # Single critical events with fixed strengths at any number of sites

At two distinct active sites, six position variables already give
independent variations of the joint field and Jacobian. This excludes a
zero Jacobian on a generic path. A singular Jacobian then has a single
kernel direction. Repetition of that direction in the conormal equations
would force the two sites to coincide by an injective angular map.

The conclusion concerns each singular equilibrium separately. It leaves
open whether two distinct singular equilibria can occur simultaneously.
-/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open MeasureTheory

variable {n : ℕ}

/-- The first condition of `Folds.Simple` without a size threshold beyond
the presence of two distinct sites. No mass or span assumption is needed. -/
theorem ae_fold (q : Fin n → ℝ) (hq : ∀ i, q i ≠ 0)
    (path : ℝ → Fin n → Space) (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : Fin n → Space ∂volume, ∀ t, (∃ i j, (a+path t) i ≠ (a+path t) j) →
      ∀ x v, Critical (a+path t,q) x v → Fold (fun s => (a+path s,q)) t x v := by
  let U := {u : Sites n × State |
    (∃ i j, (u.1+path u.2.1) i ≠ (u.1+path u.2.1) j) ∧
    Critical (u.1+path u.2.1,q) u.2.2.1 u.2.2.2 ∧
    jacobian (u.1+path u.2.1) q u.2.2.1 ≠ 0}
  have generic := Parametric.ae_regular_joint (F := FixedFolds.family path q) (U := U) volume
    (fun u hu => FixedFolds.family_smooth sm u hu.2.1.root.1)
    (fun _ hu _ => Primary.rank sm hq hu.1 hu.2.1 hu.2.2)
  filter_upwards [Primary.ae_nonzero q hq sm,generic] with a nz reg
  exact fun t ne x v h => reg (t,x,v) ⟨ne,h,nz t ne x h.root⟩ h.zero

/-- A conormal separation criterion for the remaining simultaneous events. -/
theorem ae_simple_of_second (q : Fin n → ℝ) (hq : ∀ i, q i ≠ 0)
    (path : ℝ → Fin n → Space) (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : Fin n → Space ∂volume, ∀ t, (∃ i j, (a+path t) i ≠ (a+path t) j) →
      Five.Second (a+path t) q → Simple (fun s => (a+path s,q)) t := by
  let V := {u : Sites n × Twin | Five.Second (u.1+path u.2.1) q ∧
    u.2.2.1.1 ≠ u.2.2.2.1 ∧
    Critical (u.1+path u.2.1,q) u.2.2.1.1 u.2.2.1.2 ∧
    Critical (u.1+path u.2.1,q) u.2.2.2.1 u.2.2.2.2 ∧
    Fold (travel path q u.1) u.2.1 u.2.2.1.1 u.2.2.1.2 ∧
    Fold (travel path q u.1) u.2.1 u.2.2.2.1 u.2.2.2.2}
  have dim : Module.finrank ℝ Twin < Module.finrank ℝ (State × State) := by
    norm_num [Twin,State,Space,Module.finrank_prod]
  have avoid := Parametric.ae_avoid (F := FixedFolds.pair path q) (U := V) volume dim
    (fun u hu => FixedFolds.pair_smooth sm u hu.2.2.1.root.1 hu.2.2.2.1.root.1)
    (fun _ hu _ => Five.Second.onto sm hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2)
  filter_upwards [ae_fold q hq path sm,avoid] with a fold no
  intro t pair second
  have reg := fold t pair
  refine ⟨reg,fun x v y w hx hy => ?_⟩
  by_contra ne
  exact no (t,(x,v),y,w) ⟨second,ne,hx,hy,reg x v hx,reg y w hy⟩
    (Prod.ext hx.zero hy.zero)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
