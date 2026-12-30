import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge
import Max.Hypotheses.PolyMax.Offplane.Split.Stable

/-! # Persistence of selected maxima with moving sites and strengths

A nondegenerate planar maximum is a regular ambient equilibrium. Use the physical
implicit branch. Its mass and fold retain their signs by joint continuity. Nonzero
mass forces its position to remain in any fixed plane containing all moving sites.
The argument works for any selected finite family, even when other equilibria are
singular, and without restrictions on total charge or on the signs of the sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableLocal

open Electrostatics Challenge Offplane Filter Topology Ridge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Positions and charges, with all labels retained. -/
abbrev Data := Split.Stable.Data

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {b : ℝ}

/-- Joint continuity of the sum of Coulomb weights off the sites. -/
theorem mass_cont (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    ContinuousAt (fun z : Data n × Space => ∑ j, weight z.1.1 z.1.2 z.2 j) ((p,q),x) :=
  Split.Stable.mass_cont q away

/-- Joint continuity of the planar fold off the sites. -/
theorem fold_cont (q : Fin n → ℝ) (away : ∀ i, x ≠ p i) :
    ContinuousAt (fun z : Data n × Space => fold z.1.1 z.1.2 z.2) ((p,q),x) :=
  Split.Stable.fold_cont q away

/-- The two strict signs of the crest test imply ambient regularity. -/
theorem regular (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (h : Maximum p q v b x) :
    Nondegenerate p q x :=
  Split.Stable.regular hv level (Split.Peak.maximum hv level h.2.1 h.1 h.2.2)

/-- Continuous continuation of a single maximum and uniqueness among all nearby
ambient equilibria. The plane restriction is needed only for the maximum claim. -/
theorem branch (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (h : Maximum p q v b x) :
    ∃ g : Data n → Space, g (p,q) = x ∧ ContinuousAt g (p,q) ∧
      (∀ᶠ d in 𝓝 (p,q), (∀ i, ⟪v, d.1 i⟫ = b) → Maximum d.1 d.2 v b (g d)) ∧
      ∀ᶠ z : Data n × Space in 𝓝 ((p,q),x),
        Equilibrium z.1.1 z.1.2 z.2 → g z.1 = z.2 := by
  have m := Split.Peak.maximum hv level h.2.1 h.1 h.2.2
  obtain ⟨g, base, cont, good, uniq⟩ := Split.Stable.branch hv level m
  refine ⟨g, base, cont, ?_, uniq⟩
  filter_upwards [good] with d hd plane
  have a := hd plane
  exact ⟨a.crit, a.plane, a.down⟩

/-- Simultaneous persistence of a finite family of distinct maxima in prescribed
open neighborhoods. The neighborhoods need not be disjoint. -/
theorem retain {J : Type*} [Finite J] {X : J → Space} {U : J → Set Space}
    (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (inj : Function.Injective X)
    (h : ∀ a, Maximum p q v b (X a)) (near : ∀ a, U a ∈ 𝓝 (X a)) :
    ∀ᶠ d in 𝓝 (p,q), (∀ i, ⟪v, d.1 i⟫ = b) →
      ∃ Y : J → Space, Function.Injective Y ∧ ∀ a, Y a ∈ U a ∧ Maximum d.1 d.2 v b (Y a) := by
  have m (a : J) := Split.Peak.maximum hv level (h a).2.1 (h a).1 (h a).2.2
  filter_upwards [Split.Stable.retain hv level inj m near] with d hd plane
  obtain ⟨Y,dist,hy⟩ := hd plane
  exact ⟨Y, dist, fun a => ⟨(hy a).1, (hy a).2.crit, (hy a).2.plane, (hy a).2.down⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeStableLocal
