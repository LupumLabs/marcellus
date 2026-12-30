import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Flat
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Avoid

/-! # No annihilator on a path avoiding the two incidence loci -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open MeasureTheory

variable {n : ℕ} {p : Sites n} {q : Fin n → ℝ} {x y a b v w : Space}

structure Clean (p : Sites n) (q : Fin n → ℝ) : Prop where
  some_site : Nonempty (Fin n)
  active : ∀ i, q i ≠ 0
  first : ∀ z, ¬ Hit p q one z
  second : ∀ z, ¬ Hit p q two z

theorem ae_clean (hn : 6 ≤ n) (hq : ∀ i, q i ≠ 0) {path : ℝ → Sites n}
    (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : Sites n ∂volume, ∀ t, Clean (a+path t) q := by
  filter_upwards [ae_no_hit hn hq sm one,ae_no_hit hn hq sm two] with a h₁ h₂
  exact fun t => ⟨⟨⟨0,by omega⟩⟩,hq,h₁ t,h₂ t⟩

theorem Clean.single (clean : Clean p q) (crit : Critical (p,q) x v)
    (flat : Flat (fun u : Sites n => ⟪field u q x,a⟫ + ⟪jacobian u q x v,b⟫) p) :
    a = 0 ∧ b = 0 := by
  by_contra h
  have ne : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp h
  have zero := one_zero clean.active crit.root.1 flat
  exact clean.first (x,v,a,b) ⟨crit.root,crit.unit,zero,fun i =>
    one_smooth (crit.root.1 i) _ _ _,fun i => one_rank (crit.root.1 i) crit.ne ne (zero i)⟩

private theorem scale (X v : Space) (c : ℝ) : tidal (c • v) X = c • tidal v X := by
  rw [tidal_eq,tidal_eq,real_inner_smul_right]
  module

theorem Clean.pair (clean : Clean p q) (left : Critical (p,q) x v)
    (right : Critical (p,q) y w) (ne : x ≠ y) {c d : ℝ}
    (flat : Flat (fun u : Sites n => ⟪field u q x,c • v⟫ - ⟪field u q y,d • w⟫) p) :
    c = 0 ∧ d = 0 := by
  have eq := match_of_flat clean.active left.root.1 right.root.1 flat
  obtain ⟨i⟩ := clean.some_site
  by_cases hc : c = 0
  · have e := eq i
    rw [scale,scale,hc,zero_smul] at e
    exact ⟨hc,(smul_eq_zero.mp e.symm).resolve_right
      (action_ne (sub_ne_zero.mpr (right.root.1 i)) right.ne)⟩
  let b := c⁻¹ • d • w
  have zero (i) : two (x,v,y,b) (p i) = 0 := by
    change tidal v (x-p i) - tidal b (y-p i) = 0
    unfold b
    rw [scale,← eq i,scale,inv_smul_smul₀ hc,sub_self]
  exact (clean.second (x,v,y,b) ⟨left.root,left.unit,zero,fun i =>
    two_smooth (left.root.1 i) (right.root.1 i) _ _,fun i =>
      two_rank (left.root.1 i) (right.root.1 i) ne left.ne (zero i)⟩).elim

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
