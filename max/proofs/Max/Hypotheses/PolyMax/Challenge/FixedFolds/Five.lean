import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five.Controls
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Five.Generic

/-! # Simple events for five sites at fixed strengths

At least five sites of full affine span suffice. Two independent
responses of the force and Jacobian survive the stationary-site tests.
Use an auxiliary dipole to restore a third row at a different site.
Counting the normalization gives fourteen rows against thirteen variables.
-/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open MeasureTheory Five

variable {n : ℕ} {p : Sites n} {q : Fin n → ℝ}

private theorem first_of_avoid (span : affineSpan ℝ (Set.range p) = ⊤)
    (hq : ∀ i, q i ≠ 0) (avoid : ∀ z, ¬ Valid p q one z) : First p q := by
  intro x v crit a b flat
  by_contra h
  exact avoid _ (valid_one span crit (not_and_or.mp h) (one_zero hq crit.root.1 flat))

private theorem second_of_avoid (hn : 0 < n) (span : affineSpan ℝ (Set.range p) = ⊤)
    (hq : ∀ i, q i ≠ 0) (avoid : ∀ z, ¬ Valid p q two z) : Second p q := by
  intro x v y w left right ne c d flat
  have eq := match_of_flat hq left.root.1 right.root.1 flat
  by_cases hc : c = 0
  · let i : Fin n := ⟨0,hn⟩
    have e := eq i
    rw [Five.scale,Five.scale,hc,zero_smul] at e
    exact ⟨hc,(smul_eq_zero.mp e.symm).resolve_right
      (action_ne (sub_ne_zero.mpr (right.root.1 i)) right.ne)⟩
  refine (avoid _ (valid_two (b := c⁻¹ • d • w) span left right.root.1 ne ?_)).elim
  intro i
  change tidal v (x-p i) - tidal (c⁻¹ • d • w) (y-p i) = 0
  rw [Five.scale,← eq i,Five.scale,inv_smul_smul₀ hc,sub_self]

theorem ae_simple_span (hn : 5 ≤ n) (q : Fin n → ℝ) (hq : ∀ i, q i ≠ 0)
    (path : ℝ → Fin n → Space) (sm : ContDiff ℝ 1 path) :
    ∀ᵐ a : Fin n → Space ∂volume, ∀ t, affineSpan ℝ (Set.range (a+path t)) = ⊤ →
      Simple (fun s => (a+path s,q)) t := by
  filter_upwards [ae_both q sm,ae_no_valid hn hq sm one,ae_no_valid hn hq sm two]
    with a both first second
  exact fun t span => both t (first_of_avoid span hq (first t))
    (second_of_avoid (by omega) span hq (second t))

/-- The same good-path interface as the joint perturbation theorem. -/
theorem ae_simple_five (hn : 5 ≤ n) (q : Fin n → ℝ) (hq : ∀ i, q i ≠ 0)
    (path : ℝ → Fin n → Space) (smooth : ContDiff ℝ 2 path) :
    ∀ᵐ a : Fin n → Space ∂volume, ∀ t, Path.Good (a+path t,q) →
      Simple (fun s => (a+path s,q)) t := by
  filter_upwards [ae_simple_span hn q hq path (smooth.of_le (by norm_num))] with a h
  intro t good
  apply h
  refine good.span.resolve_right fun aff => ?_
  have aff' : AffineIndependent ℝ (a+path t) := aff
  have dim := aff'.card_le_finrank_succ
  have le := (vectorSpan ℝ (Set.range (a+path t))).finrank_le
  norm_num [Space] at dim le
  omega

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds
