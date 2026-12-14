import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! The stationary complete-cap scalar comparison.

The moving-domain relative-work identity, trace/Korn estimate and admitted exact
geometry are separate analytic premises. Their stationary consequence for the
squared radius `e = y²` is `e' ≤ (3/2) c e^(1/3)`. Positive regularization proves
the comparison even when the initial radius, or an interior radius, is zero.
-/

namespace Navier.Semantics.TractionCap

open Set

set_option autoImplicit false

noncomputable section

/-- The integrated forcing law needs no division by the physical radius. -/
theorem stationary_power_bound {e e' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc : 0 ≤ c)
    (continuous : ContinuousOn e (Icc a b))
    (nonnegative : ∀ t ∈ Icc a b, 0 ≤ e t)
    (derivative : ∀ t ∈ Ioo a b, HasDerivAt e (e' t) t)
    (forcing : ∀ t ∈ Ioo a b,
      e' t ≤ (3 / 2 : ℝ) * c * (e t) ^ (1 / 3 : ℝ)) :
    (e b) ^ (2 / 3 : ℝ) ≤ (e a) ^ (2 / 3 : ℝ) + (b - a) * c := by
  have regularized : ∀ ε : ℝ, 0 < ε →
      (e b + ε) ^ (2 / 3 : ℝ) ≤
        (e a + ε) ^ (2 / 3 : ℝ) + (b - a) * c := by
    intro ε hε
    have positive : ∀ t ∈ Icc a b, 0 < e t + ε :=
      fun t ht => add_pos_of_nonneg_of_pos (nonnegative t ht) hε
    have hd : ∀ t ∈ Ioo a b,
        HasDerivAt (fun s => (e s + ε) ^ (2 / 3 : ℝ))
          ((2 / 3 : ℝ) * (e t + ε) ^ (-1 / 3 : ℝ) * e' t) t := by
      intro t ht
      convert ((derivative t ht).add_const ε).rpow_const
        (Or.inl (ne_of_gt (positive t (Ioo_subset_Icc_self ht)))) using 1
      norm_num
      ring
    have derivative_bound : ∀ t ∈ Ioo a b,
        (2 / 3 : ℝ) * (e t + ε) ^ (-1 / 3 : ℝ) * e' t ≤ c := by
      intro t ht
      have hpos := positive t (Ioo_subset_Icc_self ht)
      have hp : 0 ≤ (2 / 3 : ℝ) * (e t + ε) ^ (-1 / 3 : ℝ) := by positivity
      have upper := mul_le_mul_of_nonneg_left (forcing t ht) hp
      have mono := Real.rpow_le_rpow (nonnegative t (Ioo_subset_Icc_self ht))
        (show e t ≤ e t + ε by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have product : (e t + ε) ^ (-1 / 3 : ℝ) * (e t + ε) ^ (1 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hpos]
        norm_num
      calc
        (2 / 3 : ℝ) * (e t + ε) ^ (-1 / 3 : ℝ) * e' t
            ≤ (2 / 3 : ℝ) * (e t + ε) ^ (-1 / 3 : ℝ) *
                ((3 / 2 : ℝ) * c * (e t) ^ (1 / 3 : ℝ)) := upper
        _ ≤ (2 / 3 : ℝ) * (e t + ε) ^ (-1 / 3 : ℝ) *
                ((3 / 2 : ℝ) * c * (e t + ε) ^ (1 / 3 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left mono (by positivity)) hp
        _ = c * ((e t + ε) ^ (-1 / 3 : ℝ) * (e t + ε) ^ (1 / 3 : ℝ)) := by ring
        _ = c := by rw [product, mul_one]
    have hcont : ContinuousOn (fun t => (e t + ε) ^ (2 / 3 : ℝ)) (Icc a b) :=
      (continuous.add continuousOn_const).rpow_const (by intro t ht; exact Or.inl (ne_of_gt (positive t ht)))
    have comparison := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont
      (by
        intro t ht
        rw [interior_Icc] at ht
        exact (hd t ht).differentiableAt.differentiableWithinAt)
      (by
        intro t ht
        rw [interior_Icc] at ht
        rw [(hd t ht).deriv]
        exact derivative_bound t ht)
      a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
    linarith
  have leftContinuous : ContinuousWithinAt
      (fun ε : ℝ => (e b + ε) ^ (2 / 3 : ℝ)) (Ioi 0) 0 := by
    exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).comp
      (continuous_const.add continuous_id)).continuousAt.continuousWithinAt
  have rightContinuous : ContinuousWithinAt
      (fun ε : ℝ => (e a + ε) ^ (2 / 3 : ℝ) + (b - a) * c) (Ioi 0) 0 := by
    exact (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).comp
      (continuous_const.add continuous_id)).add continuous_const).continuousAt.continuousWithinAt
  simpa using leftContinuous.closure_le (by simp) rightContinuous regularized

/-- Cubing the integrated comparison gives the polynomial interface for `e=y²`. -/
theorem stationary_square_bound {e e' : ℝ → ℝ} {a b c q : ℝ}
    (hab : a ≤ b) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (continuous : ContinuousOn e (Icc a b))
    (nonnegative : ∀ t ∈ Icc a b, 0 ≤ e t)
    (derivative : ∀ t ∈ Ioo a b, HasDerivAt e (e' t) t)
    (forcing : ∀ t ∈ Ioo a b,
      e' t ≤ (3 / 2 : ℝ) * c * (e t) ^ (1 / 3 : ℝ))
    (initial : (e a) ^ 2 ≤ q ^ 3) :
    (e b) ^ 2 ≤ (q + (b - a) * c) ^ 3 := by
  have base_nonneg := nonnegative a (left_mem_Icc.mpr hab)
  have final_nonneg := nonnegative b (right_mem_Icc.mpr hab)
  have cube : ∀ x : ℝ, 0 ≤ x → (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
    intro x hx
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have initial_power : (e a) ^ (2 / 3 : ℝ) ≤ q := by
    apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (e a) ^ (2 / 3 : ℝ)) hq
      (by decide : (3 : ℕ) ≠ 0)).mp
    rwa [cube (e a) base_nonneg]
  have bound := stationary_power_bound hab hc continuous nonnegative derivative forcing
  have endpoint : (e b) ^ (2 / 3 : ℝ) ≤ q + (b - a) * c := by linarith
  have cubed := pow_le_pow_left₀ (by positivity : 0 ≤ (e b) ^ (2 / 3 : ℝ)) endpoint 3
  rwa [cube (e b) final_nonneg] at cubed

end

end Navier.Semantics.TractionCap

/-- info: 'Navier.Semantics.TractionCap.stationary_power_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCap.stationary_power_bound

/-- info: 'Navier.Semantics.TractionCap.stationary_square_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCap.stationary_square_bound
