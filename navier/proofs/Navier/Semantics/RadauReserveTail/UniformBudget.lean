import Navier.Semantics.RadauReserveTail
import Mathlib.Algebra.Order.Field.GeomSum

/-! Sufficient funding from the damped Radau reservation and work envelopes. -/

namespace Navier.Semantics.RadauReserveTail

set_option autoImplicit false

open scoped BigOperators

variable {X : Type*}

/-- A lower envelope on actual signed work suffices for the cumulative depletion bound. -/
theorem prefix_work_lower_bound (s : Source X ℝ) (initial : X) (M h : ℝ)
    (hh : 0 < h) (hsmall : h ≤ 1 / 64)
    (workBound : ∀ k, -(21032 * M ^ 2 * h ^ 4 * (1 - h / 2) ^ (2 * k)) ≤
      s.work (s.state initial k)) (n : ℕ) :
    -(21115 * M ^ 2 * h ^ 3) ≤ s.prefixWork initial n := by
  let q := 1 - h / 2
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hq' : q < 1 := by dsimp [q]; linarith
  have hq2 : q ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hq') (show 0 < 1 + q by positivity)]
  have hgap : 0 < 1 - q ^ 2 := sub_pos.mpr hq2
  have geometric : ∑ k ∈ Finset.range n, (q ^ 2) ^ k ≤ 1 / (1 - q ^ 2) := by
    simpa only [Nat.Ico_zero_eq_range, pow_zero] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := n) (sq_nonneg q) hq2)
  have scaled : 21032 * M ^ 2 * h ^ 4 / (1 - q ^ 2) ≤ 21115 * M ^ 2 * h ^ 3 := by
    apply (div_le_iff₀ hgap).mpr
    have coefficient : (21032 : ℝ) ≤ 21115 * (1 - h / 4) := by linarith
    calc
      21032 * M ^ 2 * h ^ 4 = (M ^ 2 * h ^ 4) * 21032 := by ring
      _ ≤ (M ^ 2 * h ^ 4) * (21115 * (1 - h / 4)) :=
        mul_le_mul_of_nonneg_left coefficient (by positivity)
      _ = _ := by dsimp [q]; ring
  have total : 21032 * M ^ 2 * h ^ 4 * (∑ k ∈ Finset.range n, (q ^ 2) ^ k) ≤
      21115 * M ^ 2 * h ^ 3 := by
    calc
      _ ≤ 21032 * M ^ 2 * h ^ 4 * (1 / (1 - q ^ 2)) :=
        mul_le_mul_of_nonneg_left geometric (by positivity)
      _ = 21032 * M ^ 2 * h ^ 4 / (1 - q ^ 2) := by rw [mul_one_div]
      _ ≤ _ := scaled
  calc
    -(21115 * M ^ 2 * h ^ 3) ≤ -(21032 * M ^ 2 * h ^ 4 *
        (∑ k ∈ Finset.range n, (q ^ 2) ^ k)) := neg_le_neg total
    _ = ∑ k ∈ Finset.range n, -(21032 * M ^ 2 * h ^ 4 * (1 - h / 2) ^ (2 * k)) := by
      simp only [q, pow_mul, Finset.mul_sum, Finset.sum_neg_distrib]
    _ ≤ s.prefixWork initial n := Finset.sum_le_sum fun k _ => workBound k

/-- The two numerical envelopes guarantee the explicit margin before any
outgoing work from the proposed window is available. -/
theorem uniform_margin (s : Source X ℝ) (initial : X) (M h : ℝ)
    (hh : 0 < h) (hsmall : h ≤ 1 / 1024)
    (reserveBound : ∀ n, s.reserve (s.state initial n) ≤
      M ^ 2 * h * (1 + (171 / 8 + 4 * 2831) * h ^ 3 + 2 * 2831 ^ 2 * h ^ 6))
    (workBound : ∀ k, -(21032 * M ^ 2 * h ^ 4 * (1 - h / 2) ^ (2 * k)) ≤
      s.work (s.state initial k)) (n : ℕ) :
    M ^ 2 * h / 250 ≤ s.balance initial (41 * M ^ 2 * h / 40) n -
      s.reserve (s.state initial n) := by
  have h2 : h ^ 2 ≤ (1 / 1024) ^ 2 := pow_le_pow_left₀ hh.le hsmall 2
  have h3 : h ^ 3 ≤ (1 / 1024) ^ 3 := pow_le_pow_left₀ hh.le hsmall 3
  have h6 : h ^ 6 ≤ (1 / 1024) ^ 6 := pow_le_pow_left₀ hh.le hsmall 6
  have numeric : 1 + (171 / 8 + 4 * 2831) * h ^ 3 + 2 * 2831 ^ 2 * h ^ 6 +
      21115 * h ^ 2 ≤ 41 / 40 - 1 / 250 := by
    nlinarith only [h2, h3, h6]
  have priced := mul_le_mul_of_nonneg_left numeric (show 0 ≤ M ^ 2 * h by positivity)
  have hprefix := prefix_work_lower_bound s initial M h hh (hsmall.trans (by norm_num)) workBound n
  unfold Source.balance
  nlinarith only [priced, reserveBound n, hprefix]

/-- info: 'Navier.Semantics.RadauReserveTail.uniform_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_margin

end Navier.Semantics.RadauReserveTail
