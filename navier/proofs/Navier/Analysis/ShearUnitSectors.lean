import Navier.Analysis.ShearFlow
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.IntervalCases

/-!
# Solenoidal Hill bound for the unit horizontal sectors

At (0, ±1) the vertical coefficient pays for both w and v. At (±1, 0)
it determines u instead. Pricing the two orientations separately keeps
this constraint in the energy estimate.
-/

namespace Navier.Shear.Hill

set_option autoImplicit false
noncomputable section

/-- Price for the edge joining u at n to w at n + 1.
Reflection gives the price for the other neighbor. -/
def unitPrice (a n : ℤ) : ℝ :=
  if a = 0 then
    if n = -3 then 82/25 else if n = -2 then 2 else if n = -1 then 30953/20000
    else if n = 0 then 1/2 else if n = 1 then 39/500 else if n = 2 then 1/4 else 1
  else
    if n = -2 then 3/2 else if n = -1 then 8/5 else if n = 0 then 10
    else if n = 1 then 3/5 else 1

theorem unit_price (a n : ℤ) : unitPrice a n ∈ Set.Icc (1/20 : ℝ) 20 := by
  unfold unitPrice
  split_ifs <;> norm_num

private theorem outside (a n : ℤ) (h : n < -3 ∨ 2 < n) : unitPrice a n = 1 := by
  unfold unitPrice
  split_ifs <;> first | rfl | omega

private theorem charges (a n : ℤ) :
    let U := 3 * (unitPrice a n + unitPrice a (-n))
    let W := 3 / unitPrice a (n-1) + 3 / unitPrice a (-n-1)
    let D := 1 + (n : ℝ)^2 + 2877/1000
    if a = 0 then U ≤ D ∧ W ≤ D * (1 + (n : ℝ)^2)
    else U * (n : ℝ)^2 + W ≤ D * (1 + (n : ℝ)^2) := by
  dsimp only
  by_cases h : -3 ≤ n ∧ n ≤ 3
  · obtain ⟨lo, hi⟩ := h
    by_cases ha : a = 0 <;> interval_cases n <;> norm_num [unitPrice, ha]
  rw [outside a n (by omega), outside a (-n) (by omega), outside a (n-1) (by omega),
    outside a (-n-1) (by omega)]
  have hn : (16 : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast (show 16 ≤ n^2 by
      rcases (show n ≤ -4 ∨ 4 ≤ n by omega) with l | l <;> nlinarith)
  split_ifs <;> norm_num
  · constructor <;> nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg (n : ℝ))]

private theorem link {c w v : ℝ} {n : ℤ} (hc : c^2 = 1)
    (h : c * v + n * w = 0) : v^2 = (n : ℝ)^2 * w^2 := by
  have he : c * v = -(n * w) := by linarith
  rw [← one_mul (v^2), ← hc, ← mul_pow, he, neg_sq, mul_pow]

theorem unit_row (a b n : ℤ) (q : Mode) (unit : a^2 + b^2 = 1)
    (div : q.dot (a,b,n) = 0) :
    3 * (unitPrice a n + unitPrice a (-n)) * q.u^2 +
      (3 / unitPrice a (n-1) + 3 / unitPrice a (-n-1)) * q.w^2 ≤
      (weight (a,b,n) + 2877/1000) * q.mass := by
  have hab : (a : ℝ)^2 + (b : ℝ)^2 = 1 := by exact_mod_cast unit
  have h := charges a n
  dsimp only [weight, Mode.mass]
  rw [hab]
  dsimp only [Mode.dot] at div
  by_cases ha : a = 0
  · rw [if_pos ha] at h
    simp only [ha, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add] at hab div
    rw [link hab div]
    linarith only [mul_le_mul_of_nonneg_right h.1 (sq_nonneg q.u),
      mul_le_mul_of_nonneg_right h.2 (sq_nonneg q.w)]
  · have hb : b = 0 := by
      by_contra hne
      have bpos := sq_pos_of_ne_zero hne
      have apos := sq_pos_of_ne_zero ha
      omega
    rw [if_neg ha] at h
    simp only [hb, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hab div
    rw [link hab div]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg q.w), sq_nonneg q.v,
      mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg q.v)]

/-- A trial in the (0,1) sector, with even vertical velocity and odd v. -/
def unitTrial (n : ℤ) : Mode :=
  let u := if n^2 = 1 then -65 else if n^2 = 9 then -1 else (0 : ℝ)
  let w := if n = 0 then 100 else if n^2 = 4 then 5 else (0 : ℝ)
  ⟨u, -n * w, w⟩

theorem unit_trial_div (n : ℤ) : (unitTrial n).dot (0,1,n) = 0 := by
  simp only [unitTrial, Mode.dot, Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add,
    neg_mul, neg_add_cancel]

theorem unit_trial_zero (n : ℤ) (h : n < -3 ∨ 3 < n) : unitTrial n = ⟨0,0,0⟩ := by
  have hn : 16 ≤ n^2 := by rcases h with h | h <;> nlinarith
  simp [unitTrial, show n ≠ 0 by omega, show n^2 ≠ 1 by omega,
    show n^2 ≠ 4 by omega, show n^2 ≠ 9 by omega]

/-- Production 81960, heat cost 28170 and mass 18702 give 8965/3117. -/
theorem unit_trial_rate :
    (2876/1000 : ℝ) * (∑ n ∈ Finset.Icc (-3 : ℤ) 3, (unitTrial n).mass) <
    ∑ n ∈ Finset.Icc (-3 : ℤ) 3, (-(weight (0,1,n)) * (unitTrial n).mass -
      6 * (unitTrial n).u * ((unitTrial (n-1)).w + (unitTrial (n+1)).w)) := by
  rw [show Finset.Icc (-3 : ℤ) 3 = {-3,-2,-1,0,1,2,3} by decide]
  norm_num [Finset.sum_insert, unitTrial, weight, Mode.mass]

end
end Navier.Shear.Hill

/-- info: 'Navier.Shear.Hill.unit_price' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.unit_price

/-- info: 'Navier.Shear.Hill.unit_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.unit_row

/-- info: 'Navier.Shear.Hill.unit_trial_div' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.unit_trial_div

/-- info: 'Navier.Shear.Hill.unit_trial_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.unit_trial_zero

/-- info: 'Navier.Shear.Hill.unit_trial_rate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.unit_trial_rate
