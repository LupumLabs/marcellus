import Max.BackwardEuler.BackwardEulerMomentRadius
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Lemmas

/-! # Expanded denominator size for a prescribed sparse Euler rule -/

namespace Max.LossRelative

open Set
open scoped BigOperators

set_option autoImplicit false
noncomputable section

/-- The mass at one for the rule with base nodes one half and one, matching
the target `(1 / 2) ^ precision` at the submitted degree. -/
def sparseEndpointMass (degree precision : ℕ) : ℚ :=
  mkRat (((2 : ℕ) ^ (degree - precision) - 1 : ℕ) : ℤ) ((2 : ℕ) ^ degree - 1)

private theorem two_power_pred_pos {n : ℕ} (hn : 0 < n) : 0 < (2 : ℕ) ^ n - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' (by decide))

/-- Reduction cancels the gcd of the two Mersenne integers. -/
theorem sparseEndpointMass_den {degree precision : ℕ} (hd : 0 < degree) (hp : precision ≤ degree) :
    (sparseEndpointMass degree precision).den =
      ((2 : ℕ) ^ degree - 1) / ((2 : ℕ) ^ Nat.gcd degree precision - 1) := by
  rw [sparseEndpointMass, Rat.den_mkRat, if_neg (two_power_pred_pos hd).ne']
  change ((2 : ℕ) ^ degree - 1) / (((2 : ℕ) ^ degree - 1).gcd (2 ^ (degree - precision) - 1)) = _
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_self_sub_right hp]

private theorem mersenne_quotient_size {d g : ℕ} (hg : 0 < g) (hle : g ≤ d) :
    Nat.size (((2 : ℕ) ^ d - 1) / ((2 : ℕ) ^ g - 1)) = d - g + 1 := by
  let a := (2 : ℕ) ^ (d - g)
  let b := (2 : ℕ) ^ g
  have powValue : (2 : ℕ) ^ d = a * b := by
    dsimp [a, b]
    rw [← pow_add, Nat.sub_add_cancel hle]
  have aPos : 0 < a := Nat.pow_pos (by decide)
  have bLarge : 2 ≤ b := by
    have h := Nat.one_lt_pow hg.ne' (show 1 < (2 : ℕ) by decide)
    omega
  have divisor : 0 < b - 1 := by omega
  have lower : a ≤ (a * b - 1) / (b - 1) := by
    apply (Nat.le_div_iff_mul_le divisor).mpr
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.sub_le_sub_left aPos _
  have upper : (a * b - 1) / (b - 1) < a * 2 := by
    apply (Nat.div_lt_iff_lt_mul divisor).mpr
    have large : b ≤ 2 * (b - 1) := by omega
    rw [Nat.mul_assoc]
    exact (Nat.sub_lt (Nat.mul_pos aPos (by omega)) Nat.one_pos).trans_le
      (Nat.mul_le_mul_left a large)
  rw [powValue]
  change Nat.size ((a * b - 1) / (b - 1)) = d - g + 1
  have lb := Nat.lt_size.mpr (show (2 : ℕ) ^ (d - g) ≤ (a * b - 1) / (b - 1) from lower)
  have ub := Nat.size_le.mpr (show (a * b - 1) / (b - 1) < (2 : ℕ) ^ (d - g + 1) from upper)
  omega

/-- The exact reduced denominator length for the prescribed endpoint rule. -/
theorem sparseEndpointMass_den_bits {degree precision : ℕ} (hd : 0 < degree)
    (hp : precision ≤ degree) :
    Nat.size (sparseEndpointMass degree precision).den =
      degree - Nat.gcd degree precision + 1 := by
  rw [sparseEndpointMass_den hd hp]
  exact mersenne_quotient_size (Nat.gcd_pos_of_pos_left _ hd) (Nat.gcd_le_left _ hd)

/-- Binary input size and materialized denominator size can diverge for this rule. -/
theorem sparseEndpointMass_den_bits_lower {precision : ℕ} (h : 4 ≤ precision) :
    2 ^ precision - precision ≤ Nat.size (sparseEndpointMass (2 ^ precision - 1) precision).den := by
  have pPos : 0 < precision := by omega
  have dPos := two_power_pred_pos pPos
  have hpD : precision ≤ 2 ^ precision - 1 := by
    have lower := Nat.lt_two_pow_self (n := precision)
    omega
  have gcdBound := Nat.gcd_le_right (2 ^ precision - 1) pPos
  rw [sparseEndpointMass_den_bits dPos hpD]
  omega

private theorem sparseEndpointMass_real {degree precision : ℕ} (hd : 0 < degree) :
    (sparseEndpointMass degree precision : ℝ) =
      ((2 : ℝ) ^ (degree - precision) - 1) / ((2 : ℝ) ^ degree - 1) := by
  have dpos : 0 < (((2 : ℕ) ^ degree - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (two_power_pred_pos hd)
  have numerator : 1 ≤ (2 : ℕ) ^ (degree - precision) := Nat.pow_pos (by decide)
  have denominator : 1 ≤ (2 : ℕ) ^ degree := Nat.pow_pos (by decide)
  rw [sparseEndpointMass, Rat.cast_mkRat_of_ne_zero _ dpos.ne', Int.cast_natCast,
    Nat.cast_sub numerator, Nat.cast_sub denominator]
  norm_num

private theorem real_two_power_pred_pos {n : ℕ} (hn : 0 < n) : 0 < (2 : ℝ) ^ n - 1 := by
  have enough : 1 ≤ (2 : ℕ) ^ n := Nat.pow_pos (by decide)
  have pos : 0 < (((2 : ℕ) ^ n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (two_power_pred_pos hn)
  simpa only [Nat.cast_sub enough, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using pos

/-- Both endpoints of the prescribed compact rule have positive mass. -/
theorem sparseEndpointMass_positive {degree precision : ℕ} (hp : 0 < precision)
    (smaller : precision < degree) :
    0 < (sparseEndpointMass degree precision : ℝ) ∧ (sparseEndpointMass degree precision : ℝ) < 1 := by
  have hd := hp.trans smaller
  have den := real_two_power_pred_pos hd
  rw [sparseEndpointMass_real hd]
  refine ⟨div_pos (real_two_power_pred_pos (Nat.sub_pos_of_lt smaller)) den, (div_lt_one den).2 ?_⟩
  have powers : (2 : ℝ) ^ (degree - precision) < (2 : ℝ) ^ degree :=
    pow_lt_pow_right₀ (by norm_num) (Nat.sub_lt hd hp)
  exact sub_lt_sub_right powers _

/-- The exact arithmetic identity of the two-endpoint law. -/
theorem sparseEndpointMass_moment {degree precision : ℕ} (hd : 0 < degree)
    (hp : precision ≤ degree) :
    (sparseEndpointMass degree precision : ℝ) +
      (1 - (sparseEndpointMass degree precision : ℝ)) * (1 / 2 : ℝ) ^ degree =
      (1 / 2 : ℝ) ^ precision := by
  have large : (2 : ℝ) ^ degree = (2 : ℝ) ^ (degree - precision) * (2 : ℝ) ^ precision := by
    rw [← pow_add, Nat.sub_add_cancel hp]
  have hpow : (2 : ℝ) ^ degree - 1 ≠ 0 := by
    exact (real_two_power_pred_pos hd).ne'
  rw [sparseEndpointMass_real hd]
  simp only [div_pow, one_pow]
  field_simp [hpow]
  rw [large]
  ring

/-- Choosing these two endpoints fixes the weight that must be materialized. -/
theorem sparseEndpointMass_unique {degree precision : ℕ} {w : ℝ} (hd : 0 < degree)
    (hp : precision ≤ degree) (moment : w + (1 - w) * (1 / 2 : ℝ) ^ degree =
      (1 / 2 : ℝ) ^ precision) : w = (sparseEndpointMass degree precision : ℝ) := by
  have same := moment.trans (sparseEndpointMass_moment hd hp).symm
  have product : (w - (sparseEndpointMass degree precision : ℝ)) * (1 - (1 / 2 : ℝ) ^ degree) = 0 := by
    linear_combination same
  have bound : (1 / 2 : ℝ) ^ degree < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hd.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right (sub_pos.mpr bound).ne')

private theorem three_times_le_endpoint_degree {precision : ℕ} (h : 4 ≤ precision) :
    3 * precision ≤ 2 ^ precision - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.add_succ, pow_succ]
    omega

private theorem endpoint_target (precision : ℕ) :
    eulerPowerMoment 1 (2 ^ precision - 1) = (1 / 2 : ℝ) ^ precision := by
  have enough : 1 ≤ (2 : ℕ) ^ precision := Nat.pow_pos (by decide)
  rw [eulerPowerMoment, Nat.cast_sub enough, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_mul,
    show 1 + ((2 : ℝ) ^ precision - 1) = (2 : ℝ) ^ precision by ring, div_pow, one_pow, one_div]

/-- The expansion family has checked cutoff slack. A law on three quarters and
one witnesses its improved cutoff before the prescribed rule is considered. -/
theorem sparseEndpointMass_improved_cutoff {precision : ℕ} (h : 4 ≤ precision) :
    eulerPowerMomentVector 1 (fun _ : Fin 1 => 2 ^ precision - 1) ∈
      eulerPowerMomentHull (3 / 4) (fun _ : Fin 1 => 2 ^ precision - 1) := by
  let d := 2 ^ precision - 1
  let target := eulerPowerMoment 1 d
  let lower := (3 / 4 : ℝ) ^ d
  have hd : 0 < d := two_power_pred_pos (by omega)
  have lower_lt : lower < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hd.ne'
  have target_le : target ≤ 1 := by
    rw [show target = (1 / 2 : ℝ) ^ precision from endpoint_target precision]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have lower_le : lower ≤ target := by
    rw [show target = (1 / 2 : ℝ) ^ precision from endpoint_target precision]
    calc
      _ ≤ (3 / 4 : ℝ) ^ (3 * precision) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (three_times_le_endpoint_degree h)
      _ = ((3 / 4 : ℝ) ^ 3) ^ precision := pow_mul ..
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) precision
  let w := (target - lower) / (1 - lower)
  have gap := sub_pos.mpr lower_lt
  have wNonneg : 0 ≤ w := div_nonneg (sub_nonneg.mpr lower_le) gap.le
  have wLe : w ≤ 1 := (div_le_one gap).mpr (sub_le_sub_right target_le _)
  refine eulerPowerMomentVector_mem_hull_of_power_moments (fun _ : Fin 1 => d)
    (![3 / 4, 1] : Fin 2 → ℝ) ![1 - w, w] ?_ ?_ ?_ ?_
  · intro j
    fin_cases j <;> norm_num
  · intro j
    fin_cases j
    · exact sub_nonneg.mpr wLe
    · exact wNonneg
  · simp [Fin.sum_univ_two]
  · intro _
    rw [Fin.sum_univ_two]
    change (1 - w) * lower + w * (1 : ℝ) ^ d = target
    rw [one_pow, mul_one]
    have identity : w * (1 - lower) = target - lower := div_mul_cancel₀ _ gap.ne'
    linarith only [identity]

/-- info: 'Max.LossRelative.sparseEndpointMass_den_bits_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseEndpointMass_den_bits_lower

/-- info: 'Max.LossRelative.sparseEndpointMass_improved_cutoff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseEndpointMass_improved_cutoff

end

end Max.LossRelative
