import Navier.Endpoint.Tail
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Sqrt

/-! An integer degree authorizes a dyadic exponential-tail bound. -/

namespace Navier.Endpoint.Uniformization

abbrev TailBits := { bits : Nat // 0 < bits }

def ceilRoot (n : Nat) : Nat := if n = 0 then 0 else Nat.sqrt (n - 1) + 1

theorem ceilRoot_square (n : Nat) : n ≤ ceilRoot n ^ 2 := by
  by_cases zero : n = 0
  · simp [ceilRoot, zero]
  · have bound := Nat.lt_succ_sqrt' (n - 1)
    simp only [Nat.succ_eq_add_one] at bound
    simp only [ceilRoot, if_neg zero]
    omega

def capDegree (theta : Stiffness) (bits : TailBits) : Nat :=
  ⌈theta.val⌉₊ + ceilRoot (2 * bits.val * ⌈theta.val⌉₊) + bits.val

theorem ceilRoot_monotone : Monotone ceilRoot := by
  intro first last ordered
  by_cases zero : first = 0
  · simp [ceilRoot, zero]
  have positive : last ≠ 0 := by omega
  have roots := Nat.sqrt_le_sqrt (Nat.sub_le_sub_right ordered 1)
  simp only [ceilRoot, if_neg zero, if_neg positive]
  omega

theorem capDegree_monotone (theta : Stiffness) {first last : TailBits} (ordered : first.val ≤ last.val) :
    capDegree theta first ≤ capDegree theta last := by
  have roots := ceilRoot_monotone (Nat.mul_le_mul_right ⌈theta.val⌉₊ (Nat.mul_le_mul_left 2 ordered))
  exact Nat.add_le_add (Nat.add_le_add_left roots _) ordered

theorem capDegree_above (theta : Stiffness) (bits : TailBits) : theta.val < capDegree theta bits := by
  have rounded : theta.val ≤ (⌈theta.val⌉₊ : ℚ) := Nat.le_ceil theta.val
  have positive : (0 : ℚ) < bits.val := by exact_mod_cast bits.property
  have root : (0 : ℚ) ≤ ceilRoot (2 * bits.val * ⌈theta.val⌉₊) := Nat.cast_nonneg _
  dsimp [capDegree]
  push_cast
  linarith!

noncomputable section

private theorem log_lower {value : ℝ} (above : 1 ≤ value) :
    2 * (value - 1) / (value + 1) ≤ Real.log value := by
  have positive : 0 < value + 1 := by linarith
  let x := (value - 1) / (value + 1)
  have nonnegative : 0 ≤ x := div_nonneg (sub_nonneg.mpr above) positive.le
  have below : x < 1 := (div_lt_one positive).mpr (by linarith)
  have bound := Real.sum_range_le_log_div nonnegative below 1
  have ratio : (1 + x) / (1 - x) = value := by
    dsimp [x]
    field_simp
    ring
  rw [ratio] at bound
  norm_num at bound
  dsimp [x] at bound
  rw [mul_div_assoc]
  linarith

theorem capDegree_gap (theta : Stiffness) (bits : TailBits) :
    (bits.val : ℝ) * ((capDegree theta bits : ℝ) + theta.val) ≤
      ((capDegree theta bits : ℝ) - theta.val) ^ 2 := by
  let t := ⌈theta.val⌉₊
  let s := ceilRoot (2 * bits.val * t)
  have rounded : (theta.val : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.le_ceil theta.val
  have square : (2 : ℝ) * bits.val * t ≤ (s : ℝ) ^ 2 := by
    exact_mod_cast ceilRoot_square (2 * bits.val * t)
  have cross := mul_nonneg (sub_nonneg.mpr rounded) (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have gap := mul_nonneg (sub_nonneg.mpr rounded) (Nat.cast_nonneg bits.val : (0 : ℝ) ≤ bits.val)
  have extra := mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    (Nat.cast_nonneg bits.val : (0 : ℝ) ≤ bits.val)
  change (bits.val : ℝ) * (((t + s + bits.val : Nat) : ℝ) + theta.val) ≤
    (((t + s + bits.val : Nat) : ℝ) - theta.val) ^ 2
  push_cast
  nlinarith [sq_nonneg ((t : ℝ) - theta.val)]

theorem retained_error_chernoff (theta : Stiffness) (k : Nat) (factor : ℚ)
    (above : 1 ≤ factor) :
    1 - retainedWeight theta k ≤
      Real.exp ((theta.val : ℝ) * (factor - 1)) / (factor : ℝ) ^ k := by
  let scaled : Stiffness := ⟨theta.val * factor, mul_nonneg theta.property (by linarith)⟩
  have scaling (n : Nat) : weight scaled n = factor ^ n * weight theta n := by
    simp only [weight, scaled, mul_pow]
    ring
  have term (n : Nat) : factor ^ k * weight theta (n + (k + 1)) ≤ weight scaled (n + (k + 1)) := by
    rw [scaling]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ above (by omega)) (weight_nonneg _ _)
  have tail := (weight_hasSum theta).summable.comp_injective (add_left_injective (k + 1))
  have scaledTail := (weight_hasSum scaled).summable.comp_injective (add_left_injective (k + 1))
  have bound := (tail.mul_left ((factor : ℝ) ^ k)).tsum_le_tsum
    (fun n => by
      change (factor : ℝ) ^ k * (weight theta (n + (k + 1)) : ℝ) ≤
        (weight scaled (n + (k + 1)) : ℝ)
      exact_mod_cast term n) scaledTail
  rw [tsum_mul_left] at bound
  have split := (weight_hasSum theta).summable.sum_add_tsum_nat_add (k + 1)
  rw [(weight_hasSum theta).tsum_eq] at split
  have all := (weight_hasSum scaled).summable.sum_add_tsum_nat_add (k + 1)
  rw [(weight_hasSum scaled).tsum_eq] at all
  have nonnegative : 0 ≤ ∑ n ∈ Finset.range (k + 1), (weight scaled n : ℝ) := by
    exact Finset.sum_nonneg fun n _ => by exact_mod_cast weight_nonneg scaled n
  have finite : (∑ n ∈ Finset.range (k + 1), (weight theta n : ℝ)) = (weightSum theta k : ℝ) := by
    simp [weightSum]
  rw [finite] at split
  change (factor : ℝ) ^ k * (∑' n : Nat, (weight theta (n + (k + 1)) : ℝ)) ≤
    ∑' n : Nat, (weight scaled (n + (k + 1)) : ℝ) at bound
  have total : (factor : ℝ) ^ k * (Real.exp (theta.val : ℝ) - (weightSum theta k : ℝ)) ≤
      Real.exp (scaled.val : ℝ) := by
    rw [← split]
    simp only [add_sub_cancel_left]
    linarith only [bound, all, nonnegative]
  have weighted := mul_le_mul_of_nonneg_left total (Real.exp_pos (-(theta.val : ℝ))).le
  have identity : Real.exp (-(theta.val : ℝ)) * Real.exp (theta.val : ℝ) = 1 := by
    rw [← Real.exp_add]
    simp
  have exponent : Real.exp (-(theta.val : ℝ)) * Real.exp (scaled.val : ℝ) =
      Real.exp ((theta.val : ℝ) * (factor - 1)) := by
    rw [← Real.exp_add]
    congr 1
    simp only [scaled, Rat.cast_mul]
    ring
  rw [exponent] at weighted
  have positive : (0 : ℝ) < factor := by exact_mod_cast (show (0 : ℚ) < factor by linarith)
  apply (le_div_iff₀ (pow_pos positive k)).mpr
  dsimp [retainedWeight]
  calc
    (1 - Real.exp (-(theta.val : ℝ)) * (weightSum theta k : ℝ)) * (factor : ℝ) ^ k =
        Real.exp (-(theta.val : ℝ)) * ((factor : ℝ) ^ k *
          (Real.exp (theta.val : ℝ) - (weightSum theta k : ℝ))) := by
      conv_lhs => rw [← identity]
      ring
    _ ≤ _ := weighted

def TailBits.fraction (bits : TailBits) : ℚ := 1 / (2 : ℚ) ^ bits.val

theorem TailBits.fraction_positive (bits : TailBits) : 0 < bits.fraction := by
  exact div_pos (by norm_num) (pow_pos (by norm_num) _)

theorem cap_retained_error (theta : Stiffness) (bits : TailBits) :
    1 - retainedWeight theta (capDegree theta bits) ≤ (bits.fraction : ℝ) := by
  by_cases zero : theta.val = 0
  · have weights (n : Nat) : weight theta n = if n = 0 then 1 else 0 := by
      change theta.val ^ n / (n.factorial : ℚ) = _
      rw [zero]
      split <;> simp_all
    have sum : weightSum theta (capDegree theta bits) = 1 := by
      simp [weightSum, weights]
    simp only [retainedWeight, zero, Rat.cast_zero, neg_zero, Real.exp_zero, sum,
      Rat.cast_one, mul_one, sub_self]
    exact_mod_cast bits.fraction_positive.le
  have positive : (0 : ℝ) < theta.val := by exact_mod_cast lt_of_le_of_ne theta.property (Ne.symm zero)
  let k := capDegree theta bits
  have above : (theta.val : ℝ) < (k : ℝ) := by exact_mod_cast capDegree_above theta bits
  have kPositive : (0 : ℝ) < k := positive.trans above
  have denominator : 0 < (k : ℝ) + theta.val := by linarith
  have ratioAbove : 1 ≤ (k : ℝ) / theta.val := (one_le_div positive).mpr above.le
  have logarithm := log_lower ratioAbove
  have ratio : 2 * ((k : ℝ) / theta.val - 1) / ((k : ℝ) / theta.val + 1) =
      2 * ((k : ℝ) - theta.val) / ((k : ℝ) + theta.val) := by
    field_simp
  rw [ratio] at logarithm
  have gap : (bits.val : ℝ) ≤ ((k : ℝ) - theta.val) ^ 2 / ((k : ℝ) + theta.val) :=
    (le_div_iff₀ denominator).mpr (capDegree_gap theta bits)
  have identity : ((k : ℝ) - theta.val) ^ 2 / ((k : ℝ) + theta.val) =
      (k : ℝ) * (2 * ((k : ℝ) - theta.val) / ((k : ℝ) + theta.val)) - k + theta.val := by
    field_simp
    ring
  rw [identity] at gap
  have cost : (bits.val : ℝ) ≤ (k : ℝ) * Real.log ((k : ℝ) / theta.val) - k + theta.val := by
    have bound := mul_le_mul_of_nonneg_left logarithm kPositive.le
    linarith
  let factor : ℚ := k / theta.val
  have factorAbove : 1 ≤ factor :=
    (one_le_div (lt_of_le_of_ne theta.property (Ne.symm zero))).mpr (capDegree_above theta bits).le
  have bound := retained_error_chernoff theta k factor factorAbove
  have exponent : Real.exp ((theta.val : ℝ) * ((factor : ℝ) - 1)) / (factor : ℝ) ^ k =
      Real.exp ((k : ℝ) - theta.val - (k : ℝ) * Real.log ((k : ℝ) / theta.val)) := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (div_pos kPositive positive)]
    have cast : (factor : ℝ) = (k : ℝ) / theta.val := by simp [factor]
    rw [cast]
    congr 2
    field_simp
  rw [exponent] at bound
  have exponential : Real.exp ((k : ℝ) - theta.val - (k : ℝ) * Real.log ((k : ℝ) / theta.val)) ≤
      Real.exp (-(bits.val : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have power : (2 : ℝ) ^ bits.val ≤ Real.exp (bits.val : ℝ) := by
    calc
      (2 : ℝ) ^ bits.val ≤ (Real.exp 1) ^ bits.val := pow_le_pow_left₀ (by norm_num) two _
      _ = Real.exp (bits.val : ℝ) := by rw [← Real.exp_nat_mul]; simp
  have dyadic : Real.exp (-(bits.val : ℝ)) ≤ (bits.fraction : ℝ) := by
    rw [Real.exp_neg]
    simp only [TailBits.fraction, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    simpa only [one_div] using one_div_le_one_div_of_le (pow_pos (by norm_num) _) power
  exact bound.trans (exponential.trans dyadic)

theorem retainedWeight_monotone (theta : Stiffness) : Monotone (retainedWeight theta) := by
  intro first last ordered
  have sums : weightSum theta first ≤ weightSum theta last := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right ordered 1))
      (fun n _ _ => weight_nonneg theta n)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast sums) (Real.exp_pos _).le

theorem cap_retained_error_of_le (theta : Stiffness) (bits : TailBits) (k : Nat)
    (attained : capDegree theta bits ≤ k) : 1 - retainedWeight theta k ≤ (bits.fraction : ℝ) :=
  (sub_le_sub_left (retainedWeight_monotone theta attained) 1).trans (cap_retained_error theta bits)

end
end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.TailBits' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailBits

/-- info: 'Navier.Endpoint.Uniformization.ceilRoot' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ceilRoot

/-- info: 'Navier.Endpoint.Uniformization.ceilRoot_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ceilRoot_square

/-- info: 'Navier.Endpoint.Uniformization.capDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.capDegree

/-- info: 'Navier.Endpoint.Uniformization.ceilRoot_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.ceilRoot_monotone

/-- info: 'Navier.Endpoint.Uniformization.capDegree_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.capDegree_monotone

/-- info: 'Navier.Endpoint.Uniformization.capDegree_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.capDegree_above

/-- info: 'Navier.Endpoint.Uniformization.capDegree_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.capDegree_gap

/-- info: 'Navier.Endpoint.Uniformization.retained_error_chernoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.retained_error_chernoff

/-- info: 'Navier.Endpoint.Uniformization.TailBits.fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailBits.fraction

/-- info: 'Navier.Endpoint.Uniformization.TailBits.fraction_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.TailBits.fraction_positive

/-- info: 'Navier.Endpoint.Uniformization.cap_retained_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.cap_retained_error

/-- info: 'Navier.Endpoint.Uniformization.retainedWeight_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.retainedWeight_monotone

/-- info: 'Navier.Endpoint.Uniformization.cap_retained_error_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.cap_retained_error_of_le
