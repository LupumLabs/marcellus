import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The exact-real Taylor enclosure used by `phi` in `probe/transfer/interval.rs`. -/

namespace Navier.FirstGateTransferSource

open scoped BigOperators

noncomputable def affinePhi (z : ℝ) : ℝ :=
  if z = 0 then 1 else (Real.exp z - 1) / z

@[simp] theorem affinePhi_zero : affinePhi 0 = 1 := by
  simp [affinePhi]

/-- The term after `n` updates in the source loop. -/
noncomputable def affinePhiTerm (z : ℝ) (n : ℕ) : ℝ :=
  z ^ n / ((n + 1).factorial : ℝ)

@[simp] theorem affinePhiTerm_zero (z : ℝ) : affinePhiTerm z 0 = 1 := by
  simp [affinePhiTerm]

theorem affinePhiTerm_succ (z : ℝ) (n : ℕ) :
    affinePhiTerm z (n + 1) = affinePhiTerm z n * z / (↑(n + 2) : ℝ) := by
  rw [affinePhiTerm, affinePhiTerm, Nat.factorial_succ (n + 1), Nat.cast_mul, pow_succ,
    div_mul_eq_mul_div, div_div, mul_comm (↑(n + 2) : ℝ) (↑(n + 1).factorial : ℝ)]

/-- The sum through degree `n`, including the source loop's initial one. -/
noncomputable def affinePhiSum (z : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), affinePhiTerm z k

@[simp] theorem affinePhiSum_zero (z : ℝ) : affinePhiSum z 0 = 1 := by
  simp [affinePhiSum]

theorem affinePhiSum_succ (z : ℝ) (n : ℕ) :
    affinePhiSum z (n + 1) = affinePhiSum z n + affinePhiTerm z (n + 1) :=
  Finset.sum_range_succ _ _

/-- At iteration `n` the source multiplies the old term by the argument,
divides by the exact integer `n + 2`, and adds the new term to the old sum. -/
theorem affinePhi_loop_encloses {ι : Type*} (encloses : ι → ℝ → Prop)
    {z : ℝ} {argument : ι} {term product sum : ℕ → ι}
    (input : encloses argument z) (termInitial : encloses (term 0) 1)
    (sumInitial : encloses (sum 0) 1)
    (mulStep : ∀ n < 32, ∀ {a b}, encloses (term n) a → encloses argument b →
      encloses (product n) (a * b))
    (divStep : ∀ n < 32, ∀ {p}, encloses (product n) p →
      encloses (term (n + 1)) (p / (↑(n + 2) : ℝ)))
    (addStep : ∀ n < 32, ∀ {a b}, encloses (sum n) a → encloses (term (n + 1)) b →
      encloses (sum (n + 1)) (a + b))
    {n : ℕ} (steps : n ≤ 32) :
    encloses (term n) (affinePhiTerm z n) ∧ encloses (sum n) (affinePhiSum z n) := by
  induction n with
  | zero => simpa using And.intro termInitial sumInitial
  | succ n previous =>
    have active := Nat.lt_of_succ_le steps
    have earlier := previous active.le
    have nextProduct := mulStep n active earlier.1 input
    have nextTerm := divStep n active nextProduct
    rw [← affinePhiTerm_succ] at nextTerm
    refine ⟨nextTerm, ?_⟩
    rw [affinePhiSum_succ]
    exact addStep n active earlier.2 nextTerm

theorem affinePhi_hasSum (z : ℝ) : HasSum (affinePhiTerm z) (affinePhi z) := by
  by_cases hz : z = 0
  · subst z
    rw [affinePhi_zero, ← affinePhiTerm_zero (0 : ℝ)]
    apply hasSum_single 0
    intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => simp [affinePhiTerm, pow_succ]
  · have exponential : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp z
    have shifted := ((hasSum_nat_add_iff' 1).mpr exponential).div_const z
    have terms (n : ℕ) :
        z ^ (n + 1) / ((n + 1).factorial : ℝ) / z = affinePhiTerm z n := by
      rw [pow_succ, div_right_comm, mul_div_cancel_right₀ _ hz, affinePhiTerm]
    simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      terms, affinePhi, if_neg hz] using shifted

/-- The tail bound computed from an upper bound on the magnitude of term 32. -/
noncomputable def affinePhiRemainder (termMagnitude magnitude : ℝ) : ℝ :=
  (termMagnitude * magnitude / 34) / (1 - magnitude / 35)

theorem affinePhi_tail_denominator_pos {magnitude : ℝ} (atMostFour : magnitude ≤ 4) :
    0 < 1 - magnitude / 35 := by
  linarith only [atMostFour]

theorem affinePhiRemainder_mono_term {a b magnitude : ℝ} (termBound : a ≤ b)
    (nonnegative : 0 ≤ magnitude) (atMostFour : magnitude ≤ 4) :
    affinePhiRemainder a magnitude ≤ affinePhiRemainder b magnitude := by
  unfold affinePhiRemainder
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right termBound nonnegative) (by norm_num))
    (affinePhi_tail_denominator_pos atMostFour).le

private theorem affinePhiTerm_abs_succ_le {z magnitude : ℝ} (argument : |z| ≤ magnitude)
    (n : ℕ) :
    |affinePhiTerm z (n + 1)| ≤ |affinePhiTerm z n| * magnitude / (↑(n + 2) : ℝ) := by
  rw [affinePhiTerm_succ, abs_div, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 2))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left argument (abs_nonneg _))
    (Nat.cast_nonneg _)

private theorem affinePhiTerm_tail_bound {z magnitude : ℝ} (argument : |z| ≤ magnitude)
    (n : ℕ) :
    |affinePhiTerm z (n + 33)| ≤
      (|affinePhiTerm z 32| * magnitude / 34) * (magnitude / 35) ^ n := by
  have nonnegative := (abs_nonneg z).trans argument
  induction n with
  | zero =>
    simpa using affinePhiTerm_abs_succ_le argument 32
  | succ n ih =>
    have denominator : (35 : ℝ) ≤ (↑(n + 33 + 2) : ℝ) := by
      exact_mod_cast (show 35 ≤ n + 33 + 2 by omega)
    rw [Nat.succ_add, pow_succ, ← mul_assoc]
    calc
      _ ≤ |affinePhiTerm z (n + 33)| * magnitude / (↑(n + 33 + 2) : ℝ) :=
        affinePhiTerm_abs_succ_le argument (n + 33)
      _ ≤ |affinePhiTerm z (n + 33)| * magnitude / 35 :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) nonnegative)
          (by norm_num) denominator
      _ = |affinePhiTerm z (n + 33)| * (magnitude / 35) := mul_div_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (div_nonneg nonnegative (by norm_num))

/-- The source loop ends with degree 32 and term `z^32 / 33!`. The first omitted
term uses denominator 34 and each subsequent ratio is at most `magnitude / 35`. -/
theorem affinePhi_taylor_bound {z magnitude : ℝ} (argument : |z| ≤ magnitude)
    (atMostFour : magnitude ≤ 4) :
    |affinePhi z - affinePhiSum z 32| ≤ affinePhiRemainder |affinePhiTerm z 32| magnitude := by
  have tail : HasSum (fun n : ℕ => affinePhiTerm z (n + 33))
      (affinePhi z - affinePhiSum z 32) :=
    (hasSum_nat_add_iff' 33).mpr (affinePhi_hasSum z)
  have nonnegative := (abs_nonneg z).trans argument
  have geometric := (hasSum_geometric_of_lt_one
    (div_nonneg nonnegative (by norm_num : (0 : ℝ) ≤ 35))
    (sub_pos.mp (affinePhi_tail_denominator_pos atMostFour))).mul_left
      (|affinePhiTerm z 32| * magnitude / 34)
  have bound := tail.norm_le_of_bounded geometric fun n => by
    rw [Real.norm_eq_abs]
    exact affinePhiTerm_tail_bound argument n
  simpa only [Real.norm_eq_abs, affinePhiRemainder, div_eq_mul_inv] using bound

/-- A magnitude bound on the final term and an enclosure of the accumulated
sum suffice to enclose the analytic value with the source's symmetric tail. -/
theorem affinePhi_taylor_encloses {z magnitude termMagnitude lower upper : ℝ}
    (argument : |z| ≤ magnitude) (atMostFour : magnitude ≤ 4)
    (termBound : |affinePhiTerm z 32| ≤ termMagnitude)
    (sumLower : lower ≤ affinePhiSum z 32) (sumUpper : affinePhiSum z 32 ≤ upper) :
    lower - affinePhiRemainder termMagnitude magnitude ≤ affinePhi z ∧
      affinePhi z ≤ upper + affinePhiRemainder termMagnitude magnitude := by
  have nonnegative := (abs_nonneg z).trans argument
  have enlarged := affinePhiRemainder_mono_term termBound nonnegative atMostFour
  obtain ⟨lowerError, upperError⟩ :=
    abs_le.mp ((affinePhi_taylor_bound argument atMostFour).trans enlarged)
  constructor
  · linarith only [sumLower, lowerError]
  · linarith only [sumUpper, upperError]

end Navier.FirstGateTransferSource
