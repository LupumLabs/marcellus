import Navier.CarrierOccupancy.Certificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Navier.CarrierOccupancy

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

private def splitAt (cut : ℚ) (positive : 0 < cut) (interior : cut < 1) : Partition 2 where
  cut := ![0, cut, 1]
  zero := rfl
  one := rfl
  ordered := Fin.strictMono_iff_lt_succ.mpr (by
    intro i
    fin_cases i
    · exact positive
    · exact interior)

private def integerEndpointProblem : Problem 2 2 2 where
  old := splitAt (2 / 5) (by norm_num) (by norm_num)
  middle := splitAt (3 / 5) (by norm_num) (by norm_num)
  target := splitAt (1 / 5) (by norm_num) (by norm_num)
  source := ![⟨3, 1⟩, ⟨1, 3⟩]
  sink := ![⟨2, 1⟩, ⟨2, 3⟩]
  source_nonnegative := by decide
  sink_nonnegative := by decide
  actual_total := by decide +kernel
  reference_total := by decide +kernel
  carrier_positive := by decide +kernel

private def fractionalCertificate : Certificate ℚ 2 2 2 where
  first := ![![1, 1 / 5], ![0, 4 / 5]]
  second := ![![5 / 8, 0], ![3 / 8, 1]]
  middle := ![⟨16 / 5, 8 / 5⟩, ⟨4 / 5, 12 / 5⟩]

theorem integer_endpoints_accept_fractional_middle :
    integerEndpointProblem.checkPositive 2 fractionalCertificate = true := by decide +kernel

theorem integer_endpoints_reject_too_small_cap :
    integerEndpointProblem.checkPositive 1 fractionalCertificate = false := by decide +kernel

/-- The first target meets only the first middle cell. Its two moment equations force fifths. -/
theorem integer_endpoints_force_fractional_middle {cap : ℕ} {c : Certificate ℝ 2 2 2}
    (h : c.Valid integerEndpointProblem cap) : (c.middle 0).carrier = 24 / 5 := by
  obtain ⟨first, second, _, _⟩ := h
  have s10 := first.support 1 0 (by decide +kernel)
  have t01 := second.support 0 1 (by decide +kernel)
  have s00 := first.normalized 0
  rw [Fin.sum_univ_two, s10, add_zero] at s00
  have a0 := first.actual 0
  have r0 := first.reference 0
  have a1 := second.actual 0
  have r1 := second.reference 0
  simp [integerEndpointProblem, Amount.ofRat, Fin.sum_univ_two, s00] at a0 r0
  simp [integerEndpointProblem, Amount.ofRat, Fin.sum_univ_two, t01, ← a0, ← r0] at a1 r1
  have t00 : c.second 0 0 = 5 / 8 := by linear_combination (3 * a1 - r1) / 8
  rw [t00] at a1
  have s01 : c.first 0 1 = 1 / 5 := by linear_combination a1 * (8 / 5 : ℝ)
  rw [Amount.carrier, ← a0, ← r0, s01]
  norm_num

theorem integer_endpoints_exclude_integer_middle {cap : ℕ} {c : Certificate ℝ 2 2 2}
    (h : c.Valid integerEndpointProblem cap) : ¬ ∃ z : ℤ, (c.middle 0).carrier = z := by
  rintro ⟨z, hz⟩
  have realEq : (5 : ℝ) * (z : ℝ) = 24 := by
    rw [← hz, integer_endpoints_force_fractional_middle h]
    norm_num
  have intEq : (5 : ℤ) * z = 24 := by exact_mod_cast realEq
  omega

end Navier.CarrierOccupancy
