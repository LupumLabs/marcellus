import Navier.Endpoint.Affine
import Mathlib.Tactic.FinCases

/-! Enclosures retain signed inputs and feed actual threshold decisions. -/

namespace Navier.Endpoint.AffineRegressions

open Affine Semantics HybridModel
open scoped NNRat

theorem asymmetric_bounds_retain_signed_values :
    ObservationWindow.ofBounds (-7) (-2) (by norm_num) = ⟨-9 / 2, 5 / 2⟩ := by decide +kernel

theorem negative_scaling_retains_radius :
    ((⟨3, 1 / 2⟩ : ObservationWindow).scale (-2)).lower = -7 ∧
      ((⟨3, 1 / 2⟩ : ObservationWindow).scale (-2)).upper = -5 := by
  norm_num [ObservationWindow.scale, ObservationWindow.lower, ObservationWindow.upper]

private def uncertain : Input 1 where
  right := 0
  left := 0
  initial _ := ⟨2, 1 / 10⟩
  constant _ := ⟨3, 1 / 5⟩
  slope _ := ⟨-2, 1 / 10⟩

private theorem uncertain_action (q : Affine.Windows 1) :
    uncertain.action q = fun _ => ObservationWindow.exact 0 := by
  funext j
  simp only [Input.action, uncertain, NNRat.coe_zero, add_zero, ObservationWindow.scale_zero]
  simp [ObservationWindow.add,
    ObservationWindow.neg, ObservationWindow.exact]

private theorem uncertain_power (k : ℕ) :
    uncertain.power (k + 1) = fun _ => ObservationWindow.exact 0 :=
  uncertain_action _

private theorem uncertain_polynomial (h : ℚ≥0) (k : ℕ) :
    uncertain.polynomial h (k + 1) = uncertain.polynomial h 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext j
    change (uncertain.polynomial h (k + 1) j).add _ = _
    rw [ih, uncertain_power]
    simp

theorem uncertain_endpoint_window :
    uncertain.endpoint 1 0 = ⟨4, 7 / 20⟩ := by
  have tail : uncertain.tail 1 11 = 0 := by simp [Input.tail, Input.generatorCap, uncertain]
  change (uncertain.polynomial 1 (10 + 1) 0).inflate (uncertain.tail 1 11) = _
  rw [uncertain_polynomial, tail]
  simp only [Input.polynomial, Input.power, Input.second, Input.first, uncertain_action]
  norm_num [uncertain, ObservationWindow.scale, ObservationWindow.add, ObservationWindow.exact,
    ObservationWindow.inflate]
  decide +kernel

theorem uncertain_derivative_caps :
    uncertain.firstCap 1 = 53 / 10 ∧ uncertain.secondCap = 21 / 10 := by decide +kernel

private def signed : Input 2 where
  right := 1
  left := 1
  initial j := ObservationWindow.exact (if j = 0 then 1 else -1)
  constant j := ObservationWindow.exact (if j = 0 then -1 else 1)
  slope j := ObservationWindow.exact (if j = 0 then 2 else -2)

private def alternating (a : ℚ) : Affine.Windows 2 := fun j =>
  ObservationWindow.exact (if j = 0 then a else -a)

private theorem action_alternating (a : ℚ) :
    signed.action (alternating a) = alternating (-4 * a) := by
  funext j
  fin_cases j <;>
    simp [signed, alternating, Input.action, ObservationWindow.scale, ObservationWindow.add,
      ObservationWindow.neg, ObservationWindow.exact, ObservationWindow.mk.injEq,
      show (1 : Fin 2) + 1 = 0 from rfl] <;> ring

private theorem signed_first : signed.first = alternating (-5) := by
  funext j
  fin_cases j <;> decide +kernel

private theorem signed_second : signed.second = alternating 22 := by
  funext j
  fin_cases j <;> decide +kernel

private theorem signed_power (k : ℕ) : signed.power k = alternating ((-4) ^ k * 22) := by
  induction k with
  | zero => simpa [Input.power] using signed_second
  | succ k ih =>
    rw [Input.power, ih, action_alternating, pow_succ']
    congr 1
    ring

theorem signed_endpoint_decisions :
    (signed.endpoint (1 / 8) 0).audit (1 / 2) = .atOrAbove ∧
      (signed.endpoint (1 / 8) 0).audit (3 / 5) = .below ∧
      (signed.endpoint (1 / 8) 1).audit 0 = .below := by
  have initial : signed.initial = alternating 1 := rfl
  have cap : signed.generatorCap = 4 := by decide +kernel
  norm_num [Input.endpoint, Input.polynomial, signed_power, signed_first, signed_second,
    alternating, Input.tail, Input.amountCap, initial, cap, Fin.sum_univ_succ,
    ObservationWindow.exact, ObservationWindow.add, ObservationWindow.scale,
    ObservationWindow.inflate, ObservationWindow.magnitude,
    ObservationWindow.audit, ObservationWindow.lower, ObservationWindow.upper]

theorem zero_duration_window :
    uncertain.endpoint 0 0 = uncertain.initial 0 := congrFun uncertain.endpoint_zero 0

noncomputable section

private def uncertainField (offset : ℝ) : AffineField 1 where
  transport := uncertain.transport
  initial _ := 2 + offset
  constant _ := 3 - 2 * offset
  slope _ := -2 + offset

private theorem uncertain_covers {offset : ℝ} (bound : |offset| ≤ 1 / 10) :
    uncertain.Covers (uncertainField offset) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro j
    simpa [uncertain, uncertainField, ObservationWindow.Contains] using bound
  · intro j
    have scaled := mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 2)
    change |3 - (3 - 2 * offset)| ≤ ((1 / 5 : ℚ≥0) : ℝ)
    rw [show 3 - (3 - 2 * offset) = 2 * offset by ring, abs_mul]
    norm_num at scaled ⊢
    exact scaled
  · intro j
    simpa [uncertain, uncertainField, ObservationWindow.Contains] using bound

theorem uncertain_endpoint_contains {offset : ℝ} (bound : |offset| ≤ 1 / 10) :
    |4 - (uncertainField offset).value 1 0| ≤ 7 / 20 := by
  have contains := (uncertain_covers bound).endpoint_contains 1 0
  rw [uncertain_endpoint_window] at contains
  simpa [ObservationWindow.Contains] using contains

private def signedField : AffineField 2 where
  transport := signed.transport
  initial j := if j = 0 then 1 else -1
  constant j := if j = 0 then -1 else 1
  slope j := if j = 0 then 2 else -2

private theorem signed_covers : signed.Covers signedField := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
    norm_num [signed, signedField, ObservationWindow.exact, ObservationWindow.Contains]

theorem signed_endpoint_thresholds :
    1 / 2 ≤ signedField.value (1 / 8) 0 ∧
      signedField.value (1 / 8) 0 < 3 / 5 ∧ signedField.value (1 / 8) 1 < 0 := by
  obtain ⟨lower, upper, negative⟩ := signed_endpoint_decisions
  refine ⟨?_, ?_, ?_⟩
  · simpa using (signed.endpoint (1 / 8) 0).atOrAbove_sound (1 / 2) _
      (signed_covers.endpoint_contains (1 / 8) 0) lower
  · simpa using (signed.endpoint (1 / 8) 0).below_sound (3 / 5) _
      (signed_covers.endpoint_contains (1 / 8) 0) upper
  · simpa using (signed.endpoint (1 / 8) 1).below_sound 0 _
      (signed_covers.endpoint_contains (1 / 8) 1) negative

end
end Navier.Endpoint.AffineRegressions

/-- info: 'Navier.Endpoint.AffineRegressions.asymmetric_bounds_retain_signed_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.AffineRegressions.asymmetric_bounds_retain_signed_values

/-- info: 'Navier.Endpoint.AffineRegressions.negative_scaling_retains_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.AffineRegressions.negative_scaling_retains_radius

/-- info: 'Navier.Endpoint.AffineRegressions.uncertain_endpoint_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.AffineRegressions.uncertain_endpoint_window

/-- info: 'Navier.Endpoint.AffineRegressions.uncertain_derivative_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.AffineRegressions.uncertain_derivative_caps

/-- info: 'Navier.Endpoint.AffineRegressions.signed_endpoint_decisions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.AffineRegressions.signed_endpoint_decisions

/-- info: 'Navier.Endpoint.AffineRegressions.zero_duration_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.AffineRegressions.zero_duration_window

/-- info: 'Navier.Endpoint.AffineRegressions.uncertain_endpoint_contains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.AffineRegressions.uncertain_endpoint_contains

/-- info: 'Navier.Endpoint.AffineRegressions.signed_endpoint_thresholds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.AffineRegressions.signed_endpoint_thresholds
