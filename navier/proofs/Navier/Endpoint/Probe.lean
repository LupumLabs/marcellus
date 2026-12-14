import Navier.Endpoint.Bounds
import Mathlib.Data.NNRat.Defs

/-! Signed linear observations of retained amount fields. -/

namespace Navier.Endpoint

open scoped NNRat

structure Probe (cells : Nat) where
  weight : Fin cells → ℚ
  bound : ℚ≥0
  bounded : ∀ i, |weight i| ≤ bound

/-- The target coefficients may be analytic cell averages. -/
structure CoefficientApproximation {cells : Nat} (probe : Probe cells) (target : Fin cells → ℝ) where
  error : ℚ≥0
  within : ∀ i, |(probe.weight i : ℝ) - target i| ≤ error

noncomputable section

def Probe.observe {cells : Nat} (probe : Probe cells) (field : Fin cells → ℝ) : ℝ :=
  ∑ i, (probe.weight i : ℝ) * field i

def Probe.read {ring : Ring} (probe : Probe ring.cells) (field : Field ring) : ℚ :=
  ∑ i, probe.weight i * field.rational i

theorem Probe.read_cast {ring : Ring} (probe : Probe ring.cells) (field : Field ring) :
    (probe.read field : ℝ) = probe.observe field.real := by
  simp [read, observe, Field.real]

theorem Probe.error {cells : Nat} (probe : Probe cells) (actual reference : Fin cells → ℝ) :
    |probe.observe actual - probe.observe reference| ≤ (probe.bound : ℝ) * distance actual reference := by
  have bounded (i : Fin cells) : |(probe.weight i : ℝ)| ≤ (probe.bound : ℝ) := by
    exact_mod_cast probe.bounded i
  calc
    |probe.observe actual - probe.observe reference| =
        |∑ i, (probe.weight i : ℝ) * (actual i - reference i)| := by
      simp only [observe, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |(probe.weight i : ℝ) * (actual i - reference i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (probe.bound : ℝ) * |actual i - reference i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (bounded i) (abs_nonneg _)
    _ = (probe.bound : ℝ) * distance actual reference := by
      rw [distance, Finset.mul_sum]

def Probe.inventory (cells : Nat) : Probe cells :=
  ⟨fun _ => 1, 1, by intro i; norm_num⟩

theorem Probe.inventory_observe {cells : Nat} (field : Fin cells → ℝ) :
    (Probe.inventory cells).observe field = ∑ i, field i := by
  simp [inventory, observe]

def Probe.single {cells : Nat} (cell : Fin cells) (coefficient : ℚ) : Probe cells where
  weight i := if i = cell then coefficient else 0
  bound := ⟨|coefficient|, abs_nonneg _⟩
  bounded i := by
    split_ifs <;> simp

theorem Probe.single_observe {cells : Nat} (cell : Fin cells) (coefficient : ℚ)
    (field : Fin cells → ℝ) :
    (Probe.single cell coefficient).observe field = (coefficient : ℝ) * field cell := by
  simp only [single, observe]
  simp_rw [apply_ite (fun value : ℚ => (value : ℝ)), ite_mul]
  simp

/-- Coefficient error is charged against the reference's amount. -/
theorem Probe.coefficient_error {cells : Nat} (probe : Probe cells) (target : Fin cells → ℝ)
    (coefficients : CoefficientApproximation probe target) (field : Fin cells → ℝ)
    (nonnegative : ∀ i, 0 ≤ field i) :
    |probe.observe field - ∑ i, target i * field i| ≤
      (coefficients.error : ℝ) * ∑ i, field i := by
  calc
    |probe.observe field - ∑ i, target i * field i| =
        |∑ i, ((probe.weight i : ℝ) - target i) * field i| := by
      simp only [observe, sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |((probe.weight i : ℝ) - target i) * field i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (coefficients.error : ℝ) * field i := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (nonnegative i)]
      exact mul_le_mul_of_nonneg_right (coefficients.within i) (nonnegative i)
    _ = (coefficients.error : ℝ) * ∑ i, field i := (Finset.mul_sum _ _ _).symm

/-- Evaluation error belongs to this probe on this retained field. -/
structure Reading {ring : Ring} (probe : Probe ring.cells) (field : Field ring) where
  value : ℚ
  error : ℚ≥0
  within : |(value : ℝ) - probe.observe field.real| ≤ error

def Reading.exact {ring : Ring} (probe : Probe ring.cells) (field : Field ring) : Reading probe field where
  value := probe.read field
  error := 0
  within := by rw [probe.read_cast]; simp

theorem Reading.transfer {ring : Ring} {probe : Probe ring.cells} {field : Field ring}
    (reading : Reading probe field) (reference : State ring) (radius : ℝ)
    (within : distance field.real reference ≤ radius) :
    |(reading.value : ℝ) - probe.observe reference| ≤
      (reading.error : ℝ) + (probe.bound : ℝ) * radius := by
  exact (abs_sub_le (reading.value : ℝ) (probe.observe field.real) (probe.observe reference)).trans
    (add_le_add reading.within ((probe.error field.real reference).trans
      (mul_le_mul_of_nonneg_left within (by exact_mod_cast probe.bound.property))))

/-- Coefficient error is separate from field and readout error. -/
theorem Reading.transfer_coefficients {ring : Ring} {probe : Probe ring.cells} {field : Field ring}
    (reading : Reading probe field) (target : Fin ring.cells → ℝ)
    (coefficients : CoefficientApproximation probe target) (reference : State ring)
    (nonnegative : ∀ i, 0 ≤ reference i) (radius : ℝ)
    (within : distance field.real reference ≤ radius) :
    |(reading.value : ℝ) - ∑ i, target i * reference i| ≤
      (reading.error : ℝ) + (probe.bound : ℝ) * radius +
        (coefficients.error : ℝ) * ∑ i, reference i := by
  exact (abs_sub_le (reading.value : ℝ) (probe.observe reference) (∑ i, target i * reference i)).trans
    (add_le_add (reading.transfer reference radius within)
      (probe.coefficient_error target coefficients reference nonnegative))

end
end Navier.Endpoint

/-- info: 'Navier.Endpoint.Probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Probe

/-- info: 'Navier.Endpoint.Probe.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Probe.observe

/-- info: 'Navier.Endpoint.Probe.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Probe.read

/-- info: 'Navier.Endpoint.Probe.read_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Probe.read_cast

/-- info: 'Navier.Endpoint.Probe.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Probe.error

/-- info: 'Navier.Endpoint.Probe.inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Probe.inventory

/-- info: 'Navier.Endpoint.Probe.inventory_observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Probe.inventory_observe

/-- info: 'Navier.Endpoint.Probe.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Probe.single

/-- info: 'Navier.Endpoint.Probe.single_observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Probe.single_observe

/-- info: 'Navier.Endpoint.Probe.coefficient_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Probe.coefficient_error

/-- info: 'Navier.Endpoint.Reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Reading

/-- info: 'Navier.Endpoint.Reading.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Reading.exact

/-- info: 'Navier.Endpoint.Reading.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Reading.transfer

/-- info: 'Navier.Endpoint.Reading.transfer_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Reading.transfer_coefficients

/-- info: 'Navier.Endpoint.CoefficientApproximation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.CoefficientApproximation
