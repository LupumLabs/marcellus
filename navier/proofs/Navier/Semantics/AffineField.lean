import Navier.Semantics.FieldSampling

/-! Exact affine forcing without inverting the conservative generator. -/

namespace Navier.Semantics

open HybridModel FieldSampling

noncomputable section

structure AffineField (cells : ℕ) where
  transport : Coefficients
  initial : Field cells
  constant : Field cells
  slope : Field cells

namespace AffineField

variable {cells : ℕ}

theorem evolve_derivative (c : Coefficients) (r : Field cells) (t : ℝ) :
    HasDerivAt (fun u => evolve c u r) (evolve c t (generator cells c r)) t := by
  let evaluation := ContinuousLinearMap.apply ℝ (Field cells) r
  have derivative := evaluation.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (generator cells c) t)
  rw [← evolve_generator]
  exact derivative.congr_deriv (by
    simp only [evaluation, ContinuousLinearMap.apply_apply, mul_apply_eq_comp]
    rfl)

private theorem evolve_continuous (c : Coefficients) (r : Field cells) :
    Continuous (fun t => evolve c t r) :=
  continuous_iff_continuousAt.mpr fun t => (evolve_derivative c r t).continuousAt

def primitive (c : Coefficients) (r : Field cells) (t : ℝ) : Field cells :=
  ∫ u in (0 : ℝ)..t, evolve c u r

theorem primitive_derivative (c : Coefficients) (r : Field cells) (t : ℝ) :
    HasDerivAt (primitive c r) (evolve c t r) t := by
  have continuous := evolve_continuous c r
  exact intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable 0 t)
    continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt

theorem primitive_continuous (c : Coefficients) (r : Field cells) :
    Continuous (primitive c r) :=
  continuous_iff_continuousAt.mpr fun t => (primitive_derivative c r t).continuousAt

theorem generator_primitive (c : Coefficients) (r : Field cells) (t : ℝ) :
    generator cells c (primitive c r t) = evolve c t r - r := by
  rw [primitive, ← (generator cells c).intervalIntegral_comp_comm
    ((evolve_continuous c r).intervalIntegrable 0 t)]
  simp_rw [evolve_generator]
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => evolve_derivative c r u)
    ((evolve_continuous c (generator cells c r)).intervalIntegrable 0 t)
  simpa [evolve_zero] using integral

def secondPrimitive (c : Coefficients) (r : Field cells) (t : ℝ) : Field cells :=
  ∫ u in (0 : ℝ)..t, primitive c r u

theorem secondPrimitive_derivative (c : Coefficients) (r : Field cells) (t : ℝ) :
    HasDerivAt (secondPrimitive c r) (primitive c r t) t := by
  have continuous := primitive_continuous c r
  exact intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable 0 t)
    continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt

theorem generator_secondPrimitive (c : Coefficients) (r : Field cells) (t : ℝ) :
    generator cells c (secondPrimitive c r t) = primitive c r t - t • r := by
  rw [secondPrimitive, ← (generator cells c).intervalIntegral_comp_comm
    ((primitive_continuous c r).intervalIntegrable 0 t)]
  simp_rw [generator_primitive]
  rw [intervalIntegral.integral_sub ((evolve_continuous c r).intervalIntegrable 0 t)
    (continuous_const.intervalIntegrable 0 t), intervalIntegral.integral_const, sub_zero]
  rfl

def initialDerivative (p : AffineField cells) : Field cells :=
  generator cells p.transport p.initial + p.constant

def initialSecond (p : AffineField cells) : Field cells :=
  generator cells p.transport p.initialDerivative + p.slope

def value (p : AffineField cells) (t : ℝ) : Field cells :=
  p.initial + primitive p.transport p.initialDerivative t + secondPrimitive p.transport p.slope t

def first (p : AffineField cells) (t : ℝ) : Field cells :=
  evolve p.transport t p.initialDerivative + primitive p.transport p.slope t

def second (p : AffineField cells) (t : ℝ) : Field cells :=
  evolve p.transport t p.initialSecond

theorem value_zero (p : AffineField cells) : p.value 0 = p.initial := by
  simp [value, primitive, secondPrimitive]

theorem value_derivative (p : AffineField cells) (t : ℝ) :
    HasDerivAt p.value (p.first t) t := by
  convert!
    ((primitive_derivative p.transport p.initialDerivative t).const_add p.initial).add
      (secondPrimitive_derivative p.transport p.slope t) using 1

theorem first_derivative (p : AffineField cells) (t : ℝ) :
    HasDerivAt p.first (p.second t) t := by
  convert!
    (evolve_derivative p.transport p.initialDerivative t).add
      (primitive_derivative p.transport p.slope t) using 1
  simp [second, initialSecond, evolve, map_add]

theorem first_eq_rhs (p : AffineField cells) (t : ℝ) :
    p.first t = generator cells p.transport (p.value t) + p.constant + t • p.slope := by
  simp only [value, map_add, generator_primitive, generator_secondPrimitive, first,
    initialDerivative]
  abel

theorem primitive_norm (c : Coefficients) (r : Field cells) {t : ℝ} (time : 0 ≤ t) :
    ‖primitive c r t‖ ≤ t * ‖r‖ := by
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (C := ‖r‖) (f := fun u => evolve c u r) (fun u hu => evolve_norm c
      (by rw [Set.uIoc_of_le time] at hu; exact hu.1.le) r)
  simpa [primitive, abs_of_nonneg time, mul_comm] using bound

theorem first_norm (p : AffineField cells) {t h : ℝ} (time : t ∈ Set.Icc 0 h) :
    ‖p.first t‖ ≤ ‖p.initialDerivative‖ + h * ‖p.slope‖ := by
  exact (norm_add_le _ _).trans ((add_le_add (evolve_norm p.transport time.1 _)
    (primitive_norm p.transport p.slope time.1)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right time.2 (norm_nonneg _))))

theorem second_norm (p : AffineField cells) {t : ℝ} (time : 0 ≤ t) :
    ‖p.second t‖ ≤ ‖p.initialSecond‖ := evolve_norm p.transport time _

theorem sample_derivative (p : AffineField cells) (w : Field cells) (t : ℝ) :
    HasDerivAt (fun u => sample w (p.value u)) (sample w (p.first t)) t := by
  simpa [sample] using HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((ContinuousLinearMap.proj j).hasFDerivAt.comp_hasDerivAt t
      (p.value_derivative t)).const_mul (w j)

theorem sample_second (p : AffineField cells) (w : Field cells) (t : ℝ) :
    HasDerivAt (fun u => sample w (p.first u)) (sample w (p.second t)) t := by
  simpa [sample] using HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((ContinuousLinearMap.proj j).hasFDerivAt.comp_hasDerivAt t
      (p.first_derivative t)).const_mul (w j)

theorem sample_first_bound (p : AffineField cells) {w : Field cells}
    (nonneg : ∀ j, 0 ≤ w j) (total : ∑ j, w j = 1) {t h : ℝ}
    (time : t ∈ Set.Icc 0 h) :
    |sample w (p.first t)| ≤ ‖p.initialDerivative‖ + h * ‖p.slope‖ :=
  (sample_norm nonneg total _).trans (p.first_norm time)

theorem sample_second_bound (p : AffineField cells) {w : Field cells}
    (nonneg : ∀ j, 0 ≤ w j) (total : ∑ j, w j = 1) {t : ℝ} (time : 0 ≤ t) :
    |sample w (p.second t)| ≤ ‖p.initialSecond‖ :=
  (sample_norm nonneg total _).trans (p.second_norm time)

end AffineField
end
end Navier.Semantics

/-- info: 'Navier.Semantics.AffineField.primitive_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.primitive_derivative

/-- info: 'Navier.Semantics.AffineField.generator_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.generator_primitive

/-- info: 'Navier.Semantics.AffineField.generator_secondPrimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.generator_secondPrimitive

/-- info: 'Navier.Semantics.AffineField.value_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.value_zero

/-- info: 'Navier.Semantics.AffineField.value_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.value_derivative

/-- info: 'Navier.Semantics.AffineField.first_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.first_derivative

/-- info: 'Navier.Semantics.AffineField.first_eq_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.first_eq_rhs

/-- info: 'Navier.Semantics.AffineField.first_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.first_norm

/-- info: 'Navier.Semantics.AffineField.second_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.second_norm

/-- info: 'Navier.Semantics.AffineField.sample_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.sample_derivative

/-- info: 'Navier.Semantics.AffineField.sample_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.sample_second

/-- info: 'Navier.Semantics.AffineField.sample_first_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.sample_first_bound

/-- info: 'Navier.Semantics.AffineField.sample_second_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.sample_second_bound

/-- info: 'Navier.Semantics.AffineField.evolve_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.AffineField.evolve_derivative
