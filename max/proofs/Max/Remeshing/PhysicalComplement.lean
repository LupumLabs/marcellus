import Max.Whitney.ProjectedResidual

/-! A change of field mass with the gradient range fixed changes the complement
by a gradient. The cross block of the mass defect controls its energy. -/

namespace Max.PhysicalComplement

open Matrix Max.MixedPairing Max.ProjectedResidual

set_option autoImplicit false

variable {X : Type*} [Fintype X]

/-- Both factorizations and both reproduction checks identify the same admitted
gradient range, including when the gradient columns are dependent. -/
theorem range_checks_of_gradient_factorization {K S : Type*} [Semiring K] [Fintype S]
    (gradient : Matrix X S K) (physical applied : Matrix X X K)
    (physicalFactor appliedFactor : Matrix S X K)
    (physical_factored : physical = gradient * physicalFactor)
    (applied_factored : applied = gradient * appliedFactor)
    (physical_fixes : physical * gradient = gradient)
    (applied_fixes : applied * gradient = gradient) :
    physical * applied = applied ∧ applied * physical = physical := by
  constructor
  · calc
      physical * applied = physical * (gradient * appliedFactor) :=
        congrArg (fun p => physical * p) applied_factored
      _ = gradient * appliedFactor := by rw [← Matrix.mul_assoc, physical_fixes]
      _ = applied := applied_factored.symm
  · calc
      applied * physical = applied * (gradient * physicalFactor) :=
        congrArg (fun p => applied * p) physical_factored
      _ = gradient * physicalFactor := by rw [← Matrix.mul_assoc, applied_fixes]
      _ = physical := physical_factored.symm

private theorem idempotent_of_range_checks (physical applied : Matrix X X ℝ)
    (physical_fixes : physical * applied = applied)
    (applied_fixes : applied * physical = physical) : physical * physical = physical := by
  calc
    physical * physical = physical * (applied * physical) := by rw [applied_fixes]
    _ = physical := by rw [← Matrix.mul_assoc, physical_fixes, applied_fixes]

private theorem mixed_pullback (metric left right : Matrix X X ℝ) (i e : X → ℝ) :
    mixed (leftᵀ * metric * right) i e = mixed metric (left *ᵥ i) (right *ᵥ e) := by
  simp only [mixed]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem energy_smul (scale : ℝ) (metric : Matrix X X ℝ) (e : X → ℝ) :
    energy (scale • metric) e = scale * energy metric e := by
  simp only [energy, mixed, smul_mulVec, dotProduct_smul, smul_eq_mul]

variable [DecidableEq X]

/-- The applied complement error takes values in the gradient range and acts
only on the original physical complement. -/
theorem complement_error_range_checks (physical applied : Matrix X X ℝ)
    (physical_fixes : physical * applied = applied)
    (applied_fixes : applied * physical = physical) :
    let q := 1 - physical
    let error := (1 - applied) - q
    physical * error = error ∧ error * q = error ∧ error * physical = 0 := by
  dsimp only
  have difference : (1 - applied) - (1 - physical) = physical - applied := by abel
  have idempotent := idempotent_of_range_checks physical applied physical_fixes applied_fixes
  rw [difference]
  have kills : (physical - applied) * physical = 0 := by
    rw [Matrix.sub_mul, idempotent, applied_fixes, sub_self]
  exact ⟨by rw [Matrix.mul_sub, idempotent, physical_fixes],
    by rw [Matrix.mul_sub, Matrix.mul_one, kills, sub_zero], kills⟩

/-- The approximate metric applied to the error on the gradient block equals
the negative cross block of the mass defect on the true complement. -/
theorem complement_error_cross_block (volume approximate physical applied : Matrix X X ℝ)
    (physical_fixes : physical * applied = applied)
    (applied_fixes : applied * physical = physical)
    (physical_adjoint : physicalᵀ * volume = volume * physical)
    (applied_adjoint : appliedᵀ * approximate = approximate * applied) :
    let q := 1 - physical
    let error := (1 - applied) - q
    physicalᵀ * approximate * error = -(physicalᵀ * (approximate - volume) * q) := by
  dsimp only
  have idempotent := idempotent_of_range_checks physical applied physical_fixes applied_fixes
  have approximate_reproduces : physicalᵀ * approximate = physicalᵀ * approximate * applied := by
    calc
      physicalᵀ * approximate = (applied * physical)ᵀ * approximate := by rw [applied_fixes]
      _ = _ := by rw [Matrix.transpose_mul, Matrix.mul_assoc, applied_adjoint, ← Matrix.mul_assoc]
  have approximate_orthogonal : physicalᵀ * approximate * (1 - applied) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← approximate_reproduces, sub_self]
  have physical_orthogonal : physicalᵀ * volume * (1 - physical) = 0 := by
    rw [physical_adjoint, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, idempotent, sub_self]
  rw [Matrix.mul_sub, approximate_orthogonal, zero_sub, Matrix.mul_sub physicalᵀ, Matrix.sub_mul,
    physical_orthogonal, sub_zero]

/-- The physical squared error is at most `defectSq / lowerScale ^ 2` times the
input energy of the original complement. The gradient block uses the physical
volume metric. The complementary block can use the volume or graph metric. -/
theorem complement_error_energy_bound (fieldMetric volume approximate physical applied : Matrix X X ℝ)
    (lowerScale defectSq : ℝ)
    (physical_fixes : physical * applied = applied)
    (applied_fixes : applied * physical = physical)
    (physical_adjoint : physicalᵀ * volume = volume * physical)
    (applied_adjoint : appliedᵀ * approximate = approximate * applied)
    (volume_nonnegative : QuadraticNonnegative volume)
    (field_nonnegative : QuadraticNonnegative fieldMetric)
    (lower_positive : 0 < lowerScale) (defect_nonnegative : 0 ≤ defectSq)
    (gradient_lower : EnergyLe (lowerScale • (physicalᵀ * volume * physical))
      (physicalᵀ * approximate * physical))
    (cross_bound : UniformBound (physicalᵀ * (approximate - volume) * (1 - physical))
      (physicalᵀ * volume * physical) ((1 - physical)ᵀ * fieldMetric * (1 - physical)) defectSq) :
    let q := 1 - physical
    let error := (1 - applied) - q
    EnergyLe (errorᵀ * volume * error) ((defectSq / lowerScale ^ 2) • (qᵀ * fieldMetric * q)) := by
  dsimp only
  let q := 1 - physical
  let d := (1 - applied) - q
  intro e
  let err := d *ᵥ e
  have gradient_error : physical * d = d :=
    (complement_error_range_checks physical applied physical_fixes applied_fixes).1
  have fixed : physical *ᵥ err = err := by
    change physical *ᵥ (d *ᵥ e) = d *ᵥ e
    rw [mulVec_mulVec, gradient_error]
  have lower : lowerScale * energy volume err ≤ energy approximate err := by
    simpa only [energy_smul, energy, mixed_pullback, fixed] using gradient_lower err
  have cross_matrix : physicalᵀ * approximate * d = -(physicalᵀ * (approximate - volume) * q) :=
    complement_error_cross_block volume approximate physical applied physical_fixes applied_fixes
      physical_adjoint applied_adjoint
  have cross_action : mixed (physicalᵀ * (approximate - volume) * q) err e =
      -energy approximate err := by
    calc
      _ = -mixed (-(physicalᵀ * (approximate - volume) * q)) err e := by
        simp only [mixed, neg_mulVec, dotProduct_neg, neg_neg]
      _ = _ := by rw [← cross_matrix, mixed_pullback, fixed]
  have squared_defect := cross_bound err e
  rw [cross_action, neg_sq] at squared_defect
  simp only [energy, mixed_pullback, fixed] at squared_defect
  simp only [energy_smul, energy, mixed_pullback]
  change energy volume err ≤ (defectSq / lowerScale ^ 2) * energy fieldMetric (q *ᵥ e)
  by_cases zero : energy volume err = 0
  · rw [zero]
    exact mul_nonneg (div_nonneg defect_nonnegative (sq_nonneg _)) (field_nonnegative _)
  have err_positive := lt_of_le_of_ne (volume_nonnegative err) (Ne.symm zero)
  have squared_lower := pow_le_pow_left₀ (mul_nonneg lower_positive.le err_positive.le) lower 2
  have cancelled : energy volume err * (energy volume err * lowerScale ^ 2) ≤
      energy volume err * (defectSq * energy fieldMetric (q *ᵥ e)) := calc
    _ = (lowerScale * energy volume err) ^ 2 := by ring
    _ ≤ (energy approximate err) ^ 2 := squared_lower
    _ ≤ defectSq * energy volume err * energy fieldMetric (q *ᵥ e) := squared_defect
    _ = _ := by ring
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (pow_pos lower_positive 2)).2 (le_of_mul_le_mul_left cancelled err_positive)

variable {I : Type*} [Fintype I]

/-- Bound the projection term in `projected_storage_error_decomposition` in
the physical graph metric. Conservation removes the reference action on the
error gradient. The projection term vanishes on the original gradient block. -/
theorem storage_projection_error_bound (reference mask : Matrix I X ℝ)
    (currentMetric : Matrix I I ℝ) (graph volume approximate physical applied : Matrix X X ℝ)
    (lowerScale defectSq maskSq : ℝ)
    (physical_fixes : physical * applied = applied)
    (applied_fixes : applied * physical = physical)
    (physical_adjoint : physicalᵀ * volume = volume * physical)
    (applied_adjoint : appliedᵀ * approximate = approximate * applied)
    (current_nonnegative : QuadraticNonnegative currentMetric)
    (volume_nonnegative : QuadraticNonnegative volume) (graph_nonnegative : QuadraticNonnegative graph)
    (lower_positive : 0 < lowerScale) (defect_nonnegative : 0 ≤ defectSq)
    (mask_nonnegative : 0 ≤ maskSq)
    (gradient_lower : EnergyLe (lowerScale • (physicalᵀ * volume * physical))
      (physicalᵀ * approximate * physical))
    (cross_bound : UniformBound (physicalᵀ * (approximate - volume) * (1 - physical))
      (physicalᵀ * volume * physical) ((1 - physical)ᵀ * graph * (1 - physical)) defectSq)
    (reference_compatible : reference * physical = 0)
    (mask_gradient : ComponentBound mask currentMetric volume physical maskSq) :
    let q := 1 - physical
    let projectionTerm := (reference + mask) * ((1 - applied) - q)
    ComponentBound projectionTerm currentMetric graph q (maskSq * (defectSq / lowerScale ^ 2)) ∧
      projectionTerm * physical = 0 := by
  let q := 1 - physical
  let d := (1 - applied) - q
  change ComponentBound ((reference + mask) * d) currentMetric graph q
      (maskSq * (defectSq / lowerScale ^ 2)) ∧ ((reference + mask) * d) * physical = 0
  have checks := complement_error_range_checks physical applied physical_fixes applied_fixes
  obtain ⟨gradient_error, complement_input, zero_gradient⟩ := checks
  have reference_zero : reference * d = 0 := by
    calc
      reference * d = reference * (physical * d) := by rw [gradient_error]
      _ = 0 := by rw [← Matrix.mul_assoc, reference_compatible, Matrix.zero_mul]
  rw [Matrix.add_mul, reference_zero, zero_add]
  refine ⟨(component_bound_iff _ _ _ _ _).mpr ?_, ?_⟩
  · intro i e
    have err_in_gradient : physical *ᵥ (d *ᵥ e) = d *ᵥ e := by
      rw [mulVec_mulVec, gradient_error]
    have mask_test := (component_bound_iff _ _ _ _ _).mp mask_gradient i (d *ᵥ e)
    rw [err_in_gradient] at mask_test
    have graph_bound : energy volume (d *ᵥ e) ≤
        (defectSq / lowerScale ^ 2) * energy graph (q *ᵥ e) := by
      have checked := complement_error_energy_bound graph volume approximate physical applied
        lowerScale defectSq physical_fixes applied_fixes physical_adjoint applied_adjoint
        volume_nonnegative graph_nonnegative lower_positive defect_nonnegative gradient_lower
        cross_bound e
      simpa only [energy_smul, energy, mixed_pullback] using checked
    have applied_action : mixed (mask * d) i (q *ᵥ e) = mixed mask i (d *ᵥ e) := by
      simp only [mixed, mulVec_mulVec, Matrix.mul_assoc]
      rw [show d * q = d from complement_input]
    rw [applied_action]
    calc
      _ ≤ maskSq * energy currentMetric i * energy volume (d *ᵥ e) := mask_test
      _ ≤ maskSq * energy currentMetric i *
          ((defectSq / lowerScale ^ 2) * energy graph (q *ᵥ e)) :=
        mul_le_mul_of_nonneg_left graph_bound (mul_nonneg mask_nonnegative (current_nonnegative i))
      _ = _ := by ring
  · rw [Matrix.mul_assoc, zero_gradient, Matrix.mul_zero]

end Max.PhysicalComplement

/-- info: 'Max.PhysicalComplement.complement_error_cross_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PhysicalComplement.complement_error_cross_block

/-- info: 'Max.PhysicalComplement.complement_error_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PhysicalComplement.complement_error_energy_bound

/-- info: 'Max.PhysicalComplement.storage_projection_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PhysicalComplement.storage_projection_error_bound
