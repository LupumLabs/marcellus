import Max.Remeshing.IndependentSlabGeometry

/-! The edge field samples its vertical mode at its own inverse chart. A
replacement of that inverse changes the work on each physical overlap piece. -/

namespace Max.HeightDependentSlabGeometry

open MeasureTheory Set Matrix
open Max.IndependentSlabGeometry (Point Vector3 current currentChart fieldChart currentHeight
  fieldHeight fieldSlope fieldPiola fieldPiola_coordinates current_coordinates intersection
  intersectionLeft intersectionRight intersection_partition intersection_integrable_of_continuous
  integral_intersection_partition integral_intersection_left_xz integral_intersection_right_xz
  integral_intersection_left integral_intersection_right)
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def referenceField (e : Fin 2 → ℝ) (p : Point) : Vector3 := !₂[e 0, 0, e 1 * p.2.2]

def field (e : Fin 2 → ℝ) (p : Point) : Vector3 :=
  let q := fieldChart.symm p
  fieldPiola (fieldSlope q.1) (referenceField e q)

/-- This reconstruction replaces the reference basis evaluation and keeps the field Piola transform. -/
def fieldUsingCurrentInverse (e : Fin 2 → ℝ) (p : Point) : Vector3 :=
  let q := fieldChart.symm p
  fieldPiola (fieldSlope q.1) (referenceField e (currentChart.symm p))

theorem field_coordinates (e : Fin 2 → ℝ) (p : Point) :
    field e p = !₂[e 0 - fieldSlope p.1 * (e 1 * (p.2.2 - fieldHeight p.1)), 0,
      e 1 * (p.2.2 - fieldHeight p.1)] := by
  simp [field, referenceField, fieldPiola_coordinates,
    Max.IndependentSlabGeometry.fieldChart_symm_apply]

theorem field_using_current_inverse_coordinates (e : Fin 2 → ℝ) (p : Point) :
    fieldUsingCurrentInverse e p = !₂[e 0 - fieldSlope p.1 * (e 1 * (p.2.2 - currentHeight p.1)), 0,
      e 1 * (p.2.2 - currentHeight p.1)] := by
  simp [fieldUsingCurrentInverse, referenceField, fieldPiola_coordinates,
    Max.IndependentSlabGeometry.currentChart_symm_apply, Max.IndependentSlabGeometry.fieldChart_symm_apply]

theorem field_inverse_difference (e : Fin 2 → ℝ) (p : Point) :
    fieldUsingCurrentInverse e p - field e p =
      !₂[-fieldSlope p.1 * e 1 * (p.1 ^ 3 / 2), 0, e 1 * (p.1 ^ 3 / 2)] := by
  rw [field_using_current_inverse_coordinates, field_coordinates]
  ext k
  fin_cases k <;>
    simp [PiLp.sub_apply, currentHeight, fieldHeight, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;>
    ring

theorem pairing_at_reference_height (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) (t : ℝ) :
    ⟪current i p, !₂[e 0 - fieldSlope p.1 * (e 1 * t), 0, e 1 * t]⟫_ℝ =
      i 0 * (e 0 - (3 / 2) * e 1 * p.1 ^ 2 * t) := by
  rw [current_coordinates, PiLp.inner_apply, Fin.sum_univ_three]
  simp [fieldSlope, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

theorem pairing_density (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) :
    ⟪current i p, field e p⟫_ℝ = i 0 * (e 0 - (3 / 2) * e 1 * p.1 ^ 2 * (p.2.2 - fieldHeight p.1)) := by
  rw [field_coordinates, pairing_at_reference_height]

theorem pairing_using_current_inverse_density (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) :
    ⟪current i p, fieldUsingCurrentInverse e p⟫_ℝ =
      i 0 * (e 0 - (3 / 2) * e 1 * p.1 ^ 2 * (p.2.2 - currentHeight p.1)) := by
  rw [field_using_current_inverse_coordinates, pairing_at_reference_height]

theorem inverse_pairing_difference (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (p : Point) :
    ⟪current i p, fieldUsingCurrentInverse e p⟫_ℝ - ⟪current i p, field e p⟫_ℝ =
      -(3 / 4) * i 0 * e 1 * p.1 ^ 5 := by
  rw [pairing_using_current_inverse_density, pairing_density]
  unfold currentHeight fieldHeight
  ring

theorem pairing_integrable (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    IntegrableOn (fun p : Point => ⟪current i p, field e p⟫_ℝ) intersection := by
  simp_rw [pairing_density]
  apply intersection_integrable_of_continuous
  unfold fieldHeight
  fun_prop

theorem pairing_using_current_inverse_integrable (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    IntegrableOn (fun p : Point => ⟪current i p, fieldUsingCurrentInverse e p⟫_ℝ) intersection := by
  simp_rw [pairing_using_current_inverse_density]
  apply intersection_integrable_of_continuous
  unfold currentHeight
  fun_prop

private def pairingDensity (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x z : ℝ) : ℝ :=
  i 0 * (e 0 - (3 / 2) * e 1 * x ^ 2 * (z - fieldHeight x))

private theorem pairing_density_continuous (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    Continuous (fun p : ℝ × ℝ => pairingDensity i e p.1 p.2) := by
  unfold pairingDensity fieldHeight
  fun_prop

theorem integral_affine (a b lo hi : ℝ) :
    (∫ t in lo..hi, a - b * t) = a * (hi - lo) - b * ((hi ^ 2 - lo ^ 2) / 2) := by
  have constant : IntervalIntegrable (fun _ : ℝ => a) volume lo hi :=
    continuous_const.intervalIntegrable lo hi
  have linear : IntervalIntegrable (fun t : ℝ => b * t) volume lo hi :=
    (continuous_const.mul continuous_id).intervalIntegrable lo hi
  rw [intervalIntegral.integral_sub constant linear, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

private theorem integral_height_density (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (x lo hi : ℝ) :
    (∫ z in lo..hi, pairingDensity i e x z) =
      i 0 * (e 0 * (hi - lo) - (3 / 4) * e 1 * x ^ 2 *
        ((hi - fieldHeight x)^2 - (lo - fieldHeight x)^2)) := by
  unfold pairingDensity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => e 0 - (3 / 2) * e 1 * x ^ 2 * t),
    integral_affine]
  ring

theorem integral_monomials {n : ℕ} (coeff : Fin n → ℝ) (degree : Fin n → ℕ) (lo hi : ℝ) :
    (∫ x in lo..hi, ∑ k : Fin n, coeff k * x ^ degree k) =
      ∑ k : Fin n, coeff k * ((hi ^ (degree k + 1) - lo ^ (degree k + 1)) / ((degree k : ℝ) + 1)) := by
  have term (k : Fin n) : IntervalIntegrable (fun x : ℝ => coeff k * x ^ degree k) volume lo hi :=
    (continuous_const.mul (continuous_id.pow (degree k))).intervalIntegrable lo hi
  rw [intervalIntegral.integral_finsetSum (fun k _ => term k)]
  simp_rw [intervalIntegral.integral_const_mul, integral_pow]

theorem left_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    (∫ p in intersectionLeft, ⟪current i p, field e p⟫_ℝ) =
      i 0 * ((42 / 48) * e 0 - (11 / 48) * e 1) := by
  simp_rw [pairing_density]
  change (∫ p in intersectionLeft, pairingDensity i e p.1 p.2.2) = _
  rw [integral_intersection_left_xz _ (pairing_density_continuous i e)]
  let coeff : Fin 4 → ℝ := ![i 0 * e 0, i 0 * e 0 / 2, -(3 / 4) * i 0 * e 1, (3 / 16) * i 0 * e 1]
  let degree : Fin 4 → ℕ := ![0, 3, 2, 8]
  have inner (x : ℝ) : (∫ z in currentHeight x..(1 + fieldHeight x), pairingDensity i e x z) =
      ∑ k : Fin 4, coeff k * x ^ degree k := by
    rw [integral_height_density]
    norm_num [currentHeight, fieldHeight, coeff, degree, Fin.sum_univ_succ]
    ring
  simp_rw [inner]
  rw [integral_monomials]
  norm_num [coeff, degree, Fin.sum_univ_succ]
  ring

theorem right_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    (∫ p in intersectionRight, ⟪current i p, field e p⟫_ℝ) =
      i 0 * ((42 / 48) * e 0 - (7 / 48) * e 1) := by
  simp_rw [pairing_density]
  change (∫ p in intersectionRight, pairingDensity i e p.1 p.2.2) = _
  rw [integral_intersection_right_xz _ (pairing_density_continuous i e)]
  let coeff : Fin 5 → ℝ :=
    ![i 0 * e 0, -(i 0 * e 0) / 2, -(3 / 4) * i 0 * e 1, (3 / 4) * i 0 * e 1, -(3 / 16) * i 0 * e 1]
  let degree : Fin 5 → ℕ := ![0, 3, 2, 5, 8]
  have inner (x : ℝ) : (∫ z in fieldHeight x..(1 + currentHeight x), pairingDensity i e x z) =
      ∑ k : Fin 5, coeff k * x ^ degree k := by
    rw [integral_height_density]
    norm_num [currentHeight, fieldHeight, coeff, degree, Fin.sum_univ_succ]
    ring
  simp_rw [inner]
  rw [integral_monomials]
  norm_num [coeff, degree, Fin.sum_univ_succ]
  ring

theorem reference_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    (∫ p in intersection, ⟪current i p, field e p⟫_ℝ) =
      i 0 * ((7 / 4) * e 0 - (3 / 8) * e 1) := by
  rw [integral_intersection_partition (pairing_integrable i e), left_action, right_action]
  ring

private theorem integral_inverse_difference (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) (lo hi weight : ℝ) :
    (∫ x in lo..hi, (-(3 / 4) * i 0 * e 1 * x ^ 5) * (1 + weight * x ^ 3)) =
      -(3 / 4) * i 0 * e 1 * ((hi ^ 6 - lo ^ 6) / 6 + weight * ((hi ^ 9 - lo ^ 9) / 9)) := by
  have expanded (x : ℝ) : (-(3 / 4) * i 0 * e 1 * x ^ 5) * (1 + weight * x ^ 3) =
      -(3 / 4) * i 0 * e 1 * (x ^ 5 + weight * x ^ 8) := by ring
  have fifth : IntervalIntegrable (fun x : ℝ => x ^ 5) volume lo hi :=
    (continuous_id.pow 5).intervalIntegrable lo hi
  have eighth : IntervalIntegrable (fun x : ℝ => weight * x ^ 8) volume lo hi :=
    (continuous_const.mul (continuous_id.pow 8)).intervalIntegrable lo hi
  simp_rw [expanded]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add fifth eighth,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num

theorem left_inverse_error (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    (∫ p in intersectionLeft, ⟪current i p, fieldUsingCurrentInverse e p⟫_ℝ) -
      (∫ p in intersectionLeft, ⟪current i p, field e p⟫_ℝ) = i 0 * e 1 / 12 := by
  have correct := pairing_integrable i e
  have wrong := pairing_using_current_inverse_integrable i e
  rw [intersection_partition.1, integrableOn_union] at correct wrong
  rw [← integral_sub wrong.1 correct.1]
  simp_rw [inverse_pairing_difference]
  rw [integral_intersection_left (fun x => -(3 / 4) * i 0 * e 1 * x ^ 5) (by fun_prop)]
  simp_rw [show ∀ x : ℝ, 1 + x ^ 3 / 2 = 1 + (1 / 2) * x ^ 3 from fun x => by ring]
  rw [integral_inverse_difference i e (-1) 0 (1 / 2)]
  norm_num
  ring

theorem right_inverse_error (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    (∫ p in intersectionRight, ⟪current i p, fieldUsingCurrentInverse e p⟫_ℝ) -
      (∫ p in intersectionRight, ⟪current i p, field e p⟫_ℝ) = -(i 0 * e 1 / 12) := by
  have correct := pairing_integrable i e
  have wrong := pairing_using_current_inverse_integrable i e
  rw [intersection_partition.1, integrableOn_union] at correct wrong
  rw [← integral_sub wrong.2 correct.2]
  simp_rw [inverse_pairing_difference]
  rw [integral_intersection_right (fun x => -(3 / 4) * i 0 * e 1 * x ^ 5) (by fun_prop)]
  simp_rw [show ∀ x : ℝ, 1 - x ^ 3 / 2 = 1 + (-1 / 2) * x ^ 3 from fun x => by ring]
  rw [integral_inverse_difference i e 0 1 (-1 / 2)]
  norm_num
  ring

end

end Max.HeightDependentSlabGeometry

/-- info: 'Max.HeightDependentSlabGeometry.field_inverse_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabGeometry.field_inverse_difference

/-- info: 'Max.HeightDependentSlabGeometry.left_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabGeometry.left_action

/-- info: 'Max.HeightDependentSlabGeometry.right_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabGeometry.right_action

/-- info: 'Max.HeightDependentSlabGeometry.reference_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabGeometry.reference_action

/-- info: 'Max.HeightDependentSlabGeometry.left_inverse_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabGeometry.left_inverse_error

/-- info: 'Max.HeightDependentSlabGeometry.right_inverse_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabGeometry.right_inverse_error
