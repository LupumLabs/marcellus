import Navier.TractionCap.Witness

/-! Whole emitted calls exercise acceptance, malformed refusal, strict tolerance
equality, and the radius accessor. These examples do not assert physical admission. -/

open Aeneas Aeneas.Std Result WP NavierTractionCapSource
open Navier.TractionCap.Arithmetic Navier.TractionCap.Numeric
open Navier.SourceProofs.Inventory

namespace Navier.TractionCap.Regressions

abbrev unitRatio : RawRatio := ⟨1#u64, 1#u64⟩
abbrev zeroRatio : RawRatio := ⟨0#u64, 1#u64⟩

def zeroInput (tolerance : RawRatio) : StationaryWitness :=
  ⟨⟨unitRatio, unitRatio, unitRatio, unitRatio, unitRatio⟩,
    zeroRatio, zeroRatio, unitRatio, zeroRatio, zeroRatio, unitRatio,
    zeroRatio, unitRatio, zeroRatio, tolerance⟩

private theorem at_least_accept (a b : Natural) (stage : free_surface.traction_cap.Stage)
    (ordered : denote b ≤ denote a) :
    free_surface.traction_cap.at_least a b stage = ok (.Ok ()) := by
  obtain ⟨order, called, meaning⟩ := spec_imp_exists (compare_spec a b)
  unfold free_surface.traction_cap.at_least
  rw [called, bind_tc_ok]
  cases order with
  | lt => change denote a < denote b at meaning; omega
  | eq => rfl
  | gt => rfl

private theorem initial_call (tolerance : RawRatio) :
    free_surface.traction_cap.initial_power (zeroInput tolerance) = ok (.Ok ()) := by
  have total : free_surface.traction_cap.initial_power (zeroInput tolerance)
      ⦃ reply => reply = .Ok () ⦄ := by
    unfold free_surface.traction_cap.initial_power
    step with product_exact_spec as ⟨left, reply, same, left_value⟩
    simp only [same, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with product_exact_spec as ⟨right, reply, same, right_value⟩
    simp only [same, bind_tc_ok]
    simp [productPrefix, Array.make, zeroInput] at left_value right_value
    rw [at_least_accept left right .InitialPower (by omega)]
    rfl
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

private theorem cap_call (tolerance : RawRatio) :
    free_surface.traction_cap.cap_forcing (zeroInput tolerance) = ok (.Ok ()) := by
  have total : free_surface.traction_cap.cap_forcing (zeroInput tolerance)
      ⦃ reply => reply = .Ok () ⦄ := by
    unfold free_surface.traction_cap.cap_forcing
    step with product_exact_spec as ⟨left, reply, same, left_value⟩
    simp only [same, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with product_exact_spec as ⟨right, reply, same, right_value⟩
    simp only [same, bind_tc_ok]
    simp [productPrefix, Array.make, zeroInput] at left_value right_value
    rw [at_least_accept left right .CapForcing (by omega)]
    rfl
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

private theorem radius_call (tolerance : RawRatio) :
    free_surface.traction_cap.radius (zeroInput tolerance) = ok (.Ok ()) := by
  have total : free_surface.traction_cap.radius (zeroInput tolerance)
      ⦃ reply => reply = .Ok () ⦄ := by
    unfold free_surface.traction_cap.radius
    step with product_exact_spec as ⟨left, reply, same, left_value⟩
    simp only [same, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with product_exact_spec as ⟨first, reply, same, first_value⟩
    simp only [same, bind_tc_ok]
    step with product_exact_spec as ⟨second, reply, same, second_value⟩
    simp only [same, bind_tc_ok]
    step with product_exact_spec as ⟨third, reply, same, third_value⟩
    simp only [same, bind_tc_ok]
    step with product_exact_spec as ⟨fourth, reply, same, fourth_value⟩
    simp only [same, bind_tc_ok]
    simp [productPrefix, Array.make, zeroInput] at left_value first_value second_value third_value fourth_value
    obtain ⟨sum1, sum1_call, sum1_value⟩ := add_exact first second .Radius (by
      rw [first_value, second_value]; decide)
    rw [sum1_call, bind_tc_ok]
    simp only [bind_tc_ok]
    obtain ⟨sum2, sum2_call, sum2_value⟩ := add_exact sum1 third .Radius (by
      rw [sum1_value, first_value, second_value, third_value]; decide)
    rw [sum2_call, bind_tc_ok]
    simp only [bind_tc_ok]
    obtain ⟨sum3, sum3_call, sum3_value⟩ := add_exact sum2 fourth .Radius (by
      rw [sum2_value, sum1_value, first_value, second_value, third_value, fourth_value]; decide)
    rw [sum3_call, bind_tc_ok]
    simp only [bind_tc_ok]
    rw [at_least_accept left sum3 .Radius (by omega)]
    rfl
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

private theorem height_call (tolerance : RawRatio) :
    free_surface.traction_cap.height (zeroInput tolerance) = ok (.Ok ()) := by
  have total : free_surface.traction_cap.height (zeroInput tolerance)
      ⦃ reply => reply = .Ok () ⦄ := by
    unfold free_surface.traction_cap.height
    step with product_exact_spec as ⟨left, reply, same, left_value⟩
    simp only [same, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with product_exact_spec as ⟨right, reply, same, right_value⟩
    simp only [same, bind_tc_ok]
    simp [productPrefix, Array.make, zeroInput] at left_value right_value
    rw [at_least_accept left right .Height (by omega)]
    rfl
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

theorem source_success : free_surface.traction_cap.check_stationary (zeroInput unitRatio) =
    ok (.Ok ⟨zeroInput unitRatio, .BelowTolerance⟩) := by
  simp only [free_surface.traction_cap.check_stationary,
    initial_call, cap_call, radius_call, height_call, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem source_refusal :
    free_surface.traction_cap.check_stationary
      { zeroInput unitRatio with «parameters» :=
        { (zeroInput unitRatio).«parameters» with depth := ⟨1#u64, 0#u64⟩ } } =
      ok (.Err (.ZeroDenominator .Depth)) := rfl

theorem source_tolerance_equality : free_surface.traction_cap.check_stationary (zeroInput zeroRatio) =
    ok (.Ok ⟨zeroInput zeroRatio, .Inconclusive⟩) := by
  simp only [free_surface.traction_cap.check_stationary,
    initial_call, cap_call, radius_call, height_call, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem source_radius_getter :
    ∃ out, free_surface.traction_cap.check_stationary (zeroInput unitRatio) = ok (.Ok out) ∧
      free_surface.traction_cap.Checked.radius_upper out = ok zeroRatio := by
  exact ⟨⟨zeroInput unitRatio, .BelowTolerance⟩, source_success, rfl⟩

end Navier.TractionCap.Regressions

/-- info: 'Navier.TractionCap.Regressions.source_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Regressions.source_success
/-- info: 'Navier.TractionCap.Regressions.source_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Regressions.source_refusal
/-- info: 'Navier.TractionCap.Regressions.source_tolerance_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Regressions.source_tolerance_equality
/-- info: 'Navier.TractionCap.Regressions.source_radius_getter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Regressions.source_radius_getter
