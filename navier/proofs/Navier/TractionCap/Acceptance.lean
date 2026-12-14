import Navier.TractionCap.Witness

/-! Acceptance completeness for the existing emitted stationary checker.
The validity and exact word cross-products are finite arithmetic premises;
no physical interpretation follows from them. The returned decision is exactly
Witness.decision, including equality as Inconclusive.
-/

open Aeneas Aeneas.Std Result WP NavierTractionCapSource
open Navier.TractionCap.Arithmetic Navier.TractionCap.Numeric Navier.TractionCap.Witness
open Navier.SourceProofs.Inventory

namespace Navier.TractionCap.Acceptance

set_option autoImplicit false

noncomputable section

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

private theorem initial_accept (w : StationaryWitness) (cross : InitialCross w) :
    free_surface.traction_cap.initial_power w = ok (.Ok ()) := by
  have total : free_surface.traction_cap.initial_power w ⦃ reply => reply = .Ok () ⦄ := by
    unfold free_surface.traction_cap.initial_power
    step with product_exact_spec as ⟨left, reply, same, left_value⟩
    simp only [same, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with product_exact_spec as ⟨right, reply, same, right_value⟩
    simp only [same, bind_tc_ok]
    simp [productPrefix, Array.make] at left_value right_value
    have ordered : denote right ≤ denote left := by
      calc
        denote right = w.initial_radius.numerator.val ^ 4 * w.initial_power.denominator.val ^ 3 := by
          rw [right_value]; ring
        _ ≤ w.initial_power.numerator.val ^ 3 * w.initial_radius.denominator.val ^ 4 := cross
        _ = denote left := by rw [left_value]; ring
    rw [at_least_accept left right .InitialPower ordered]
    rfl
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

private theorem cap_accept (w : StationaryWitness) (cross : CapCross w) :
    free_surface.traction_cap.cap_forcing w = ok (.Ok ()) := by
  have total : free_surface.traction_cap.cap_forcing w ⦃ reply => reply = .Ok () ⦄ := by
    unfold free_surface.traction_cap.cap_forcing
    step with product_exact_spec as ⟨left, reply, same, left_value⟩
    simp only [same, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with product_exact_spec as ⟨right, reply, same, right_value⟩
    simp only [same, bind_tc_ok]
    simp [productPrefix, Array.make] at left_value right_value
    have ordered : denote right ≤ denote left := by
      calc
        denote right = (w.korn.numerator.val ^ 2 * w.defect_cap.numerator.val ^ 4) *
            (w.cap_forcing.denominator.val ^ 3 * w.«parameters».density.denominator.val *
              w.«parameters».viscosity.denominator.val) := by rw [right_value]; ring
        _ ≤ (w.cap_forcing.numerator.val ^ 3 * w.«parameters».density.numerator.val *
            w.«parameters».viscosity.numerator.val) *
            (w.korn.denominator.val ^ 2 * w.defect_cap.denominator.val ^ 4) := cross
        _ = denote left := by rw [left_value]; ring
    rw [at_least_accept left right .CapForcing ordered]
    rfl
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

private theorem radius_accept (w : StationaryWitness) (cross : RadiusCross w) :
    free_surface.traction_cap.radius w = ok (.Ok ()) := by
  have total : free_surface.traction_cap.radius w ⦃ reply => reply = .Ok () ⦄ := by
    unfold free_surface.traction_cap.radius
    step with product_exact_spec as ⟨left, reply, same, left_value⟩
    simp only [same, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with product_exact_spec as ⟨first, reply, same, first_value⟩
    simp only [same, bind_tc_ok]
    have first_bound : denote first ≤ radix ^ 14 := by
      rw [first_value]
      exact prefix_bound _ _ (by omega)
    step with product_exact_spec as ⟨second, reply, same, second_value⟩
    simp only [same, bind_tc_ok]
    have second_bound : denote second ≤ radix ^ 14 := by
      rw [second_value]
      exact prefix_bound _ _ (by omega)
    step with product_exact_spec as ⟨third, reply, same, third_value⟩
    simp only [same, bind_tc_ok]
    have third_bound : denote third ≤ radix ^ 14 := by
      rw [third_value]
      exact prefix_bound _ _ (by omega)
    step with product_exact_spec as ⟨fourth, reply, same, fourth_value⟩
    simp only [same, bind_tc_ok]
    have fourth_bound : denote fourth ≤ radix ^ 14 := by
      rw [fourth_value]
      exact prefix_bound _ _ (by omega)
    have budget : 4 * radix ^ 14 < capacity := by norm_num [radix, capacity]
    obtain ⟨sum1, sum1_call, sum1_value⟩ := add_exact first second .Radius (by omega)
    rw [sum1_call, bind_tc_ok]
    simp only [bind_tc_ok]
    obtain ⟨sum2, sum2_call, sum2_value⟩ := add_exact sum1 third .Radius (by omega)
    rw [sum2_call, bind_tc_ok]
    simp only [bind_tc_ok]
    obtain ⟨sum3, sum3_call, sum3_value⟩ := add_exact sum2 fourth .Radius (by omega)
    rw [sum3_call, bind_tc_ok]
    simp only [bind_tc_ok]
    simp [productPrefix, Array.make] at left_value first_value second_value third_value fourth_value
    have ordered : denote sum3 ≤ denote left := by
      calc
        denote sum3 = (w.initial_power.numerator.val * w.horizon.denominator.val *
            w.cap_forcing.denominator.val + w.horizon.numerator.val *
              w.cap_forcing.numerator.val * w.initial_power.denominator.val) ^ 3 *
            w.radius_upper.denominator.val ^ 4 := by
          rw [sum3_value, sum2_value, sum1_value, first_value, second_value, third_value, fourth_value]
          ring
        _ ≤ w.radius_upper.numerator.val ^ 4 * (w.initial_power.denominator.val *
            w.horizon.denominator.val * w.cap_forcing.denominator.val) ^ 3 := cross
        _ = denote left := by rw [left_value]; ring
    rw [at_least_accept left sum3 .Radius ordered]
    rfl
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

private theorem height_accept (w : StationaryWitness) (cross : HeightCross w) :
    free_surface.traction_cap.height w = ok (.Ok ()) := by
  have total : free_surface.traction_cap.height w ⦃ reply => reply = .Ok () ⦄ := by
    unfold free_surface.traction_cap.height
    step with product_exact_spec as ⟨left, reply, same, left_value⟩
    simp only [same, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with product_exact_spec as ⟨right, reply, same, right_value⟩
    simp only [same, bind_tc_ok]
    simp [productPrefix, Array.make] at left_value right_value
    have ordered : denote right ≤ denote left := by
      calc
        denote right = (w.observation_norm_squared.numerator.val * w.radius_upper.numerator.val ^ 2) *
            (w.height_upper.denominator.val ^ 2 * w.«parameters».density.denominator.val *
              w.«parameters».gravity.denominator.val) := by rw [right_value]; ring
        _ ≤ (w.height_upper.numerator.val ^ 2 * w.«parameters».density.numerator.val *
            w.«parameters».gravity.numerator.val) *
            (w.observation_norm_squared.denominator.val * w.radius_upper.denominator.val ^ 2) := cross
        _ = denote left := by rw [left_value]; ring
    rw [at_least_accept left right .Height ordered]
    rfl
  obtain ⟨reply, called, same⟩ := spec_imp_exists total
  simpa only [same] using called

private theorem wide_product (a b : Std.U64) :
    ∃ out, core.convert.num.FromU128U64.from a * core.convert.num.FromU128U64.from b = ok out ∧
      out.val = a.val * b.val := by
  have bounded := Navier.SourceProofs.Tolerance.multiply_add_bound a.val b.val 0
    Navier.SourceProofs.Inventory.radix a.bv.isLt b.bv.isLt (by decide)
  obtain ⟨out, called, meaning⟩ := spec_imp_exists
    (Std.U128.mul_spec (x := core.convert.num.FromU128U64.from a)
      (y := core.convert.num.FromU128U64.from b) (by
        simp only [core.convert.num.FromU128U64.from_val_eq]
        change a.val * b.val + 0 < 2 ^ 128 at bounded
        scalar_tac))
  exact ⟨out, called, by simpa only [core.convert.num.FromU128U64.from_val_eq] using meaning⟩

private theorem validate_accept (r : RawRatio) (field : free_surface.traction_cap.Field)
    (positive : Bool) (valid : ValidRatio r)
    (numerator : positive = true → 0 < r.numerator.val) :
    free_surface.traction_cap.validate r field positive = ok (.Ok ()) := by
  have denominator : r.denominator ≠ 0#u64 := by
    unfold ValidRatio at valid
    scalar_tac
  unfold free_surface.traction_cap.validate
  rw [if_neg denominator]
  cases positive with
  | false => rfl
  | true =>
    have positive_num := numerator rfl
    have nonzero : r.numerator ≠ 0#u64 := by scalar_tac
    simp only [↓reduceIte, if_neg nonzero]

/-- Exact finite input validity and all four word-level inequalities suffice
for actual emitted checker success with its deterministic strict decision. -/
theorem check_stationary_eq (w : StationaryWitness) (valid : ValidInput w)
    (cross : CrossWitness w) :
    free_surface.traction_cap.check_stationary w = ok (.Ok ⟨w, decision w⟩) := by
  have vd := validate_accept w.«parameters».depth .Depth true valid.depth.1 (fun _ => valid.depth.2)
  have vr := validate_accept w.«parameters».density .Density true valid.density.1 (fun _ => valid.density.2)
  have vm := validate_accept w.«parameters».viscosity .Viscosity true valid.viscosity.1 (fun _ => valid.viscosity.2)
  have vg := validate_accept w.«parameters».gravity .Gravity true valid.gravity.1 (fun _ => valid.gravity.2)
  have vs := validate_accept w.«parameters».surface_tension .SurfaceTension true
    valid.surface_tension.1 (fun _ => valid.surface_tension.2)
  have vi := validate_accept w.initial_radius .InitialRadius false valid.initial_radius (by simp)
  have vq := validate_accept w.initial_power .InitialPower false valid.initial_power (by simp)
  have vk := validate_accept w.korn .Korn false valid.korn (by simp)
  have vb := validate_accept w.defect_cap .DefectCap false valid.defect_cap (by simp)
  have vc := validate_accept w.cap_forcing .CapForcing false valid.cap_forcing (by simp)
  have vt := validate_accept w.horizon .Horizon false valid.horizon (by simp)
  have vy := validate_accept w.radius_upper .RadiusUpper false valid.radius_upper (by simp)
  have vn := validate_accept w.observation_norm_squared .ObservationNormSquared false
    valid.observation_norm_squared (by simp)
  have vh := validate_accept w.height_upper .HeightUpper false valid.height_upper (by simp)
  have vtol := validate_accept w.tolerance .Tolerance false valid.tolerance (by simp)
  obtain ⟨left, left_call, left_value⟩ := wide_product w.height_upper.numerator w.tolerance.denominator
  obtain ⟨right, right_call, right_value⟩ := wide_product w.tolerance.numerator w.height_upper.denominator
  unfold free_surface.traction_cap.check_stationary
  simp only [vd, vr, vm, vg, vs, vi, vq, vk, vb, vc, vt, vy, vn, vh, vtol,
    initial_accept w cross.initial, cap_accept w cross.cap, radius_accept w cross.radius,
    height_accept w cross.height, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    lift, left_call, right_call]
  by_cases strict : w.height_upper.numerator.val * w.tolerance.denominator.val <
      w.tolerance.numerator.val * w.height_upper.denominator.val
  · have actual : left < right := by scalar_tac
    simp only [if_pos actual, decision, if_pos strict]
  · have actual : ¬ left < right := by scalar_tac
    simp only [if_neg actual, decision, if_neg strict]

end

end Navier.TractionCap.Acceptance

/-- info: 'Navier.TractionCap.Acceptance.check_stationary_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TractionCap.Acceptance.check_stationary_eq
