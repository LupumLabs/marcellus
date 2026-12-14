import Navier.PeriodicPatchTractionSource.PositiveEncoding
import Navier.PeriodicPatchTractionSource.Signed104

/-! Radius around the actual finite centre returned by the patch leaf. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.PeriodicPatchTractionSource.ActualCentre

open SharedArithmetic (natDenote intDenote intDenote_eq signed)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def choose (first second : Integer) : Ordering → Integer
  | .lt => second
  | _ => first

private theorem less_call (order : Ordering) :
    NavierPeriodicPatchTractionSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq order .lt =
      ok (decide (order = Ordering.lt)) := by
  cases order <;> rfl

private theorem choose_call (first second : Integer) (order : Ordering) :
    (if decide (order = Ordering.lt) then ok second else ok first) =
      ok (choose first second order) := by
  cases order <;> rfl

theorem choose_bounds (first second : Integer) (order : Ordering)
    (first_positive : first.negative = false) (second_positive : second.negative = false)
    (ordered : Ordered (natDenote first.magnitude) (natDenote second.magnitude) order) :
    (choose first second order).negative = false ∧
    intDenote first ≤ intDenote (choose first second order) ∧
    intDenote second ≤ intDenote (choose first second order) := by
  cases order <;> simp_all [choose,Ordered,intDenote_eq,signed] <;> omega

theorem decoded_shift (integer : ℤ) (large small : Nat) :
    ((integer * 2^large : ℤ) : ℝ) / 2^(large+small) = (integer : ℝ) / 2^small := by
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_add]
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    (pow_ne_zero _ (by norm_num))).2
  ring

theorem endpoint_scaled (lower upper centre radius : ℤ) (scale : ℝ) (x returned_radius : ℝ)
    (positive : 0 < scale)
    (lower_distance : |lower-centre| ≤ radius) (upper_distance : |upper-centre| ≤ radius)
    (lower_x : (lower : ℝ)/scale ≤ x) (x_upper : x ≤ (upper : ℝ)/scale)
    (radius_bound : (radius : ℝ)/scale ≤ returned_radius) :
    |x - (centre : ℝ)/scale| ≤ returned_radius := by
  have low : |(lower : ℝ)/scale - (centre : ℝ)/scale| ≤ (radius : ℝ)/scale := by
    rw [←sub_div,abs_div,abs_of_pos positive]
    apply div_le_div_of_nonneg_right _ positive.le
    exact_mod_cast lower_distance
  have high : |(upper : ℝ)/scale - (centre : ℝ)/scale| ≤ (radius : ℝ)/scale := by
    rw [←sub_div,abs_div,abs_of_pos positive]
    apply div_le_div_of_nonneg_right _ positive.le
    exact_mod_cast upper_distance
  have lower_side := (abs_le.mp low).1
  have upper_side := (abs_le.mp high).2
  apply abs_le.mpr
  constructor <;> linarith

theorem source_shift : BASE - 1074#usize = ok 2292#usize := by
  with_unfolding_all
  unfold BASE
  obtain ⟨output,called,value⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := 3366#usize) (y := 1074#usize) (by scalar_tac))
  have same : output = 2292#usize := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [same] using called

/-- Successful actual rounded calls enclose every point between their integer endpoints. -/
theorem successful (input : Interval) (centre radius : U64)
    (actual : Interval.rounded input = ok (.Ok (centre,radius))) :
    Word104.FiniteWord centre ∧ Word104.FiniteWord radius ∧ 0 ≤ Word104.decoded radius ∧
    ∀ x : ℝ, (intDenote input.lower : ℝ)/2^3366 ≤ x → x ≤ (intDenote input.upper : ℝ)/2^3366 →
      |x - Word104.decoded centre| ≤ Word104.decoded radius := by
  unfold Interval.rounded at actual
  obtain ⟨sum_result,_,after_sum⟩ := SharedArithmetic.bind_success _ _ _ actual
  clear actual
  rcases sum_result with sum | error
  swap
  · cases after_sum
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at after_sum
  obtain ⟨base,_,after_base⟩ := SharedArithmetic.bind_success _ _ _ after_sum
  clear after_sum
  obtain ⟨centre_result,_,after_encode⟩ := SharedArithmetic.bind_success _ _ _ after_base
  clear after_base
  rcases centre_result with returned_centre | error
  swap
  · cases after_encode
  simp only [bind_tc_ok] at after_encode
  obtain ⟨decode_result,decoded_call,after_decode⟩ := SharedArithmetic.bind_success _ _ _ after_encode
  clear after_encode
  rcases decode_result with decoded | error
  swap
  · cases after_decode
  simp only [bind_tc_ok] at after_decode
  have decoded_value := Word104.word_successful returned_centre decoded decoded_call
  rw [source_shift,bind_tc_ok] at after_decode
  obtain ⟨shift_result,actual_centre_call,after_shift⟩ := SharedArithmetic.bind_success _ _ _ after_decode
  clear after_decode
  rcases shift_result with actual_centre | error
  swap
  · cases after_shift
  simp only [bind_tc_ok] at after_shift
  have actual_centre_value := CheckedShift104.signed_successful decoded actual_centre 2292#usize actual_centre_call
  obtain ⟨lower_result,lower_call,after_lower⟩ := SharedArithmetic.bind_success _ _ _ after_shift
  clear after_shift
  rcases lower_result with lower_difference | error
  swap
  · cases after_lower
  simp only [bind_tc_ok] at after_lower
  obtain ⟨first,first_call,first_value⟩ := spec_imp_exists (Register104.absolute_spec lower_difference)
  rw [first_call,bind_tc_ok] at after_lower
  obtain ⟨upper_result,upper_call,after_upper⟩ := SharedArithmetic.bind_success _ _ _ after_lower
  clear after_lower
  rcases upper_result with upper_difference | error
  swap
  · cases after_upper
  simp only [bind_tc_ok] at after_upper
  obtain ⟨second,second_call,second_value⟩ := spec_imp_exists (Register104.absolute_spec upper_difference)
  rw [second_call,bind_tc_ok] at after_upper
  obtain ⟨order,order_call,ordered⟩ := spec_imp_exists (Register104.compare_abs_spec first second)
  rw [order_call,bind_tc_ok,less_call,bind_tc_ok,choose_call,bind_tc_ok] at after_upper
  obtain ⟨radius_result,radius_call,rest⟩ := SharedArithmetic.bind_success _ _ _ after_upper
  clear after_upper
  rcases radius_result with returned_radius | error
  swap
  · cases rest
  simp only [bind_tc_ok] at rest
  have same := core.result.Result.Ok.inj (Result.ok.inj rest)
  have same_centre : returned_centre = centre := congrArg Prod.fst same
  have same_radius : returned_radius = radius := congrArg Prod.snd same
  subst returned_centre
  subst returned_radius
  have chosen := choose_bounds first second order first_value.2.1 second_value.2.1 ordered
  have encoded := PositiveEncoding.upward_successful (choose first second order) radius chosen.1 radius_call
  have nonnegative : 0 ≤ (intDenote (choose first second order) : ℝ) / 2 ^ 3366 := by
    rw [intDenote_eq, chosen.1]
    change 0 ≤ (natDenote (choose first second order).magnitude : ℝ) / 2 ^ 3366
    positivity
  refine ⟨decoded_value.1, encoded.1, nonnegative.trans encoded.2, ?_⟩
  intro x lower_x x_upper
  have lower_value := Signed104.subtract_successful input.lower actual_centre lower_difference lower_call
  have upper_value := Signed104.subtract_successful input.upper actual_centre upper_difference upper_call
  have lower_distance : |intDenote input.lower-intDenote actual_centre| ≤ intDenote (choose first second order) := by
    rw [←lower_value,←first_value.1]
    exact chosen.2.1
  have upper_distance : |intDenote input.upper-intDenote actual_centre| ≤ intDenote (choose first second order) := by
    rw [←upper_value,←second_value.1]
    exact chosen.2.2
  have around_value := endpoint_scaled (intDenote input.lower) (intDenote input.upper) (intDenote actual_centre)
    (intDenote (choose first second order)) (2^3366) x (Word104.decoded radius)
    (pow_pos (by norm_num) _) lower_distance upper_distance lower_x x_upper encoded.2
  have centre_value : (intDenote actual_centre : ℝ)/2^3366 = Word104.decoded centre := by
    rw [actual_centre_value,decoded_value.2]
    exact decoded_shift (Word104.units centre) 2292 1074
  simpa only [centre_value] using around_value

end Navier.PeriodicPatchTractionSource.ActualCentre

/-- info: 'Navier.PeriodicPatchTractionSource.ActualCentre.successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.PeriodicPatchTractionSource.ActualCentre.successful
