import Navier.Arithmetic.FixedProbeInterval
import Navier.Arithmetic.UpperBoundSmallNatural

/-! Successful calls of the actual generated rate-error operator enclose the
stored right/left discrepancies against the exact nominal ring jump rates. -/

namespace Navier.SourceProofs.Arithmetic.FixedProbeRateError

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundEnclosure
open Navier.SourceProofs.Arithmetic.FixedProbeInterval
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Handoff.Rounding
open hybrid.reference_episode.fixed_probe.check

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local notation "q" => UpperBoundEnclosure.value

def diffusionRate (length diffusion : reference.observation.upper.UpperBound)
    (cells : Std.Usize) : ℚ :=
  q diffusion.bits * (cells.val : ℚ) ^ 2 / (q length.bits) ^ 2

def driftRate (length : reference.observation.upper.UpperBound)
    (velocity_bits : Std.U64) (cells : Std.Usize) : ℚ :=
  q velocity_bits * (cells.val : ℚ) / q length.bits

def nominalRight (length diffusion : reference.observation.upper.UpperBound)
    (velocity_bits : Std.U64) (cells : Std.Usize) : ℚ :=
  diffusionRate length diffusion cells +
    if velocity_bits.val / 2 ^ 63 = 0 then driftRate length velocity_bits cells else 0

def nominalLeft (length diffusion : reference.observation.upper.UpperBound)
    (velocity_bits : Std.U64) (cells : Std.Usize) : ℚ :=
  diffusionRate length diffusion cells +
    if velocity_bits.val / 2 ^ 63 = 0 then 0 else driftRate length velocity_bits cells

/-- This tactic only decomposes successful native binds and their generated
Rust `?` branches; it does not evaluate arithmetic calls. -/
local macro "unpack_checked " input:ident called:ident rest:ident " from " actual:ident : tactic =>
  `(tactic|
    (obtain ⟨reply, $called, $rest⟩ := bind_success _ _ $actual
     have has_value : ∃ value, reply = core.result.Result.Ok value := by
       cases reply with
       | Ok value => exact ⟨value, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $rest:ident
     obtain ⟨$input, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $rest:ident
     dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at $rest:ident
     simp only [bind_tc_ok] at $rest:ident))

private theorem bound_value_of_success (word : Std.U64)
    (quantity : hybrid.reference_episode.fixed_probe.Quantity)
    (returned : reference.observation.upper.UpperBound)
    (actual : bound word quantity = ok (.Ok returned)) :
    Word.Admitted word ∧ FiniteWord returned.bits ∧ q returned.bits = q word := by
  have called : reference.observation.upper.UpperBound.from_bits word = ok (.Ok returned) :=
    map_error_success _ _ _ actual
  obtain ⟨reply, decoded_call, contract⟩ := spec_imp_exists (UpperBoundWrappers.from_bits_spec word)
  have same := Result.ok.inj (decoded_call.symm.trans called)
  rw [same] at contract
  rcases contract with ⟨admitted, _, finite, represented⟩
  refine ⟨admitted, finite, ?_⟩
  unfold UpperBoundEnclosure.value
  rw [represented]

private theorem cast_cells_value (cells : Std.Usize) (small : cells.val ≤ 64) :
    (UScalar.cast .U64 cells).val = cells.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  scalar_tac

private theorem stored_read (stored : Array Std.U64 2#usize)
    (index : Std.Usize) (within : index.val < 2) :
    Array.index_usize stored index = ok stored.val[index.val]! := by
  obtain ⟨word, called, represented⟩ := spec_imp_exists
    (Array.index_usize_spec stored index (by simpa using within))
  have in_list : index.val < stored.val.length := by simpa using within
  have same : word = stored.val[index.val]! := by
    rw [getElem!_pos stored.val index.val in_list]
    exact represented
  simpa only [same] using called

private theorem velocity_sign_value (velocity_bits sign : Std.U64)
    (actual : (velocity_bits >>> 63#i32 : Result Std.U64) = ok sign) :
    sign.val = velocity_bits.val / 2 ^ 63 := by
  obtain ⟨computed, called, represented, _⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec velocity_bits 63#i32 (by decide) (by decide))
  have same := Result.ok.inj (called.symm.trans actual)
  rw [same] at represented
  simpa only [show (63#i32).toNat = 63 from rfl, Nat.shiftRight_eq_div_pow] using represented

theorem nominal_rates_sign_clear (length diffusion : reference.observation.upper.UpperBound)
    (velocity_bits : Std.U64) (cells : Std.Usize)
    (clear : velocity_bits.val / 2 ^ 63 = 0) :
    nominalRight length diffusion velocity_bits cells =
      diffusionRate length diffusion cells + driftRate length velocity_bits cells ∧
    nominalLeft length diffusion velocity_bits cells = diffusionRate length diffusion cells := by
  simp only [nominalRight, nominalLeft, if_pos clear, add_zero, and_self]

theorem nominal_rates_sign_set (length diffusion : reference.observation.upper.UpperBound)
    (velocity_bits : Std.U64) (cells : Std.Usize)
    (set : velocity_bits.val / 2 ^ 63 ≠ 0) :
    nominalRight length diffusion velocity_bits cells = diffusionRate length diffusion cells ∧
    nominalLeft length diffusion velocity_bits cells =
      diffusionRate length diffusion cells + driftRate length velocity_bits cells := by
  simp only [nominalRight, nominalLeft, if_neg set, add_zero, and_self]

/-- The original length and exact original cell count define both nominal rates.
The successful-call hypothesis does not claim admission or overflow-free liveness. -/
theorem rate_error_enclosure
    (length diffusion returned : reference.observation.upper.UpperBound)
    (velocity_bits : Std.U64) (cells : Std.Usize) (stored : Array Std.U64 2#usize)
    (finite_length : FiniteWord length.bits) (finite_diffusion : FiniteWord diffusion.bits)
    (small : cells.val ≤ 64)
    (actual : rate_error length diffusion velocity_bits cells stored = ok (.Ok returned)) :
    0 < q length.bits ∧ FiniteWord returned.bits ∧
      |q stored.val[0]! - nominalRight length diffusion velocity_bits cells| +
        |q stored.val[1]! - nominalLeft length diffusion velocity_bits cells| ≤ q returned.bits := by
  unfold rate_error at actual
  simp only [lift, bind_tc_ok] at actual
  unpack_checked n natural_call rest from actual
  have n_native_call :
      reference.observation.upper.UpperBound.from_u64 (UScalar.cast .U64 cells) = ok (.Ok n) :=
    map_error_success _ _ _ natural_call
  have cast_value := cast_cells_value cells small
  obtain ⟨finite_n, n_value⟩ := UpperBoundSmallNatural.from_u64_value_of_success
    (UScalar.cast .U64 cells) n (by simpa only [cast_value] using small) n_native_call
  rw [cast_value] at n_value
  obtain ⟨diffusion_point, diffusion_point_call, rest⟩ := bind_success (Interval.point diffusion) _ rest
  have enclosed_point := point_enclosure diffusion diffusion_point finite_diffusion diffusion_point_call
  unpack_checked diff1 diff1_call rest from rest
  obtain ⟨positive_length, enclosed_diff1⟩ :=
    over_enclosure diffusion_point diff1 _ length enclosed_point finite_length diff1_call
  unpack_checked diff2 diff2_call rest from rest
  have enclosed_diff2 := times_enclosure diff1 diff2 _ n enclosed_diff1 finite_n diff2_call
  unpack_checked diff3 diff3_call rest from rest
  obtain ⟨_, enclosed_diff3⟩ :=
    over_enclosure diff2 diff3 _ length enclosed_diff2 finite_length diff3_call
  unpack_checked diff4 diff4_call rest from rest
  have enclosed_diffusion := times_enclosure diff3 diff4 _ n enclosed_diff3 finite_n diff4_call
  have diffusion_identity :
      (q diffusion.bits / q length.bits * q n.bits) / q length.bits * q n.bits =
        diffusionRate length diffusion cells := by
    rw [n_value]
    simp only [diffusionRate, div_eq_mul_inv]
    ring
  rw [diffusion_identity] at enclosed_diffusion
  have shifted : (1#u64 <<< 63#i32 : Result Std.U64) = ok 9223372036854775808#u64 := rfl
  have mask : (~~~9223372036854775808#u64 : Std.U64) = 9223372036854775807#u64 := rfl
  simp only [shifted, mask, bind_tc_ok] at rest
  unpack_checked speed speed_call rest from rest
  obtain ⟨_, finite_speed, speed_value⟩ := bound_value_of_success (unsigned velocity_bits) _ speed speed_call
  have unsigned_value_q : q (unsigned velocity_bits) = q velocity_bits := by
    unfold UpperBoundEnclosure.value
    rw [unsigned_magnitude]
  rw [unsigned_value_q] at speed_value
  obtain ⟨speed_point, speed_point_call, rest⟩ := bind_success (Interval.point speed) _ rest
  have enclosed_speed_point := point_enclosure speed speed_point finite_speed speed_point_call
  unpack_checked drift1 drift1_call rest from rest
  obtain ⟨_, enclosed_drift1⟩ :=
    over_enclosure speed_point drift1 _ length enclosed_speed_point finite_length drift1_call
  unpack_checked drift2 drift2_call rest from rest
  have enclosed_drift := times_enclosure drift1 drift2 _ n enclosed_drift1 finite_n drift2_call
  have drift_identity : q speed.bits / q length.bits * q n.bits =
      driftRate length velocity_bits cells := by
    rw [speed_value, n_value]
    unfold driftRate
    ring
  rw [drift_identity] at enclosed_drift
  obtain ⟨zero, zero_call, rest⟩ := bind_success
    (Interval.point reference.observation.upper.UpperBound.ZERO) _ rest
  have finite_zero : FiniteWord reference.observation.upper.UpperBound.ZERO.bits := by
    rw [reference.observation.upper.UpperBound.ZERO]
    norm_num [FiniteWord]
  have enclosed_zero := point_enclosure _ zero finite_zero zero_call
  have zero_value : q reference.observation.upper.UpperBound.ZERO.bits = 0 := by
    rw [reference.observation.upper.UpperBound.ZERO]
    exact value_zero
  rw [zero_value] at enclosed_zero
  obtain ⟨sign, sign_call, rest⟩ := bind_success (velocity_bits >>> 63#i32) _ rest
  have sign_value := velocity_sign_value velocity_bits sign sign_call
  by_cases clear : velocity_bits.val / 2 ^ 63 = 0
  · have condition : sign = 0#u64 := by
      apply UScalar.eq_of_val_eq
      change sign.val = 0
      rw [sign_value]
      exact clear
    rw [if_pos condition] at rest
    unpack_checked right right_call rest from rest
    unpack_checked left left_call rest from rest
    have enclosed_right : Encloses right (nominalRight length diffusion velocity_bits cells) := by
      simpa only [nominalRight, if_pos clear] using
        plus_enclosure diff4 drift2 right _ _ enclosed_diffusion enclosed_drift right_call
    have enclosed_left : Encloses left (nominalLeft length diffusion velocity_bits cells) := by
      simpa only [nominalLeft, if_pos clear] using
        plus_enclosure diff4 zero left _ _ enclosed_diffusion enclosed_zero left_call
    have read_right := stored_read stored 0#usize (by decide)
    rw [read_right] at rest
    simp only [bind_tc_ok] at rest
    unpack_checked stored_right right_bound_call rest from rest
    obtain ⟨_, finite_right, right_value⟩ :=
      bound_value_of_success _ _ stored_right right_bound_call
    unpack_checked right_error right_distance_call rest from rest
    obtain ⟨finite_right_error, right_error_bound⟩ := distance_enclosure
      right (nominalRight length diffusion velocity_bits cells) stored_right right_error
      enclosed_right finite_right right_distance_call
    rw [right_value] at right_error_bound
    have read_left := stored_read stored 1#usize (by decide)
    rw [read_left] at rest
    simp only [bind_tc_ok] at rest
    unpack_checked stored_left left_bound_call rest from rest
    obtain ⟨_, finite_left, left_value⟩ :=
      bound_value_of_success _ _ stored_left left_bound_call
    unpack_checked left_error left_distance_call rest from rest
    obtain ⟨finite_left_error, left_error_bound⟩ := distance_enclosure
      left (nominalLeft length diffusion velocity_bits cells) stored_left left_error
      enclosed_left finite_left left_distance_call
    rw [left_value] at left_error_bound
    obtain ⟨finite_returned, total_bound⟩ := UpperBoundEnclosure.add_enclosure
      right_error left_error returned finite_right_error finite_left_error
      (add_call _ _ _ rest)
    exact ⟨positive_length, finite_returned,
      (add_le_add right_error_bound left_error_bound).trans total_bound⟩
  · have condition : sign ≠ 0#u64 := by
      intro zero_sign
      apply clear
      have zero_val : sign.val = 0 := by rw [zero_sign]; rfl
      exact sign_value.symm.trans zero_val
    rw [if_neg condition] at rest
    unpack_checked right right_call rest from rest
    unpack_checked left left_call rest from rest
    have enclosed_right : Encloses right (nominalRight length diffusion velocity_bits cells) := by
      simpa only [nominalRight, if_neg clear] using
        plus_enclosure diff4 zero right _ _ enclosed_diffusion enclosed_zero right_call
    have enclosed_left : Encloses left (nominalLeft length diffusion velocity_bits cells) := by
      simpa only [nominalLeft, if_neg clear] using
        plus_enclosure diff4 drift2 left _ _ enclosed_diffusion enclosed_drift left_call
    have read_right := stored_read stored 0#usize (by decide)
    rw [read_right] at rest
    simp only [bind_tc_ok] at rest
    unpack_checked stored_right right_bound_call rest from rest
    obtain ⟨_, finite_right, right_value⟩ :=
      bound_value_of_success _ _ stored_right right_bound_call
    unpack_checked right_error right_distance_call rest from rest
    obtain ⟨finite_right_error, right_error_bound⟩ := distance_enclosure
      right (nominalRight length diffusion velocity_bits cells) stored_right right_error
      enclosed_right finite_right right_distance_call
    rw [right_value] at right_error_bound
    have read_left := stored_read stored 1#usize (by decide)
    rw [read_left] at rest
    simp only [bind_tc_ok] at rest
    unpack_checked stored_left left_bound_call rest from rest
    obtain ⟨_, finite_left, left_value⟩ :=
      bound_value_of_success _ _ stored_left left_bound_call
    unpack_checked left_error left_distance_call rest from rest
    obtain ⟨finite_left_error, left_error_bound⟩ := distance_enclosure
      left (nominalLeft length diffusion velocity_bits cells) stored_left left_error
      enclosed_left finite_left left_distance_call
    rw [left_value] at left_error_bound
    obtain ⟨finite_returned, total_bound⟩ := UpperBoundEnclosure.add_enclosure
      right_error left_error returned finite_right_error finite_left_error
      (add_call _ _ _ rest)
    exact ⟨positive_length, finite_returned,
      (add_le_add right_error_bound left_error_bound).trans total_bound⟩

theorem rate_error_zero_cells
    (length diffusion returned : reference.observation.upper.UpperBound)
    (velocity_bits : Std.U64) (stored : Array Std.U64 2#usize)
    (finite_length : FiniteWord length.bits) (finite_diffusion : FiniteWord diffusion.bits)
    (actual : rate_error length diffusion velocity_bits 0#usize stored = ok (.Ok returned)) :
    0 < q length.bits ∧ FiniteWord returned.bits ∧
      q stored.val[0]! + q stored.val[1]! ≤ q returned.bits := by
  obtain ⟨positive, finite, enclosed⟩ := rate_error_enclosure length diffusion returned
    velocity_bits 0#usize stored finite_length finite_diffusion (by decide) actual
  refine ⟨positive, finite, ?_⟩
  have zero_right : nominalRight length diffusion velocity_bits 0#usize = 0 := by
    simp [nominalRight, diffusionRate, driftRate]
  have zero_left : nominalLeft length diffusion velocity_bits 0#usize = 0 := by
    simp [nominalLeft, diffusionRate, driftRate]
  simpa only [zero_right, zero_left, sub_zero,
    abs_of_nonneg (value_nonnegative stored.val[0]!),
    abs_of_nonneg (value_nonnegative stored.val[1]!)] using enclosed

end Navier.SourceProofs.Arithmetic.FixedProbeRateError

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeRateError.rate_error_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeRateError.rate_error_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeRateError.rate_error_zero_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeRateError.rate_error_zero_cells
