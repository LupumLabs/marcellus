import Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceObservationSource.TimeValues
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Successful actual local-time decoding constructs the separate seventeen-limb
chart for the exact original dyadic. Neither a stage node nor a rounded clock
is substituted for the declared word. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.TimeChart

open free_surface.response.catalogue_observation
open Navier.FreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic Navier.SourceProofs.Inventory
open Navier.SourceProofs.Arithmetic.Square Navier.SourceProofs.Accumulation
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private def count (part : free_surface.response.residual.Parts) : Result U32 :=
  if part.mantissa = 0#u64 then ok 0#u32
  else do
    let negative ← -. part.exponent
    ok (IScalar.hcast .U32 negative)

private theorem count_spec (word : U64) (part : free_surface.response.residual.Parts)
    (decoded : WordAdmission.Decoded word part)
    (admitted : Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord.Admitted word.val) :
    count part ⦃ bits => bits.val = TimeValues.fractional part ∧ bits.val ≤ 1074 ⦄ := by
  unfold count
  by_cases zero : part.mantissa = 0#u64
  · have zeroValue : part.mantissa.val = 0 := by scalar_tac
    simp only [if_pos zero, spec_ok, TimeValues.fractional, if_pos zeroValue]
    exact ⟨rfl, by decide⟩
  · have nonzero : part.mantissa.val ≠ 0 := by scalar_tac
    have ceiling := TimeValues.nonpositive_exponent word part decoded admitted nonzero
    have floor := decoded.lower
    obtain ⟨negative, negated, negativeValue⟩ := spec_imp_exists
      (IScalar.neg_step part.exponent (by scalar_tac))
    change (-. part.exponent) = ok negative at negated
    have castValue : ((IScalar.hcast .U32 negative).val : ℤ) = negative.val := by
      have converted := IScalar.hcast_inBounds_spec .U32 negative (by scalar_tac)
      simpa only [lift, spec_ok] using converted
    rw [if_neg zero, negated, bind_tc_ok, spec_ok]
    have same : (IScalar.hcast .U32 negative).val = TimeValues.fractional part := by
      simp only [TimeValues.fractional, if_neg nonzero]
      omega
    exact ⟨same, by rw [same]; exact TimeValues.fractional_bound word part decoded admitted⟩

private def pack (part : free_surface.response.residual.Parts) (bits : U32) :
    Result (core.result.Result kernel.TimeChart CatalogueObservationRefusal) := do
  let offset ← bits % 64#u32
  let converted ← lift (UScalar.cast .Usize bits)
  let index ← converted / 64#usize
  let (_, back) ← Array.index_mut_usize (Array.repeat 17#usize 0#u64) index
  let word ← 1#u64 <<< offset
  let returned ← free_surface.response.residual.arithmetic.natural 17#usize part.mantissa
  let mapped ← core.result.Result.map_err
    kernel.time_chart.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityCatalogueObservationRefusal returned ()
  let flow ← core.result.Result.Insts.CoreOpsTry.branch mapped
  match flow with
  | .Continue numerator =>
    let denominator ← reference.Register.from_limbs (back word)
    ok (.Ok { numerator := numerator, denominator := denominator })
  | .Break error =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      kernel.TimeChart (core.convert.FromSame CatalogueObservationRefusal) error

private theorem one_limb_value (index : Usize) (word : U64) (inside : index.val < 17) :
    value ((Array.repeat 17#usize 0#u64).set index word).val 17 = word.val * radix^index.val := by
  have updated := value_set_weight (Array.repeat 17#usize 0#u64) index word 17 inside (by decide)
  have zero : (Array.repeat 17#usize 0#u64).val[index.val]! = 0#u64 := by
    simp only [Array.repeat_val, show (17#usize : Usize).val = 17 from rfl,
      List.getElem!_replicate _ inside]
  have initial := Navier.SourceProofs.Tolerance.value_repeat_zero (N := 17#usize) 17 (by decide)
  simpa only [zero, show (0#u64 : U64).val = 0 from rfl, zero_mul, add_zero, initial, zero_add] using updated

private def PackedMeaning (part : free_surface.response.residual.Parts) (bits : U32)
    (returned : core.result.Result kernel.TimeChart CatalogueObservationRefusal) : Prop :=
  match returned with
  | .Err _ => True
  | .Ok chart => natDenote chart.numerator = part.mantissa.val ∧ natDenote chart.denominator = 2^bits.val

set_option backward.isDefEq.respectTransparency false in
private theorem pack_spec (part : free_surface.response.residual.Parts) (bits : U32)
    (bound : bits.val ≤ 1074) : pack part bits ⦃ returned => PackedMeaning part bits returned ⦄ := by
  obtain ⟨offset, remainder, offsetValue⟩ := spec_imp_exists (U32.rem_spec bits (y := 64#u32) (by decide))
  have converted : (UScalar.cast .Usize bits).val = bits.val := by
    have conversion := UScalar.cast_inBounds_spec .Usize bits (by scalar_tac)
    simpa only [lift, spec_ok] using conversion
  obtain ⟨index, divided, indexValue⟩ := spec_imp_exists
    (Usize.div_spec (UScalar.cast .Usize bits) (y := 64#usize) (by decide))
  have offsetEq : offset.val = bits.val % 64 := by scalar_tac
  have indexEq : index.val = bits.val / 64 := by scalar_tac
  have offsetSmall : offset.val < 64 := by omega
  have indexSmall : index.val < 17 := by omega
  obtain ⟨⟨old, back⟩, borrowed, _, backEq⟩ := spec_imp_exists
    (Array.index_mut_usize_spec (Array.repeat 17#usize 0#u64) index (by simpa using indexSmall))
  subst back
  obtain ⟨word, shifted, wordValue, _⟩ := spec_imp_exists (U64.ShiftLeft_spec 1#u64 offset offsetSmall)
  have powerSmall : (2 : ℕ)^offset.val < 2^64 := Nat.pow_lt_pow_right (by decide) offsetSmall
  have wordEq : word.val = 2^offset.val := by
    have equation : word.val = 2^offset.val % 2^64 := by
      simpa [Nat.shiftLeft_eq, U64.size, U64.numBits] using wordValue
    simpa only [Nat.mod_eq_of_lt powerSmall] using equation
  obtain ⟨returned, naturalCall, naturalValue⟩ := spec_imp_exists (natural_spec 17#usize part.mantissa)
  unfold pack
  rw [remainder, bind_tc_ok]
  simp only [lift, bind_tc_ok, divided, borrowed, shifted, naturalCall]
  try dsimp only
  cases returned with
  | Err error =>
    simp only [core.result.Result.map_err,
      kernel.time_chart.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityCatalogueObservationRefusal.call_once,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      PackedMeaning]
    trivial
  | Ok numerator =>
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok, reference.Register.from_limbs, PackedMeaning]
    refine ⟨naturalValue, ?_⟩
    change value ((Array.repeat 17#usize 0#u64).set index word).val 17 = _
    rw [one_limb_value index word indexSmall, wordEq, radix, ← pow_mul, ← pow_add]
    congr 1
    omega

private def decodeChart (word : U64) :
    Result (core.result.Result kernel.TimeChart CatalogueObservationRefusal) := do
  let parts ← free_surface.response.residual.parts word
  let returned ← core.option.Option.ok_or parts CatalogueObservationRefusal.Time
  let flow ← core.result.Result.Insts.CoreOpsTry.branch returned
  match flow with
  | .Continue part => do
    let bits ← count part
    pack part bits
  | .Break error =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      kernel.TimeChart (core.convert.FromSame CatalogueObservationRefusal) error

structure Meaning (time : CellLocalTime) (chart : kernel.TimeChart) : Prop where
  admitted : Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord.Admitted time.bits.val
  positive : 0 < natDenote chart.denominator
  exact : (natDenote chart.numerator : ℝ) / (natDenote chart.denominator : ℝ) =
    Navier.FreeSurfaceResponse.wordValue time.bits.val

private theorem decode_spec (time : CellLocalTime)
    (admitted : Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord.Admitted time.bits.val) :
    decodeChart time.bits ⦃ returned =>
      match returned with | .Err _ => True | .Ok chart => Meaning time chart ⦄ := by
  obtain ⟨parts, called, _⟩ := spec_imp_exists (parts_spec time.bits)
  rw [decodeChart, called, bind_tc_ok]
  cases parts with
  | none => simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, spec_ok]
  | some part =>
    have decoded := parts_successful time.bits part called
    obtain ⟨bits, countCall, countValue, bound⟩ := spec_imp_exists (count_spec time.bits part decoded admitted)
    obtain ⟨returned, packedCall, packedValue⟩ := spec_imp_exists (pack_spec part bits bound)
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok, countCall, packedCall, spec_ok]
    cases returned with
    | Err _ => trivial
    | Ok chart =>
      obtain ⟨num, den⟩ := packedValue
      refine ⟨admitted, by rw [den]; positivity, ?_⟩
      rw [num, den]
      push_cast
      rw [countValue]
      exact TimeValues.chart_exact time.bits part decoded admitted

private theorem magnitude_value (word : U64) :
    (word &&& 9223372036854775807#u64).val = word.val % 2^63 := by
  simp only [UScalar.val_and]
  change word.val &&& (2^63-1) = word.val % 2^63
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem successful (time : CellLocalTime) (chart : kernel.TimeChart)
    (actual : kernel.time_chart time = ok (.Ok chart)) : Meaning time chart := by
  let magnitude := time.bits &&& 9223372036854775807#u64
  have magnitudeEq : magnitude.val = time.bits.val % 2^63 := magnitude_value time.bits
  unfold kernel.time_chart at actual
  simp only [lift, bind_tc_ok] at actual
  change (if magnitude > 4607182418800017408#u64 then _ else _) = ok (core.result.Result.Ok chart) at actual
  by_cases excessive : magnitude > 4607182418800017408#u64
  · rw [if_pos excessive] at actual
    cases actual
  · rw [if_neg excessive] at actual
    have magnitudeBound : time.bits.val % 2^63 ≤ Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord.oneBits := by
      unfold Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord.oneBits
      scalar_tac
    obtain ⟨sign, shifted, signValue, _⟩ := spec_imp_exists
      (U64.ShiftRight_IScalar_spec time.bits 63#i32 (by decide) (by decide))
    have signEq : sign.val = time.bits.val / 2^63 := by
      simpa [Nat.shiftRight_eq_div_pow] using signValue
    rw [shifted, bind_tc_ok] at actual
    have admitted : Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord.Admitted time.bits.val := by
      refine ⟨magnitudeBound, ?_⟩
      by_cases negative : sign != 0#u64
      · rw [if_pos negative] at actual
        by_cases nonzero : magnitude != 0#u64
        · rw [if_pos nonzero] at actual
          cases actual
        · rw [if_neg nonzero] at actual
          right
          scalar_tac
      · rw [if_neg negative] at actual
        left
        scalar_tac
    have common : decodeChart time.bits = ok (.Ok chart) := by
      by_cases negative : sign != 0#u64
      · rw [if_pos negative] at actual
        by_cases nonzero : magnitude != 0#u64
        · rw [if_pos nonzero] at actual
          cases actual
        · rw [if_neg nonzero] at actual
          exact actual
      · rw [if_neg negative] at actual
        exact actual
    have result := decode_spec time admitted
    simpa only [common, spec_ok] using result

end
end Navier.FreeSurfaceResponseSurfaceObservationSource.TimeChart
