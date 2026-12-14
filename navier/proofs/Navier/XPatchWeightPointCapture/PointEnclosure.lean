import Navier.XPatchWeightPointCapture.PointLoop
import Navier.PeriodicPatchTractionSource.WeightQuotient

/-! Outward signed count division and the actual slot-zero point return. -/

open Aeneas Aeneas.Std Result WP NavierXPatchWeightPointCapture

namespace Navier.XPatchWeightPointCapture.PointEnclosure

open cartesian.stokes3.stress.patch (PatchTraction3Error RationalTurn3)
open cartesian.stokes3.stress.patch.geometry (Ratio)
open cartesian.stokes3.stress.patch.weights (WeightWork PatchWeight3 point)
open PointLoop (band Refused)
open Navier.Grid3.XPatchPressure (StoredWeight)

set_option autoImplicit false

local notation "Q" => (2 : ℝ) ^ 48
local notation "scaleWord" => 281474976710656#i128
local notation "negativeScale" => (-281474976710656)#i128

private theorem scale_call : cartesian.stokes3.stress.patch.weights.SCALE = ok scaleWord := by
  with_unfolding_all rfl

private theorem negative_call : (-. scaleWord) = ok negativeScale := rfl

private theorem signed_word (value : ℤ) (lower : -(2^118) ≤ value) (upper : value ≤ 2^118) :
    ∃ output, IScalar.tryMk .I128 value = ok output ∧ output.val = value := by
  have fit : IScalar.inBounds .I128 value := by unfold IScalar.inBounds; scalar_tac
  have spec := IScalar.tryMk_eq .I128 value
  cases actual : IScalar.tryMk .I128 value with
  | ok output => rw [actual] at spec; exact ⟨output,rfl,spec.1⟩
  | fail error => rw [actual] at spec; exact False.elim (spec fit)
  | div => rw [actual] at spec; exact False.elim spec

private theorem floor_returns (n d : I128) (positive : 0 < d.val)
    (cap : -(2^118) ≤ n.val ∧ n.val ≤ 2^118) :
    ∃ output, core.num.I128.div_euclid n d = ok output ∧ output.val = n.val / d.val ∧
      -(2^118) ≤ output.val ∧ output.val ≤ 2^118 := by
  have positiveScale : (2 : ℤ)^118 ≤ (2^118) * d.val := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ d.val by omega)
      (by norm_num : 0 ≤ (2 : ℤ)^118)
  have lower : -(2^118) ≤ n.val / d.val := (Int.le_ediv_iff_mul_le positive).2 (by
    rw [neg_mul]; omega)
  have upper : n.val / d.val ≤ 2^118 := by
    have widened : n.val < (2 ^ 118 + 1) * d.val := by rw [add_mul,one_mul]; omega
    have := (Int.ediv_lt_iff_lt_mul positive).2 widened
    omega
  obtain ⟨result, actual, value⟩ := signed_word (n.val/d.val) lower upper
  refine ⟨result, ?_, value, value.symm ▸ lower, value.symm ▸ upper⟩
  change NavierPeriodicPatchTractionSource.core.num.I128.div_euclid n d = ok result
  simp only [NavierPeriodicPatchTractionSource.core.num.I128.div_euclid, if_neg positive.ne', actual]

private theorem ceil_returns (n d : I128) (positive : 0 < d.val)
    (cap : -(2^118) ≤ n.val ∧ n.val ≤ 2^118) :
    ∃ output, cartesian.stokes3.stress.patch.weights.ceil n d = ok output ∧
      (n.val : ℝ) / d.val ≤ (output.val : ℝ) := by
  obtain ⟨negative, negated, negValue⟩ := signed_word (-n.val) (by omega) (by omega)
  obtain ⟨quotient, divided, _, lower, upper⟩ :=
    floor_returns negative d positive (by rw [negValue]; omega)
  obtain ⟨output, flipped, _⟩ := signed_word (-quotient.val) (by omega) (by omega)
  have actual : cartesian.stokes3.stress.patch.weights.ceil n d = ok output := by
    change NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.ceil n d = ok output
    simp only [NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.weights.ceil,
      show (-. n) = ok negative from negated, bind_tc_ok, divided, show (-. quotient) = ok output from flipped]
  exact ⟨output, actual, (Navier.PeriodicPatchTractionSource.WeightQuotient.ceil_successful
    n d output positive actual).1⟩

private theorem max_call (a b : I128) :
    NavierXPatchWeightPointCapture.core.cmp.Ord.max.default core.cmp.OrdI128 a b =
      ok (if b.val < a.val then a else b) := by
  change (do let lower ← ok (decide (b.val < a.val)); ok (if lower then a else b)) = _
  by_cases lower : b.val < a.val <;> simp [lower]

private theorem min_call (a b : I128) :
    NavierXPatchWeightPointCapture.core.cmp.Ord.min.trait_default core.cmp.OrdI128 a b =
      ok (if b.val < a.val then b else a) := by
  change (do let lower ← ok (decide (b.val < a.val)); ok (if lower then b else a)) = _
  by_cases lower : b.val < a.val <;> simp [lower]

private theorem cast_i64 {a : I128} (lower : -1 ≤ (a.val : ℝ) / Q)
    (upper : (a.val : ℝ) / Q ≤ 1) : (IScalar.cast .I64 a).val = a.val := by
  have q : 0 < Q := by positivity
  have lowerWord : -(2^48 : ℤ) ≤ a.val := by
    have h := (le_div_iff₀ q).1 lower
    rw [neg_one_mul] at h
    exact_mod_cast h
  have upperWord : a.val ≤ (2^48 : ℤ) := by
    have h := (div_le_iff₀ q).1 upper
    rw [one_mul] at h
    exact_mod_cast h
  simpa only [lift, spec_ok] using IScalar.cast_inBounds_spec .I64 a (by scalar_tac)

private theorem clamp_exact (floored ceiled : I128) :
    let a := if (negativeScale).val < floored.val then floored else negativeScale
    let b := if (scaleWord).val < ceiled.val then scaleWord else ceiled
    (a.val : ℝ) / Q = max ((floored.val : ℝ) / Q) (-1) ∧
      (b.val : ℝ) / Q = min ((ceiled.val : ℝ) / Q) 1 := by
  let f : ℤ → ℝ := fun n => (n : ℝ) / Q
  have mono : Monotone f := fun x y h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have lower : ((if (negativeScale).val < floored.val then floored else negativeScale : I128)).val =
      max floored.val (negativeScale).val := by
    split
    · rw [max_eq_left (le_of_lt ‹_›)]
    · rw [max_eq_right (le_of_not_gt ‹_›)]
  have upper : ((if (scaleWord).val < ceiled.val then scaleWord else ceiled : I128)).val =
      min ceiled.val (scaleWord).val := by
    split
    · rw [min_eq_right (le_of_lt ‹_›)]
    · rw [min_eq_left (le_of_not_gt ‹_›)]
  change (f _) = _ ∧ (f _) = _
  rw [lower, upper, mono.map_max, mono.map_min]
  norm_num [f]

/-- Readout of the successful prefix, including exact credit and observation state. -/
structure Processed (initial current : WeightWork) (visited : ℕ) : Prop where
  modes : current.modes.val = initial.modes.val + visited
  calls : current.calls.val = initial.calls.val + visited
  spent : current.budget.remaining.val + 2 * visited = initial.budget.remaining.val
  observed : current.budget.observations = initial.budget.observations.map (List.drop (2 * visited))

def Meaning (plane : RationalTurn3) (count index : Usize) (inside : index.val < count.val)
    (initial current : WeightWork) (result : core.result.Result PatchWeight3 PatchTraction3Error) : Prop :=
  match result with
  | .Ok weight =>
    StoredWeight.contains ⟨weight.lower,weight.upper⟩
      (Navier.Grid3.XPatchPressure.point count.val
        ((plane.numerator.val : ℝ)/plane.denominator.val) ⟨index.val,inside⟩) ∧
      Processed initial current (band count)
  | .Err error =>
    ∃ visited completed, visited < band count ∧ Processed initial completed visited ∧
      Refused completed current error

/-- Source slot zero returns the outward point enclosure and all successful
charges, or the first typed ordinary debit refusal with its exact prefix. -/
theorem point_returns (plane : RationalTurn3) (count index : Usize) (initial : WeightWork)
    (reduced : plane.numerator.val < plane.denominator.val)
    (countMin : 3 ≤ count.val) (countCap : count.val ≤ 2^53) (inside : index.val < count.val)
    (observe : PointCharge.Covers initial.budget (2*band count))
    (modesFit : initial.modes.val + band count ≤ U64.max)
    (callsFit : initial.calls.val + band count ≤ U64.max) :
    ∃ result current,
      point count index 1#u8 plane initial = ok (result,current,
        fun returned => {initial with budget := returned.budget}) ∧
      Meaning plane count index inside initial current result := by
  obtain ⟨turn, widened, numerator, denominator⟩ := PointMode.turn_exact plane
  have ratioReduced : turn.n.val < turn.d.val := by rwa [numerator,denominator]
  have ratioCap : turn.d.val ≤ 2^64 := by
    rw [denominator]
    have := plane.denominator.hBounds
    scalar_tac
  obtain ⟨relative, relativeCall, _, _, _, _⟩ :=
    Navier.PeriodicPatchTractionSource.RatioRelative.relative_slot_zero_returns
      turn index count ratioReduced ratioCap countMin countCap inside
  let geom : PointLoop.Geometry turn relative count index :=
    ⟨ratioReduced,ratioCap,countMin,countCap,inside,relativeCall⟩
  obtain ⟨⟨current,lower,upper,status,back⟩, loopCall, outcome⟩ :=
    PointLoop.loop_returns geom initial observe modesFit callsFit
  obtain ⟨backwards,visited,completed,weights,prior,ending⟩ := outcome
  have coverage : Processed initial completed visited := ⟨prior.modes,prior.calls,prior.spent,prior.observed⟩
  cases status with
  | Err error =>
    refine ⟨.Err error,current,?_,?_⟩
    · simp! only [point, widened, relativeCall, core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_ok, scale_call, loopCall,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame, backwards]
      rfl
    · exact ⟨visited,completed,ending.1,coverage,ending.2⟩
  | Ok done =>
    cases done
    obtain ⟨complete,same⟩ := ending
    subst visited
    subst current
    have bandCap : band count ≤ 2^52 := by unfold band; omega
    have lowerFit : -(2^118) ≤ lower.val ∧ lower.val ≤ 2^118 := by
      rw [prior.lowerExact]
      exact PointLoop.sum_bound _ _ bandCap
    have upperFit : -(2^118) ≤ upper.val ∧ upper.val ≤ 2^118 := by
      rw [prior.upperExact]
      exact PointLoop.sum_bound _ _ bandCap
    let divisor := UScalar.hcast .I128 count
    have divisorValue : divisor.val = count.val := by
      have fits : (count.val : ℤ) ≤ IScalar.max .I128 := by scalar_tac
      simpa only [divisor,lift,spec_ok] using UScalar.hcast_inBounds_spec .I128 count fits
    have divisorPositive : 0 < divisor.val := by rw [divisorValue]; omega
    have divisorReal : (divisor.val : ℝ) = count.val := by exact_mod_cast divisorValue
    obtain ⟨floored, floorCall, floorValue, _, _⟩ := floor_returns lower divisor divisorPositive lowerFit
    obtain ⟨ceiled, ceilCall, upperRound⟩ := ceil_returns upper divisor divisorPositive upperFit
    have positiveR : 0 < (divisor.val : ℝ) := by exact_mod_cast divisorPositive
    have lowerRound : (floored.val : ℝ) ≤ (lower.val : ℝ) / (divisor.val : ℝ) := by
      apply (le_div_iff₀ positiveR).2
      rw [floorValue]
      exact_mod_cast Int.ediv_mul_le lower.val divisorPositive.ne'
    let target := Navier.Grid3.XPatchPressure.point count.val
      ((plane.numerator.val : ℝ) / plane.denominator.val) ⟨index.val,inside⟩
    have countPositive : 0 < count.val := by omega
    have clamp := Navier.Grid3.XPatchPointWeights.point_clamp_of_rounded countPositive
      ((turn.n.val : ℝ) / turn.d.val) ⟨index.val,inside⟩
      (fun m => (weights m).lower) (fun m => (weights m).upper) floored.val ceiled.val
      (fun k member => prior.enclosed k (Finset.mem_range.mp member))
      (by simpa only [divisorReal,prior.lowerExact,band] using lowerRound)
      (by simpa only [divisorReal,prior.upperExact,band] using upperRound)
    rw [numerator,denominator] at clamp
    change max ((floored.val : ℝ) / Q) (-1) ≤ target ∧ target ≤ min ((ceiled.val : ℝ) / Q) 1 at clamp
    let a := if (negativeScale).val < floored.val then floored else negativeScale
    let b := if (scaleWord).val < ceiled.val then scaleWord else ceiled
    obtain ⟨meaningLo,meaningHi⟩ := clamp_exact floored ceiled
    change (a.val : ℝ) / Q = _ at meaningLo
    change (b.val : ℝ) / Q = _ at meaningHi
    rw [←meaningLo,←meaningHi] at clamp
    have unit : -1 ≤ target ∧ target ≤ 1 := abs_le.mp
      (Navier.Grid3.XPatchWeightClamps.point_abs_le_one countPositive _ ⟨index.val,inside⟩)
    have aLower : -1 ≤ (a.val : ℝ)/Q := by rw [meaningLo]; exact le_max_right _ _
    have bUpper : (b.val : ℝ)/Q ≤ 1 := by rw [meaningHi]; exact min_le_right _ _
    have aCast := cast_i64 aLower (clamp.1.trans unit.2)
    have bCast := cast_i64 (unit.1.trans clamp.2) bUpper
    have aCall : NavierXPatchWeightPointCapture.core.cmp.Ord.max.default core.cmp.OrdI128
        floored negativeScale = ok a := max_call _ _
    have bCall : NavierXPatchWeightPointCapture.core.cmp.Ord.min.trait_default core.cmp.OrdI128
        ceiled scaleWord = ok b := min_call _ _
    let output : PatchWeight3 := ⟨IScalar.cast .I64 a, IScalar.cast .I64 b⟩
    refine ⟨.Ok output,completed, ?_, ?_⟩
    · simp! only [point, widened, relativeCall, core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_ok, scale_call, loopCall, lift, ← show divisor = UScalar.hcast .I128 count from rfl,
        floorCall,negative_call,aCall,ceilCall,bCall,backwards,output]
    · refine ⟨?_,coverage⟩
      change ((IScalar.cast .I64 a).val : ℝ) / Q ≤ target ∧ target ≤ ((IScalar.cast .I64 b).val : ℝ) / Q
      rwa [aCast,bCast]

end Navier.XPatchWeightPointCapture.PointEnclosure

/-- info: 'Navier.XPatchWeightPointCapture.PointEnclosure.point_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchWeightPointCapture.PointEnclosure.point_returns
