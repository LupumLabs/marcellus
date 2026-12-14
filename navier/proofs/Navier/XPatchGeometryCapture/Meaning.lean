import Navier.XPatchGeometryCapture.Funs
import Navier.PeriodicPatchTractionSource.RatioRelative

/-! Exact normalization and typed rejection for the emitted patch constructors. -/

namespace Navier.XPatchGeometryCapture

open Aeneas Aeneas.Std Result WP
open NavierXPatchGeometryCapture
open cartesian.grid3 (Axis3)
open cartesian.stokes3.stress.patch (PatchOrientation3 PeriodicPatch3 RationalTurn3 TurnSpan3)
open cartesian.stokes3.stress.patch.geometry (gcd)

set_option autoImplicit false

private abbrev turnNew := cartesian.stokes3.stress.patch.geometry.RationalTurn3.new
private abbrev spanNew := cartesian.stokes3.stress.patch.geometry.TurnSpan3.new
private abbrev spanFull := cartesian.stokes3.stress.patch.geometry.TurnSpan3.full
private abbrev patchNew := cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.new

/-- The stored words divide the specified natural pair by its exact gcd. -/
structure LowestTerms (n d num den : Nat) : Prop where
  numerator : num = n / Nat.gcd n d
  denominator : den = d / Nat.gcd n d

theorem LowestTerms.numerator_mul {n d num den : Nat} (words : LowestTerms n d num den) :
    num * Nat.gcd n d = n := by
  rw [words.numerator, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

theorem LowestTerms.denominator_mul {n d num den : Nat} (words : LowestTerms n d num den) :
    den * Nat.gcd n d = d := by
  rw [words.denominator, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

theorem LowestTerms.coprime {n d num den : Nat} (words : LowestTerms n d num den) (positive : 0 < d) :
    Nat.Coprime num den := by
  rw [words.numerator, words.denominator]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n positive)

theorem LowestTerms.value {n d num den : Nat} (words : LowestTerms n d num den) (positive : 0 < d) :
    (num : ℝ) / (den : ℝ) = (n : ℝ) / (d : ℝ) := by
  have common : (Nat.gcd n d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_right n positive).ne'
  have exactNum : (num : ℝ) * (Nat.gcd n d : ℝ) = (n : ℝ) := by exact_mod_cast words.numerator_mul
  have exactDen : (den : ℝ) * (Nat.gcd n d : ℝ) = (d : ℝ) := by exact_mod_cast words.denominator_mul
  rw [← mul_div_mul_right _ _ common, exactNum, exactDen]

/-- The new capture uses the exact Euclidean loop already checked for Ratio. -/
theorem gcd_contact (a b : U128) :
    gcd a b = NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.geometry.gcd a b := rfl

private theorem divide_pair (n d : U32) (positive : 0 < d.val) :
    ∃ (common : U128) (num den : U32),
      gcd (core.convert.num.FromU128U32.from n) (core.convert.num.FromU128U32.from d) = ok common ∧
      n / (UScalar.cast .U32 common) = ok num ∧ d / (UScalar.cast .U32 common) = ok den ∧
      LowestTerms n.val d.val num.val den.val := by
  let a := core.convert.num.FromU128U32.from n
  let b := core.convert.num.FromU128U32.from d
  obtain ⟨common, called, value⟩ := Navier.PeriodicPatchTractionSource.RatioRelative.gcd_returns a b
  have commonWord : common.val = Nat.gcd n.val d.val := by
    simpa only [a, b, core.convert.num.FromU128U32.from_val_eq] using value
  have width : common.val < 2 ^ UScalarTy.U32.numBits := by
    have bound : common.val ≤ d.val := by
      rw [commonWord]
      exact Nat.le_of_dvd positive (Nat.gcd_dvd_right n.val d.val)
    exact bound.trans_lt d.hBounds
  let divisor := UScalar.cast .U32 common
  have narrow : divisor.val = Nat.gcd n.val d.val := by
    change (UScalar.cast .U32 common).val = _
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt width, commonWord]
  have nonzero : divisor.val ≠ 0 := by
    rw [narrow]
    exact (Nat.gcd_pos_of_pos_right n.val positive).ne'
  obtain ⟨num, dividedNum, valueNum⟩ := spec_imp_exists (U32.div_spec n (y := divisor) nonzero)
  obtain ⟨den, dividedDen, valueDen⟩ := spec_imp_exists (U32.div_spec d (y := divisor) nonzero)
  exact ⟨common, num, den, (gcd_contact a b).trans called, dividedNum, dividedDen,
    ⟨by simpa only [narrow] using valueNum, by simpa only [narrow] using valueDen⟩⟩

/-- The original coordinate is reduced modulo its nonzero denominator. -/
structure TurnMeaning (rawNum rawDen : U32) (out : RationalTurn3) : Prop where
  denominatorPositive : 0 < rawDen.val
  reduced : out.numerator.val < out.denominator.val
  lowest : LowestTerms (rawNum.val % rawDen.val) rawDen.val out.numerator.val out.denominator.val

theorem turn_returns (n d : U32) (positive : 0 < d.val) :
    ∃ out, turnNew n d = ok (.Ok out) ∧ TurnMeaning n d out := by
  have nonzero : d ≠ 0#u32 := fun equal => positive.ne' (congrArg UScalar.val equal)
  obtain ⟨residue, remainder, exactRemainder⟩ := spec_imp_exists (U32.rem_spec n (y := d) positive.ne')
  obtain ⟨common, num, den, reducedBy, dividedNum, dividedDen, terms⟩ := divide_pair residue d positive
  have reduced : num.val < den.val := by
    apply Nat.lt_of_mul_lt_mul_right (a := Nat.gcd residue.val d.val)
    rw [terms.numerator_mul, terms.denominator_mul, exactRemainder]
    exact Nat.mod_lt _ positive
  refine ⟨⟨num, den⟩, ?_, ⟨positive, reduced, ?_⟩⟩
  · simp only [turnNew, cartesian.stokes3.stress.patch.geometry.RationalTurn3.new, if_neg nonzero,
      remainder, bind_tc_ok, lift, reducedBy, dividedNum, dividedDen]
  · rwa [exactRemainder] at terms

theorem turn_refuses (n d : U32) (zero : d.val = 0) :
    turnNew n d = ok (.Err .Geometry) := by
  have zeroWord : d = 0#u32 := UScalar.eq_of_val_eq zero
  simp only [turnNew, cartesian.stokes3.stress.patch.geometry.RationalTurn3.new, zeroWord, if_true]

/-- Successful source construction gives the exact residue and normalized words. -/
theorem turn_success (n d : U32) (out : RationalTurn3)
    (actual : turnNew n d = ok (.Ok out)) : TurnMeaning n d out := by
  by_cases zero : d.val = 0
  · rw [turn_refuses n d zero] at actual
    cases actual
  · obtain ⟨made, called, meaning⟩ := turn_returns n d (Nat.pos_of_ne_zero zero)
    have same := core.result.Result.Ok.inj (Result.ok.inj (actual.symm.trans called))
    exact same ▸ meaning

/-- A span is positive, at most one turn, and in lowest terms. -/
structure SpanMeaning (rawNum rawDen : U32) (out : TurnSpan3) : Prop where
  inputPositive : 0 < rawNum.val
  inputUnit : rawNum.val ≤ rawDen.val
  positive : 0 < out.numerator.val
  unit : out.numerator.val ≤ out.denominator.val
  lowest : LowestTerms rawNum.val rawDen.val out.numerator.val out.denominator.val

theorem span_returns (n d : U32) (positive : 0 < n.val) (unit : n.val ≤ d.val) :
    ∃ out, spanNew n d = ok (.Ok out) ∧ SpanMeaning n d out := by
  have dPositive := positive.trans_le unit
  have nNonzero : n ≠ 0#u32 := fun equal => positive.ne' (congrArg UScalar.val equal)
  have dNonzero : d ≠ 0#u32 := fun equal => dPositive.ne' (congrArg UScalar.val equal)
  have within : ¬d < n := fun exceeds => Nat.not_lt_of_ge unit ((UScalar.lt_equiv _ _).1 exceeds)
  obtain ⟨common, num, den, reducedBy, dividedNum, dividedDen, terms⟩ := divide_pair n d dPositive
  have numPositive : 0 < num.val := by
    by_contra! zero
    have value := terms.numerator_mul
    have vanished : num.val = 0 := by omega
    rw [vanished, Nat.zero_mul] at value
    omega
  have storedUnit : num.val ≤ den.val := by
    by_contra! order
    have scaled := Nat.mul_lt_mul_of_pos_right order (Nat.gcd_pos_of_pos_right n.val dPositive)
    rw [terms.numerator_mul, terms.denominator_mul] at scaled
    exact Nat.not_lt_of_ge unit scaled
  refine ⟨⟨num, den⟩, ?_, ⟨positive, unit, numPositive, storedUnit, terms⟩⟩
  simp only [spanNew, cartesian.stokes3.stress.patch.geometry.TurnSpan3.new, if_neg nNonzero,
    if_neg dNonzero, if_neg within, lift, bind_tc_ok, reducedBy, dividedNum, dividedDen]

theorem span_refuses (n d : U32) (invalid : n.val = 0 ∨ d.val < n.val) :
    spanNew n d = ok (.Err .Geometry) := by
  by_cases nz : n.val = 0
  · have word : n = 0#u32 := UScalar.eq_of_val_eq nz
    simp only [spanNew, cartesian.stokes3.stress.patch.geometry.TurnSpan3.new, word, if_true]
  · have nonzero : n ≠ 0#u32 := fun equal => nz (congrArg UScalar.val equal)
    by_cases dz : d.val = 0
    · have word : d = 0#u32 := UScalar.eq_of_val_eq dz
      simp only [spanNew, cartesian.stokes3.stress.patch.geometry.TurnSpan3.new, if_neg nonzero, word, if_true]
    · have dNonzero : d ≠ 0#u32 := fun equal => dz (congrArg UScalar.val equal)
      have exceeds : d < n := (UScalar.lt_equiv _ _).2 (invalid.resolve_left nz)
      simp only [spanNew, cartesian.stokes3.stress.patch.geometry.TurnSpan3.new, if_neg nonzero, if_neg dNonzero,
        if_pos exceeds]

/-- Successful source construction supplies both the original span admission
and its exact normalized positive words. -/
theorem span_success (n d : U32) (out : TurnSpan3)
    (actual : spanNew n d = ok (.Ok out)) : SpanMeaning n d out := by
  by_cases admitted : 0 < n.val ∧ n.val ≤ d.val
  · obtain ⟨made, called, meaning⟩ := span_returns n d admitted.1 admitted.2
    have same := core.result.Result.Ok.inj (Result.ok.inj (actual.symm.trans called))
    exact same ▸ meaning
  · rw [span_refuses n d (by omega)] at actual
    cases actual

theorem span_full_returns :
    spanFull = ok (⟨1#u32, 1#u32⟩ : TurnSpan3) := rfl

theorem SpanMeaning.full_iff {n d : U32} {out : TurnSpan3} (meaning : SpanMeaning n d out) :
    out.numerator.val = out.denominator.val ↔ n.val = d.val := by
  constructor
  · intro same
    calc
      _ = out.numerator.val * Nat.gcd n.val d.val := meaning.lowest.numerator_mul.symm
      _ = out.denominator.val * Nat.gcd n.val d.val := congrArg (· * Nat.gcd n.val d.val) same
      _ = _ := meaning.lowest.denominator_mul
  · intro same
    rw [meaning.lowest.numerator, meaning.lowest.denominator, same]

/-- The original arrays and orientation are the exact published patch fields. -/
theorem patch_returns (axis : Axis3) (orientation : PatchOrientation3) (plane : RationalTurn3)
    (starts : Std.Array RationalTurn3 2#usize) (spans : Std.Array TurnSpan3 2#usize) :
    patchNew axis orientation plane starts spans = ok (⟨axis, orientation, plane, starts, spans⟩ : PeriodicPatch3) :=
  rfl

end Navier.XPatchGeometryCapture

/-- info: 'Navier.XPatchGeometryCapture.turn_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchGeometryCapture.turn_success

/-- info: 'Navier.XPatchGeometryCapture.span_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchGeometryCapture.span_success
