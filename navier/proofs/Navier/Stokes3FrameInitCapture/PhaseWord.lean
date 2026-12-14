import Navier.Stokes3FrameInitCapture.Funs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-! The actual Q64 turn word floors the complete signed rational input. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.PhaseWord

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

def represented (word : U64) : ℚ := (word.val : ℚ) / 2 ^ 64

def target (k : I128) (n d : U64) : ℚ := (k.val : ℚ) * n.val / d.val

private theorem word_value_returns (k : I128) (n d : U64) (positive : 0 < d.val) :
    ∃ out, row.word k n d = ok out ∧
      out.val = (((k.val % (d.val : Int)).toNat * n.val) % d.val) * 2 ^ 64 / d.val := by
  let wideD := core.convert.num.FromU128U64.from d
  let signedD := UScalar.hcast .I128 wideD
  have wideDValue : wideD.val = d.val := core.convert.num.FromU128U64.from_val_eq d
  have dBound : d.val < 2 ^ 64 := d.hmax
  have signedDValue : signedD.val = (d.val : Int) := by
    have bound : (wideD.val : Int) ≤ IScalar.max .I128 := by
      rw [wideDValue]
      rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]
      omega
    have meaning := UScalar.hcast_inBounds_spec .I128 wideD bound
    simpa only [lift, spec_ok, wideDValue] using meaning
  have signedPositive : 0 < signedD.val := by rw [signedDValue]; exact_mod_cast positive
  obtain ⟨remainder, remainderCall, remainderValue, remainderNonnegative, remainderUpper⟩ :=
    Scalar.rem_euclid_returns k signedD signedPositive.ne'
      (by intro bad; have := bad.2; omega)
  have remainderSmall : remainder.val < (d.val : Int) := by
    rw [← signedDValue]
    simpa only [abs_of_pos signedPositive] using remainderUpper
  let wideR := IScalar.hcast .U128 remainder
  have wideRValue : (wideR.val : Int) = remainder.val := by
    have bound : remainder.val ≤ UScalar.max .U128 := by
      rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
      omega
    have meaning := IScalar.hcast_inBounds_spec .U128 remainder ⟨remainderNonnegative, bound⟩
    simpa only [lift, spec_ok] using meaning
  have wideRSmall : wideR.val < d.val := by exact_mod_cast wideRValue ▸ remainderSmall
  have wideRFormula : wideR.val = (k.val % (d.val : Int)).toNat := by
    rw [signedDValue] at remainderValue
    omega
  let wideN := core.convert.num.FromU128U64.from n
  have wideNValue : wideN.val = n.val := core.convert.num.FromU128U64.from_val_eq n
  have productBound : wideR.val * wideN.val < 2 ^ 128 := by
    have first : wideR.val < 2 ^ 64 := wideRSmall.trans dBound
    have second : wideN.val < 2 ^ 64 := by rw [wideNValue]; exact n.hmax
    have product := Nat.mul_lt_mul'' first second
    norm_num at product ⊢
    exact product
  have productFits : wideR.val * wideN.val ≤ UScalar.max .U128 := by
    rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    omega
  obtain ⟨product, productCall, productValue⟩ := spec_imp_exists
    (UScalar.mul_spec (x := wideR) (y := wideN) productFits)
  obtain ⟨residue, residueCall, residueValue⟩ := spec_imp_exists
    (UScalar.rem_spec product (y := wideD) (by rw [wideDValue]; omega))
  have residueSmall : residue.val < d.val := by
    rw [residueValue, wideDValue]
    exact Nat.mod_lt _ positive
  have shiftedBound : residue.val * 2 ^ 64 < 2 ^ 128 := by
    have bound := Nat.mul_lt_mul_of_pos_right (residueSmall.trans dBound) (Nat.two_pow_pos 64)
    norm_num at bound ⊢
    exact bound
  obtain ⟨shifted, shiftedCall, shiftedValue, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec residue 64#i32 (by decide) (by decide))
  have shiftedExact : shifted.val = residue.val * 2 ^ 64 := by
    have countValue : (64#i32).toNat = 64 := by decide
    rw [countValue, Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.U128_numBits_eq] at shiftedValue
    simpa only [Nat.mod_eq_of_lt shiftedBound] using shiftedValue
  obtain ⟨quotient, quotientCall, quotientValue⟩ :=
    UScalar.div_spec shifted (y := wideD) (by rw [wideDValue]; omega)
  have quotientSmall : quotient.val < 2 ^ 64 := by
    rw [quotientValue, shiftedExact, wideDValue]
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right residueSmall (Nat.two_pow_pos 64)
  let out := UScalar.cast .U64 quotient
  have outValue : out.val = quotient.val := by
    rw [show out.val = quotient.val % 2 ^ 64 from UScalar.cast_val_eq .U64 quotient,
      Nat.mod_eq_of_lt quotientSmall]
  refine ⟨out, ?_, ?_⟩
  · unfold row.word
    simp only [lift, bind_tc_ok]
    change (do
      let r ← core.num.I128.rem_euclid k signedD
      let p ← IScalar.hcast .U128 r * wideN
      let s ← p % wideD
      let shifted ← s <<< 64#i32
      let q ← shifted / wideD
      ok (UScalar.cast .U64 q)) = ok out
    rw [remainderCall, bind_tc_ok]
    change (do
      let p ← wideR * wideN
      let s ← p % wideD
      let shifted ← s <<< 64#i32
      let q ← shifted / wideD
      ok (UScalar.cast .U64 q)) = ok out
    rw [productCall, bind_tc_ok, residueCall, bind_tc_ok, shiftedCall, bind_tc_ok,
      quotientCall, bind_tc_ok]
  · rw [outValue, quotientValue, shiftedExact, residueValue, productValue, wideDValue,
      wideNValue, wideRFormula]

private theorem fraction_residue (k : Int) (n d : Nat) (positive : 0 < d) :
    Int.fract ((k : ℚ) * n / d) = ((((k % (d : Int)).toNat * n) % d : Nat) : ℚ) / d := by
  have dPositive : (0 : Int) < d := by exact_mod_cast positive
  have rCast : ((k % (d : Int)).toNat : Int) = k % (d : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k dPositive.ne')
  have residueCast : ((((k % (d : Int)).toNat * n) % d : Nat) : Int) =
      (k * (n : Int)) % (d : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul, rCast]
    calc
      ((k % (d : Int)) * n) % d = ((k % (d : Int)) % d) * ((n : Int) % d) % d :=
        Int.mul_emod _ _ _
      _ = (k % (d : Int)) * ((n : Int) % d) % d := by rw [Int.emod_emod]
      _ = (k * (n : Int)) % (d : Int) := (Int.mul_emod _ _ _).symm
  have meaning : Int.fract (((k * (n : Int) : Int) : ℚ) / d) =
      (((k * (n : Int)) % (d : Int) : Int) : ℚ) / d :=
    Int.fract_div_intCast_eq_div_intCast_mod
  rw [← residueCast] at meaning
  simpa only [Int.cast_mul, Int.cast_natCast] using meaning

private theorem floor_residue (s d : Nat) :
    ⌊((s * 2 ^ 64 : Nat) : ℚ) / d⌋ = ((s * 2 ^ 64 / d : Nat) : Int) := by
  rw [Int.floor_div_natCast]
  simp only [Int.floor_natCast, Int.natCast_ediv]

theorem word_returns (k : I128) (n d : U64) (positive : 0 < d.val) :
    ∃ out, row.word k n d = ok out ∧
      (out.val : Int) = ⌊(2 ^ 64 : ℚ) * Int.fract (target k n d)⌋ := by
  obtain ⟨out, called, value⟩ := word_value_returns k n d positive
  refine ⟨out, called, ?_⟩
  have scaled : (2 ^ 64 : ℚ) * Int.fract (target k n d) =
      (((((k.val % (d.val : Int)).toNat * n.val) % d.val) * 2 ^ 64 : Nat) : ℚ) / d.val := by
    rw [target, fraction_residue k.val n.val d.val positive]
    push_cast
    ring
  rw [scaled, floor_residue]
  exact_mod_cast value

theorem word_successful (k : I128) (n d out : U64) (positive : 0 < d.val)
    (called : row.word k n d = ok out) :
    (out.val : Int) = ⌊(2 ^ 64 : ℚ) * Int.fract (target k n d)⌋ := by
  obtain ⟨actual, actualCall, value⟩ := word_returns k n d positive
  have same : actual = out := Result.ok.inj (actualCall.symm.trans called)
  simpa only [same] using value

theorem word_lift_successful (k : I128) (n d out : U64) (positive : 0 < d.val)
    (called : row.word k n d = ok out) :
    ∃ winding : Int, 0 ≤ target k n d - winding - represented out ∧
      target k n d - winding - represented out < 1 / (2 ^ 64 : ℚ) := by
  have value := word_successful k n d out positive called
  have lower := Int.floor_le ((2 ^ 64 : ℚ) * Int.fract (target k n d))
  have upper := Int.lt_floor_add_one ((2 ^ 64 : ℚ) * Int.fract (target k n d))
  rw [← value] at lower upper
  have fractional : target k n d - (⌊target k n d⌋ : ℚ) = Int.fract (target k n d) := rfl
  refine ⟨⌊target k n d⌋, ?_, ?_⟩
  · rw [fractional]
    dsimp only [represented]
    norm_num at lower ⊢
    linarith
  · rw [fractional]
    dsimp only [represented]
    norm_num at upper ⊢
    linarith

theorem word_lift (k : I128) (n d : U64) (positive : 0 < d.val) :
    ∃ out, row.word k n d = ok out ∧
      ∃ winding : Int, 0 ≤ target k n d - winding - represented out ∧
        target k n d - winding - represented out < 1 / (2 ^ 64 : ℚ) := by
  obtain ⟨out, called, _⟩ := word_returns k n d positive
  exact ⟨out, called, word_lift_successful k n d out positive called⟩

end Navier.Stokes3FrameInitCapture.PhaseWord

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWord.word_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWord.word_returns

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWord.word_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWord.word_successful

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWord.word_lift_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWord.word_lift_successful

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWord.word_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWord.word_lift
