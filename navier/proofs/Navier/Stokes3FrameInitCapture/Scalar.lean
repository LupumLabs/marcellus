import Navier.Stokes3ViscosityProducerCapture.FunsExternal

/-! Concrete scalar bindings for the full frame. Plain abs follows the checked
capture profile; overflowing release-profile abs is not identified with it. -/

open Aeneas Aeneas.Std Result Error WP

namespace NavierStokes3ViscosityProducerCapture

def I64.Insts.CoreConvertFromU32.from (value : Std.U32) : Result Std.I64 :=
  IScalar.tryMk .I64 (Int.ofNat value.val)

def I128.Insts.CoreConvertFromU64.from (value : Std.U64) : Result Std.I128 :=
  IScalar.tryMk .I128 (Int.ofNat value.val)

def core.num.I64.checked_neg (value : Std.I64) : Result (Option Std.I64) :=
  ok (IScalar.tryMkOpt .I64 (-value.val))

def core.num.I64.unsigned_abs (value : Std.I64) : Result Std.U64 :=
  ok ⟨BitVec.ofNat 64 value.val.natAbs⟩

def core.num.I32.unsigned_abs (value : Std.I32) : Result Std.U32 :=
  ok ⟨BitVec.ofNat 32 value.val.natAbs⟩

def core.num.I128.rem_euclid (numerator denominator : Std.I128) : Result Std.I128 :=
  if denominator.val = 0 then fail divisionByZero
  else if numerator.val = Std.I128.min ∧ denominator.val = -1 then fail integerOverflow
  else IScalar.tryMk .I128 (numerator.val % denominator.val)

def core.num.I128.abs (value : Std.I128) : Result Std.I128 :=
  IScalar.tryMk .I128 (Int.ofNat value.val.natAbs)

end NavierStokes3ViscosityProducerCapture

namespace Navier.Stokes3FrameInitCapture.Scalar

open NavierStokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem option_returns (ty : IScalarTy) (n : Int) (fit : IScalar.inBounds ty n) :
    ∃ out, IScalar.tryMkOpt ty n = some out ∧ out.val = n := by
  have meaning := IScalar.tryMkOpt_eq ty n
  cases call : IScalar.tryMkOpt ty n with
  | none => rw [call] at meaning; exact (meaning fit).elim
  | some out => rw [call] at meaning; exact ⟨out, rfl, meaning.1⟩

private theorem signed_returns (ty : IScalarTy) (n : Int) (fit : IScalar.inBounds ty n) :
    ∃ out, IScalar.tryMk ty n = ok out ∧ out.val = n := by
  obtain ⟨out, call, value⟩ := option_returns ty n fit
  exact ⟨out, by simp only [IScalar.tryMk, call, Result.ofOption], value⟩

private theorem signed_successful (ty : IScalarTy) (n : Int) (out : IScalar ty)
    (called : IScalar.tryMk ty n = ok out) : out.val = n := by
  have meaning := IScalar.tryMk_eq ty n
  rw [called] at meaning
  exact meaning.1

theorem from_u32_returns (value : U32) :
    ∃ out : I64, I64.Insts.CoreConvertFromU32.from value = ok out ∧ out.val = (value.val : Int) := by
  apply signed_returns
  have bound : value.val < 2^32 := value.hmax
  change -(2 : Int)^63 ≤ (value.val : Int) ∧ (value.val : Int) < (2 : Int)^63
  constructor <;> omega

theorem from_u64_returns (value : U64) :
    ∃ out : I128, I128.Insts.CoreConvertFromU64.from value = ok out ∧ out.val = (value.val : Int) := by
  apply signed_returns
  have bound : value.val < 2^64 := value.hmax
  change -(2 : Int)^127 ≤ (value.val : Int) ∧ (value.val : Int) < (2 : Int)^127
  constructor <;> omega

private theorem negation_fit (value : I64) (notMin : value.val ≠ I64.min) :
    IScalar.inBounds .I64 (-value.val) := by
  have lower := value.hmin
  have upper := value.hmax
  rw [I64.min_eq] at notMin
  change -(2 : Int)^63 ≤ value.val at lower
  change value.val < (2 : Int)^63 at upper
  change -(2 : Int)^63 ≤ -value.val ∧ -value.val < (2 : Int)^63
  constructor <;> omega

theorem checked_neg_returns (value : I64) (notMin : value.val ≠ I64.min) :
    ∃ out, core.num.I64.checked_neg value = ok (some out) ∧ out.val = -value.val := by
  obtain ⟨out, call, meaning⟩ := option_returns .I64 (-value.val) (negation_fit value notMin)
  exact ⟨out, congrArg ok call, meaning⟩

theorem checked_neg_successful (value out : I64)
    (called : core.num.I64.checked_neg value = ok (some out)) : out.val = -value.val := by
  have meaning := IScalar.tryMkOpt_eq .I64 (-value.val)
  change ok (IScalar.tryMkOpt .I64 (-value.val)) = ok (some out) at called
  rw [Result.ok.inj called] at meaning
  exact meaning.1

theorem unsigned_abs64_spec (value : I64) :
    core.num.I64.unsigned_abs value ⦃ out => out.val = value.val.natAbs ⦄ := by
  have bound : value.val.natAbs < 2^64 := by
    have lower := value.hmin
    have upper := value.hmax
    have integer : (value.val.natAbs : Int) < 2^64 := by
      rw [Int.natCast_natAbs, abs_lt]
      constructor <;> scalar_tac
    exact_mod_cast integer
  unfold core.num.I64.unsigned_abs
  simp only [spec_ok]
  change value.val.natAbs % 2^64 = value.val.natAbs
  exact Nat.mod_eq_of_lt bound

theorem unsigned_abs32_spec (value : I32) :
    core.num.I32.unsigned_abs value ⦃ out => out.val = value.val.natAbs ⦄ := by
  have bound : value.val.natAbs < 2^32 := by
    have lower := value.hmin
    have upper := value.hmax
    have integer : (value.val.natAbs : Int) < 2^32 := by
      rw [Int.natCast_natAbs, abs_lt]
      constructor <;> scalar_tac
    exact_mod_cast integer
  unfold core.num.I32.unsigned_abs
  simp only [spec_ok]
  change value.val.natAbs % 2^32 = value.val.natAbs
  exact Nat.mod_eq_of_lt bound

theorem rem_euclid_zero (value : I128) :
    core.num.I128.rem_euclid value 0#i128 = fail divisionByZero := by
  simp [core.num.I128.rem_euclid]

theorem rem_euclid_min_neg_one :
    core.num.I128.rem_euclid Aeneas.Std.core.num.I128.MIN (-1)#i128 = fail integerOverflow := by
  norm_num [core.num.I128.rem_euclid, Aeneas.Std.core.num.I128.MIN, I128.rMin, I128.min_eq]

theorem rem_euclid_returns (a b : I128) (nonzero : b.val ≠ 0)
    (safe : ¬ (a.val = I128.min ∧ b.val = -1)) :
    ∃ out, core.num.I128.rem_euclid a b = ok out ∧ out.val = a.val % b.val ∧
      0 ≤ out.val ∧ out.val < |b.val| := by
  have lower := Int.emod_nonneg a.val nonzero
  have upper := Int.emod_lt_abs a.val nonzero
  have bound : |b.val| ≤ (2 : Int)^127 := by
    rw [abs_le]
    have lo := b.hmin
    have hi := b.hmax
    change -(2 : Int)^127 ≤ b.val at lo
    change b.val < (2 : Int)^127 at hi
    constructor <;> omega
  have fit : IScalar.inBounds .I128 (a.val % b.val) := by
    change -(2 : Int)^127 ≤ a.val % b.val ∧ a.val % b.val < (2 : Int)^127
    constructor <;> omega
  obtain ⟨out, call, meaning⟩ := signed_returns .I128 _ fit
  refine ⟨out, ?_, meaning, by omega, by omega⟩
  simpa only [core.num.I128.rem_euclid, if_neg nonzero, if_neg safe] using call

theorem rem_euclid_successful (a b out : I128)
    (called : core.num.I128.rem_euclid a b = ok out) :
    b.val ≠ 0 ∧ ¬ (a.val = I128.min ∧ b.val = -1) ∧ out.val = a.val % b.val := by
  by_cases zero : b.val = 0
  · simp [core.num.I128.rem_euclid, zero] at called
  · by_cases exceptional : a.val = I128.min ∧ b.val = -1
    · simp [core.num.I128.rem_euclid, exceptional] at called
    · have call : IScalar.tryMk .I128 (a.val % b.val) = ok out := by
        simpa only [core.num.I128.rem_euclid, if_neg zero, if_neg exceptional] using called
      have meaning := IScalar.tryMk_eq .I128 (a.val % b.val)
      rw [call] at meaning
      exact ⟨zero, exceptional, meaning.1⟩

theorem abs_successful (value out : I128) (called : core.num.I128.abs value = ok out) :
    out.val = (value.val.natAbs : Int) ∧ value.val ≠ I128.min := by
  change IScalar.tryMk .I128 (Int.ofNat value.val.natAbs) = ok out at called
  have meaning : out.val = (value.val.natAbs : Int) := signed_successful .I128 _ out called
  refine ⟨meaning, ?_⟩
  intro atMin
  have upper := out.hmax
  rw [atMin, I128.min_eq] at meaning
  norm_num at meaning
  change out.val < (2 : Int)^127 at upper
  omega

theorem abs_returns (value : I128) (notMin : value.val ≠ I128.min) :
    ∃ out, core.num.I128.abs value = ok out ∧ out.val = (value.val.natAbs : Int) := by
  apply signed_returns
  have lower := value.hmin
  have upper := value.hmax
  rw [I128.min_eq] at notMin
  change -(2 : Int)^127 ≤ value.val at lower
  change value.val < (2 : Int)^127 at upper
  change -(2 : Int)^127 ≤ (value.val.natAbs : Int) ∧ (value.val.natAbs : Int) < (2 : Int)^127
  rw [Int.natCast_natAbs]
  constructor
  · exact le_trans (by norm_num) (abs_nonneg _)
  · rw [abs_lt]
    constructor <;> omega

end Navier.Stokes3FrameInitCapture.Scalar

/-- info: 'Navier.Stokes3FrameInitCapture.Scalar.from_u32_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Scalar.from_u32_returns

/-- info: 'Navier.Stokes3FrameInitCapture.Scalar.from_u64_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Scalar.from_u64_returns

/-- info: 'Navier.Stokes3FrameInitCapture.Scalar.checked_neg_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Scalar.checked_neg_returns

/-- info: 'Navier.Stokes3FrameInitCapture.Scalar.checked_neg_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Scalar.checked_neg_successful

/-- info: 'Navier.Stokes3FrameInitCapture.Scalar.unsigned_abs64_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Scalar.unsigned_abs64_spec

/-- info: 'Navier.Stokes3FrameInitCapture.Scalar.unsigned_abs32_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Scalar.unsigned_abs32_spec

/-- info: 'Navier.Stokes3FrameInitCapture.Scalar.rem_euclid_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Scalar.rem_euclid_zero

/-- info: 'Navier.Stokes3FrameInitCapture.Scalar.rem_euclid_min_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Scalar.rem_euclid_min_neg_one

/-- info: 'Navier.Stokes3FrameInitCapture.Scalar.rem_euclid_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Scalar.rem_euclid_returns

/-- info: 'Navier.Stokes3FrameInitCapture.Scalar.rem_euclid_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Scalar.rem_euclid_successful

/-- info: 'Navier.Stokes3FrameInitCapture.Scalar.abs_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Scalar.abs_successful

/-- info: 'Navier.Stokes3FrameInitCapture.Scalar.abs_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Scalar.abs_returns
