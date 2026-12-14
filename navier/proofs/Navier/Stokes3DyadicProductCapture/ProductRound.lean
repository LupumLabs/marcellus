import Navier.Stokes3DyadicProductCapture.WideProduct
import Navier.Stokes3DyadicShiftCapture.Interval
import Mathlib.Data.Nat.Log

open Aeneas Aeneas.Std Result WP

namespace NavierStokes3DyadicProductCapture

open cartesian.stokes3.certificate
open cartesian.stokes3.certificate.dyadic

private abbrev raw (hi lo : U128) : Nat := hi.val * 2 ^ 128 + lo.val
private abbrev isUp : Direction → Bool
  | .Up => true
  | .Down => false

private theorem val0 (x : U128) : x = 0#u128 ↔ x.val = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩

private theorem width128 (m : U128) : m.val < 2 ^ 128 := m.hBounds

private theorem clz_val (x : U128) (positive : 0 < x.val) :
    (core.num.U128.leading_zeros x).val = 128 - Nat.log 2 x.val - 1 := by
  have nz : x.bv ≠ 0 := by
    intro h
    have result : x.bv.toNat = 0 := congrArg BitVec.toNat h
    exact (Nat.ne_of_gt positive) result
  simp only [core.num.U128.leading_zeros, Aeneas.Std.BitVec.leadingZeros,
    nz, if_false, UScalar.val]
  change (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  omega

private theorem length_of_product (hi lo : U128)
    (lower : 2 ^ 238 ≤ raw hi lo) (upper : raw hi lo < 2 ^ 240) :
    ∃ l, bit_length hi lo = ok l ∧
      l.val = if raw hi lo < 2 ^ 239 then 239 else 240 := by
  have lowWord := width128 lo
  have logLow : 2 ^ 110 ≤ hi.val := by norm_num [raw] at lower lowWord ⊢; omega
  have logHigh : hi.val < 2 ^ 112 := by norm_num [raw] at upper ⊢; omega
  have positive : 0 < hi.val := by norm_num at logLow; omega
  have highNZ : hi ≠ 0#u128 := fun h => (Nat.ne_of_gt positive) ((val0 hi).mp h)
  have clz := clz_val hi positive
  have log : Nat.log 2 hi.val = if raw hi lo < 2 ^ 239 then 110 else 111 := by
    split_ifs with h
    · apply Nat.log_eq_of_pow_le_of_lt_pow logLow
      norm_num [raw] at h ⊢
      omega
    · have hb : 2 ^ 111 ≤ hi.val := by norm_num [raw] at h lowWord ⊢; omega
      exact Nat.log_eq_of_pow_le_of_lt_pow hb logHigh
  let z := core.num.U128.leading_zeros hi
  have zval : z.val = 128 - (if raw hi lo < 2 ^ 239 then 110 else 111) - 1 := by
    dsimp only [z]
    rw [clz, log]
  have subfit : z.val ≤ (256#u32).val := by
    rw [zval]
    split <;> decide
  obtain ⟨l, call, val, _⟩ := spec_imp_exists (U32.sub_spec subfit)
  refine ⟨l, ?_, ?_⟩
  · simp [bit_length, highNZ, lift, bind_tc_ok,
      ← show z = core.num.U128.leading_zeros hi by rfl, call]
  · rw [val, zval]
    split <;> decide

private theorem mask_for (x m : U128) (s : Nat) (hm : m.val = 2 ^ s - 1) :
    (x &&& m).val = x.val % 2 ^ s := by
  change (x.bv &&& m.bv).toNat = _
  rw [BitVec.toNat_and]
  change x.val &&& m.val = _
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem val_or (x y : U128) : (x ||| y).val = x.val ||| y.val :=
  BitVec.toNat_or _ _

private theorem displaced_product (hi lo : U128) (s : Nat) (hs : s ≤ 128) :
    raw hi lo / 2 ^ s = hi.val * 2 ^ (128 - s) + lo.val / 2 ^ s ∧
      raw hi lo % 2 ^ s = lo.val % 2 ^ s := by
  have powSplit : 2 ^ 128 = 2 ^ s * 2 ^ (128 - s) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have eq : raw hi lo = lo.val + 2 ^ s * (hi.val * 2 ^ (128 - s)) := by
    rw [raw, powSplit]
    ring
  rw [eq]
  constructor
  · rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < (2 : Nat)))]
    exact Nat.add_comm _ _
  · exact Nat.add_mul_mod_self_left _ _ _

private theorem u32_i64_call (x : U32) :
    ∃ y, I64.Insts.CoreConvertFromU32.from x = ok y ∧ y.val = x.val := by
  refine ⟨⟨BitVec.ofInt 64 x.val⟩, rfl, ?_⟩
  change (BitVec.ofInt 64 x.val).toInt = x.val
  have hx : x.val < 4294967296 := x.lt_succ_max
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · simp
  · change (x.val : Int) < 9223372036854775808
    omega

private theorem abs_i128_call (x : I128) :
    ∃ y, core.num.I128.unsigned_abs x = ok y ∧ y.val = x.val.natAbs := by
  refine ⟨⟨BitVec.ofNat 128 x.val.natAbs⟩, rfl, ?_⟩
  change (BitVec.ofNat 128 x.val.natAbs).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have hx := x.hBounds
  change -2 ^ 127 ≤ x.val ∧ x.val < 2 ^ 127 at hx
  omega

private theorem exact_i32_cast (x : I64) :
    ∃ out, I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from x = ok out ∧
      match out with
      | .Ok y => y.val = x.val
      | .Err _ => ¬ IScalar.inBounds .I32 x.val := by
  have h := IScalar.tryMkOpt_eq .I32 x.val
  generalize hcall : IScalar.tryMkOpt .I32 x.val = returned at h
  cases returned with
  | none =>
    refine ⟨.Err (), ?_, h⟩
    simp only [I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from, hcall]
  | some y =>
    refine ⟨.Ok y, ?_, h.1⟩
    simp only [I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from, hcall]

private theorem drop_u128 (x : U128) (shift : U32) (h : shift.val < 128) :
    ∃ y, (x >>> shift) = ok y ∧ y.val = x.val / 2 ^ shift.val := by
  obtain ⟨y, call, val, _⟩ := spec_imp_exists (U128.ShiftRight_spec x shift h)
  exact ⟨y, call, by simpa only [Nat.shiftRight_eq_div_pow] using val⟩

private theorem lift_u128 (x : U128) (shift : U32) (h : shift.val < 128)
    (fit : x.val * 2 ^ shift.val < 2 ^ 128) :
    ∃ y, (x <<< shift) = ok y ∧ y.val = x.val * 2 ^ shift.val := by
  obtain ⟨y, call, val, _⟩ := spec_imp_exists (U128.ShiftLeft_spec x shift h)
  refine ⟨y, call, ?_⟩
  rw [val, Nat.shiftLeft_eq, U128.size_eq]
  change (x.val * 2 ^ shift.val) % (2 ^ 128) = _
  exact Nat.mod_eq_of_lt fit

private def discarded (lo mask : U128) : Bool := decide ((lo &&& mask) ≠ 0#u128)

private theorem kept_piece (hi lo : U128) (shift : U32)
    (shiftPos : 0 < shift.val) (shiftLt : shift.val < 128)
    (fit : raw hi lo / 2 ^ shift.val < 2 ^ 120) :
    ∃ right width left bit mask,
      (lo >>> shift) = ok right ∧
      (128#u32 - shift) = ok width ∧
      (hi <<< width) = ok left ∧
      (1#u128 <<< shift) = ok bit ∧
      (bit - 1#u128) = ok mask ∧
      (right ||| left).val = raw hi lo / 2 ^ shift.val ∧
      discarded lo mask = decide (raw hi lo % 2 ^ shift.val ≠ 0) := by
  obtain ⟨right, rc, rv⟩ := drop_u128 lo shift shiftLt
  have shiftLe : shift.val ≤ (128#u32).val := shiftLt.le
  obtain ⟨width, wc, wv, _⟩ := spec_imp_exists (U32.sub_spec shiftLe)
  have widthVal : width.val = 128 - shift.val := wv
  have widthLt : width.val < 128 := by rw [widthVal]; omega
  obtain ⟨eqDiv, eqMod⟩ := displaced_product hi lo shift.val shiftLe
  have leftFit : hi.val * 2 ^ width.val < 2 ^ 128 := by
    rw [widthVal]
    rw [eqDiv] at fit
    have bound : (2 ^ 120 : Nat) < 2 ^ 128 := by decide
    omega
  obtain ⟨left, lc, lv⟩ := lift_u128 hi width widthLt leftFit
  have bitFit : (1#u128).val * 2 ^ shift.val < 2 ^ 128 := by
    change 1 * 2 ^ shift.val < _
    rw [Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) shiftLt
  obtain ⟨bit, bc, bv⟩ := lift_u128 (1#u128) shift shiftLt bitFit
  have bv' : bit.val = 2 ^ shift.val := by simpa using bv
  have mf : (1#u128).val ≤ bit.val := by
    change 1 ≤ bit.val
    rw [bv']
    exact Nat.pow_pos (by decide)
  obtain ⟨mask, mc, mv, _⟩ := spec_imp_exists (U128.sub_spec mf)
  refine ⟨right, width, left, bit, mask, rc, wc, lc, bc, mc, ?_, ?_⟩
  · have rightLt : right.val < 2 ^ width.val := by
      rw [rv, widthVal, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < (2 : Nat))),
        ← Nat.pow_add]
      have powers : 128 - shift.val + shift.val = 128 := by omega
      rw [powers]
      exact width128 lo
    rw [val_or, Nat.or_comm, lv, Nat.mul_comm hi.val, ← Nat.two_pow_add_eq_or_of_lt rightLt,
      rv, widthVal, Nat.mul_comm _ hi.val]
    exact eqDiv.symm
  · unfold discarded
    have mm : mask.val = 2 ^ shift.val - 1 := by rw [mv, bv']; rfl
    simp only [ne_eq, val0, mask_for lo mask shift.val mm, eqMod]

private def productShift (n : Nat) : Nat :=
  if n < 2 ^ 239 then 119 else 120

private def roundedMagnitude (negative : Bool) (direction : Direction) (n : Nat) : Nat :=
  let scale := 2 ^ productShift n
  n / scale + if n % scale = 0 ∨ isUp direction = negative then 0 else 1

private def normalizedMagnitude (u : Nat) : Nat :=
  if u = 2 ^ 120 then 2 ^ 119 else u

private def packedExponent (e : Int) (n u : Nat) : Int :=
  e + (productShift n : Int) + if u = 2 ^ 120 then 1 else 0

def RoundMeaning (negative : Bool) (direction : Direction) (e : Int) (n : Nat) :
    core.result.Result dyadic.Dyadic CertificateRefusal → Prop :=
  let u := roundedMagnitude negative direction n
  let magnitude := normalizedMagnitude u
  let exponent := packedExponent e n u
  fun result => match result with
  | .Ok dyadic =>
    dyadic.mantissa.val = (if negative then -(magnitude : Int) else (magnitude : Int)) ∧
      dyadic.exponent.val = exponent
  | .Err error => error = .Capacity ∧ ¬ IScalar.inBounds .I32 exponent

private theorem product_window (n : Nat) (hn : 2 ^ 238 ≤ n) (hn' : n < 2 ^ 240) :
    0 < productShift n ∧ productShift n < 128 ∧
    2 ^ 119 ≤ n / 2 ^ productShift n ∧ n / 2 ^ productShift n < 2 ^ 120 := by
  unfold productShift
  split_ifs with splitAt
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by decide)]
      exact hn
    · rw [Nat.div_lt_iff_lt_mul (by decide)]
      exact splitAt
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by decide)]
      exact Nat.le_of_not_lt splitAt
    · rw [Nat.div_lt_iff_lt_mul (by decide)]
      exact hn'

private abbrev directionEq :=
  Direction.Insts.CoreCmpPartialEqDirection.eq

private theorem directionEq_up (d : Direction) : directionEq d .Up = ok (isUp d) := by
  cases d
  · unfold directionEq Direction.Insts.CoreCmpPartialEqDirection.eq
    have different : (0#isize) ≠ 1#isize := by
      intro h
      have hv := IScalar.val_eq_of_eq h
      simp at hv
    change ok (decide ((0#isize) = 1#isize)) = ok false
    rw [decide_eq_false different]
  · change ok (decide ((1#isize) = 1#isize)) = ok true
    simp

private theorem dyadicBits : DYADIC_BITS = 120#u32 := DYADIC_BITS.eq_def
private theorem topWord : TOP = ok (1329227995784915872903807060280344576#u128) := by
  rw [TOP.eq_def, dyadicBits]
  rfl
private theorem halfWord : HALF = ok (664613997892457936451903530140172288#u128) := by
  rw [HALF.eq_def, dyadicBits]
  rfl

private theorem increment (kept : U128) (h : kept.val < 2 ^ 120)
    (negative lost : Bool) (direction : Direction) :
    ∃ w, (if lost then do
      let b ← directionEq direction .Up
      if b != negative then kept + 1#u128 else ok kept
    else ok kept) = ok w ∧
      w.val = kept.val + if !lost || isUp direction == negative then 0 else 1 := by
  have fits : kept.val + (1#u128).val ≤ U128.max := by
    rw [U128.max_eq]
    change kept.val + 1 ≤ 2 ^ 128 - 1
    norm_num at h ⊢
    omega
  obtain ⟨next, called, nv⟩ := spec_imp_exists (U128.add_spec fits)
  cases lost <;> cases negative <;> cases direction <;>
    first
    | exact ⟨next, by simp [directionEq_up, called], nv⟩
    | exact ⟨kept, by simp [directionEq_up], by simp [isUp]⟩

private theorem carry_pack (u : U128) (e : I64) (bound : e.val < 2 ^ 33) :
    ∃ w t, (if u = 1329227995784915872903807060280344576#u128 then do
      let half ← HALF
      let next ← e + 1#i64
      ok (half, next)
    else ok (u, e)) = ok (w, t) ∧ w.val = normalizedMagnitude u.val ∧
      t.val = e.val + if u.val = 2 ^ 120 then 1 else 0 := by
  by_cases h : u.val = 2 ^ 120
  · have eq : u = 1329227995784915872903807060280344576#u128 := UScalar.eq_of_val_eq h
    have emin := e.hmin
    have fitLo : I64.min ≤ e.val + (1#i64).val := by
      rw [I64.min_eq]
      change -(2 ^ 63) ≤ e.val + 1
      change -(2 ^ 63) ≤ e.val at emin
      omega
    have fitHi : e.val + (1#i64).val ≤ I64.max := by
      rw [I64.max_eq]
      change e.val + 1 ≤ 2 ^ 63 - 1
      norm_num at bound ⊢
      omega
    obtain ⟨next, call, nv⟩ := spec_imp_exists (I64.add_spec fitLo fitHi)
    refine ⟨664613997892457936451903530140172288#u128, next, ?_, ?_, ?_⟩
    · simp [eq, halfWord, call]
    · simp [normalizedMagnitude, h]
    · rw [if_pos h]
      exact nv
  · have ne : u ≠ 1329227995784915872903807060280344576#u128 := fun eq =>
      h (UScalar.val_eq_of_eq eq)
    exact ⟨u, e, by simp [ne], by rw [normalizedMagnitude, if_neg h],
      by rw [if_neg h, Int.add_zero]⟩

private theorem finalize_mantissa (w : U128) (negative : Bool) (hi : w.val < 2 ^ 120) :
    ∃ m, (if negative then -. (UScalar.hcast .I128 w) else ok (UScalar.hcast .I128 w)) =
        ok m ∧ m.val = if negative then -(w.val : Int) else (w.val : Int) := by
  have fit : w.val ≤ IScalar.max .I128 := by
    rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]
    norm_num at hi ⊢
    omega
  obtain ⟨v, vc, vv⟩ := spec_imp_exists (UScalar.hcast_inBounds_spec .I128 w fit)
  change ok (UScalar.hcast .I128 w) = ok v at vc
  have exactCast : (UScalar.hcast .I128 w).val = (w.val : Int) :=
    (Result.ok.inj vc).symm ▸ vv
  cases negative
  · exact ⟨UScalar.hcast .I128 w, rfl, exactCast⟩
  · have safe : (UScalar.hcast .I128 w).val ≠ IScalar.min .I128 := by
      rw [exactCast, IScalar.min_IScalarTy_I128_eq, I128.min_eq]
      norm_num
      omega
    obtain ⟨m, call, mv⟩ := spec_imp_exists (IScalar.neg_step (UScalar.hcast .I128 w) safe)
    exact ⟨m, call, mv.trans (congrArg Neg.neg exactCast)⟩

private theorem bounded_magnitude (n : Nat) (negative : Bool) (d : Direction)
    (lo : 2 ^ 238 ≤ n) (hi : n < 2 ^ 240) :
    2 ^ 119 ≤ roundedMagnitude negative d n ∧ roundedMagnitude negative d n ≤ 2 ^ 120 := by
  obtain ⟨_, _, qLo, qHi⟩ := product_window n lo hi
  unfold roundedMagnitude
  dsimp only
  split_ifs <;> omega

private theorem normal_magnitude (u : Nat) (lo : 2 ^ 119 ≤ u) (hi : u ≤ 2 ^ 120) :
    2 ^ 119 ≤ normalizedMagnitude u ∧ normalizedMagnitude u < 2 ^ 120 := by
  unfold normalizedMagnitude
  split_ifs with h
  · exact ⟨by decide, by decide⟩
  · exact ⟨lo, Nat.lt_of_le_of_ne hi h⟩

private theorem exact_normal_suffix (w : U128) (t : I64) (negative : Bool)
    (lo : 2 ^ 119 ≤ w.val) (hi : w.val < 2 ^ 120) :
    ∃ result,
    (do
      let i₁ ← lift (core.num.U128.leading_zeros w)
      let i₂ ← 128#u32 - i₁
      let normalizeShift ← DYADIC_BITS - i₂
      let w' ← w <<< normalizeShift
      let i₃ ← I64.Insts.CoreConvertFromU32.from normalizeShift
      let exponent ← t - i₃
      let r ← I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from exponent
      let r₁ ← core.result.Result.map_err
        dyadic.Dyadic.round.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCertificateRefusal r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r₁
      match cf with
      | .Continue val =>
        let mantissa ← lift (UScalar.hcast .I128 w')
        if negative then
          let mantissa₁ ← -. mantissa
          ok (core.result.Result.Ok ({ mantissa := mantissa₁, exponent := val } : dyadic.Dyadic))
        else ok (core.result.Result.Ok ({ mantissa, exponent := val } : dyadic.Dyadic))
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          dyadic.Dyadic (core.convert.FromSame CertificateRefusal) residual) = ok result ∧
      match result with
      | .Ok y => y.mantissa.val = (if negative then -(w.val : Int) else (w.val : Int)) ∧
          y.exponent.val = t.val
      | .Err error => error = .Capacity ∧ ¬ IScalar.inBounds .I32 t.val := by
  have positive : 0 < w.val := by norm_num at lo; omega
  have hw := clz_val w positive
  have log : Nat.log 2 w.val = 119 := Nat.log_eq_of_pow_le_of_lt_pow lo hi
  have clzWord : core.num.U128.leading_zeros w = 8#u32 := by
    apply UScalar.eq_of_val_eq
    rw [hw, log]
    decide
  have sub₁ : (128#u32 - 8#u32) = ok (120#u32) := rfl
  have sub₂ : (120#u32 - 120#u32) = ok (0#u32) := rfl
  have left : (w <<< 0#u32) = ok w := by
    obtain ⟨y, call, yv⟩ := lift_u128 w (0#u32) (by decide) (by
      change w.val * 1 < 2 ^ 128
      simpa only [Nat.mul_one] using width128 w)
    have same : y = w := UScalar.eq_of_val_eq (yv.trans (Nat.mul_one _))
    exact same ▸ call
  obtain ⟨zero, zeroCall, zeroVal⟩ := u32_i64_call (0#u32)
  have zeroEq : zero = 0#i64 := IScalar.eq_of_val_eq zeroVal
  rw [zeroEq] at zeroCall
  have sub₃ : (t - 0#i64) = ok t := by
    have low : I64.min ≤ t.val - (0#i64).val := by
      have h := t.hmin
      rw [I64.min_eq]
      change -9223372036854775808 ≤ t.val at h
      change -9223372036854775808 ≤ t.val - 0
      omega
    have high : t.val - (0#i64).val ≤ I64.max := by
      have h := t.hmax
      rw [I64.max_eq]
      change t.val < 9223372036854775808 at h
      change t.val - 0 ≤ 9223372036854775807
      omega
    obtain ⟨y, call, yv⟩ := spec_imp_exists (I64.sub_spec low high)
    have same : y = t := IScalar.eq_of_val_eq (yv.trans (Int.sub_zero _))
    exact same ▸ call
  obtain ⟨r, rc, rm⟩ := exact_i32_cast t
  cases r with
  | Err x =>
    refine ⟨.Err .Capacity, ?_, rfl, rm⟩
    simp only [clzWord, lift, bind_tc_ok, sub₁, dyadicBits, sub₂, left, zeroCall, sub₃, rc]
    cases x
    rfl
  | Ok exponent =>
    obtain ⟨m, mc, mv⟩ := finalize_mantissa w negative hi
    refine ⟨.Ok ⟨m, exponent⟩, ?_, mv, rm⟩
    simp only [clzWord, lift, bind_tc_ok, sub₁, dyadicBits, sub₂, left, zeroCall, sub₃, rc]
    cases negative
    · change ok (core.result.Result.Ok (⟨UScalar.hcast .I128 w, exponent⟩ : dyadic.Dyadic)) = _
      change ok (UScalar.hcast .I128 w) = ok m at mc
      rw [Result.ok.inj mc]
    · change (do
        let m' ← -. (UScalar.hcast .I128 w)
        ok (core.result.Result.Ok (⟨m', exponent⟩ : dyadic.Dyadic))) = _
      change (-. (UScalar.hcast .I128 w)) = ok m at mc
      rw [mc, bind_tc_ok]

private theorem exponent_with_shift (e : I64) (s : U32)
    (lo : -(2 ^ 32) ≤ e.val) (hi : e.val ≤ 2 ^ 32) (hs : s.val < 128) :
    ∃ i t, I64.Insts.CoreConvertFromU32.from s = ok i ∧ e + i = ok t ∧
      t.val = e.val + (s.val : Int) ∧ t.val < 2 ^ 33 := by
  obtain ⟨i, ic, iv⟩ := u32_i64_call s
  have lower : I64.min ≤ e.val + i.val := by
    rw [I64.min_eq, iv]
    norm_num at lo ⊢
    omega
  have upper : e.val + i.val ≤ I64.max := by
    rw [I64.max_eq, iv]
    norm_num at hi ⊢
    omega
  obtain ⟨t, tc, tv⟩ := spec_imp_exists (I64.add_spec lower upper)
  have tv' : t.val = e.val + (s.val : Int) := tv.trans (congrArg (e.val + ·) iv)
  refine ⟨i, t, ic, tc, tv', ?_⟩
  rw [tv']
  norm_num at hi ⊢
  omega

/-- Both directed roundings of the exact nonzero normalized-product magnitude. -/
theorem round_product_returns (negative : Bool) (hi lo : U128) (e : I64) (d : Direction)
    (lower : 2 ^ 238 ≤ raw hi lo) (upper : raw hi lo < 2 ^ 240)
    (eLo : -(2 ^ 32) ≤ e.val) (eHi : e.val ≤ 2 ^ 32) :
    ∃ result, capture_roots.round_dyadic negative (hi, lo) e false d = ok result ∧
      RoundMeaning negative d e.val (raw hi lo) result := by
  let n := raw hi lo
  obtain ⟨length, lenCall, lenVal⟩ := length_of_product hi lo lower upper
  have long : length > DYADIC_BITS := by
    change DYADIC_BITS < length
    rw [UScalar.lt_equiv, dyadicBits, lenVal]
    split <;> decide
  have sFit : DYADIC_BITS.val ≤ length.val := (UScalar.lt_equiv _ _).1 long |>.le
  obtain ⟨s, sc, sv, _⟩ := spec_imp_exists (U32.sub_spec sFit)
  have sVal : s.val = productShift n := by
    rw [sv, dyadicBits, lenVal, productShift]
    dsimp only [n]
    split <;> decide
  obtain ⟨sPos, sLt, _, fit⟩ := product_window n lower upper
  have sPos' : 0 < s.val := sVal ▸ sPos
  have sLt' : s.val < 128 := sVal ▸ sLt
  have small : ¬ s ≥ 128#u32 := by
    rw [not_le, UScalar.lt_equiv]
    exact sLt'
  obtain ⟨right, width, left, bit, mask, rc, wc, lc, bc, mc, keptVal, dropVal⟩ :=
    kept_piece hi lo s sPos' sLt' (sVal ▸ fit)
  let kept := right ||| left
  let lost := discarded lo mask
  have lostVal : lost = decide (n % 2 ^ productShift n ≠ 0) := dropVal.trans (by rw [sVal])
  have keptVal' : kept.val = n / 2 ^ productShift n := keptVal.trans (by rw [sVal])
  have keptFit : kept.val < 2 ^ 120 := keptVal' ▸ fit
  obtain ⟨c, t, cc, tc, tv, tBound⟩ := exponent_with_shift e s eLo eHi sLt'
  obtain ⟨u, uc, uv⟩ := increment kept keptFit negative lost d
  have uv' : u.val = roundedMagnitude negative d n := by
    rw [uv, keptVal', lostVal, roundedMagnitude]
    cases negative <;> cases d <;> by_cases h : n % 2 ^ productShift n = 0 <;> simp [h, isUp]
  obtain ⟨uLo, uHi⟩ := bounded_magnitude n negative d lower upper
  have uNZ : u ≠ 0#u128 := by
    intro eq
    have eq0 := (val0 u).mp eq
    rw [uv'] at eq0
    norm_num at uLo
    omega
  obtain ⟨w, exponent, nc, nv, ev⟩ := carry_pack u t tBound
  have wval : w.val = normalizedMagnitude (roundedMagnitude negative d n) := nv.trans (by rw [uv'])
  have exponentVal : exponent.val = packedExponent e.val n (roundedMagnitude negative d n) := by
    rw [ev, tv, sVal, uv', packedExponent]
  obtain ⟨wLo, wHi⟩ := normal_magnitude (roundedMagnitude negative d n) uLo uHi
  obtain ⟨out, outCall, outMeaning⟩ :=
    exact_normal_suffix w exponent negative (wval ▸ wLo) (wval ▸ wHi)
  refine ⟨out, ?_, ?_⟩
  · unfold capture_roots.round_dyadic dyadic.Dyadic.round
    have keptEq : right ||| left = kept := rfl
    have lostEq : (lo &&& mask != 0#u128) = lost := by
      unfold lost discarded
      rw [bne_eq, decide_not, beq_eq_decide]
    have lostCall : (if lost then ok true else ok false) = ok lost := by cases lost <;> rfl
    conv_lhs => whnf
    simp only [lenCall, bind_tc_ok, if_pos long, sc, if_neg small, rc, wc, lc, bc,
      mc, lift, keptEq, lostEq, cc, tc, topWord]
    conv_lhs =>
      arg 1
      change (do
        let k ← if lost then ok true else ok false
        ok (kept, t, k))
      rw [lostCall, bind_tc_ok]
    rw [bind_tc_ok]
    change (do
      let candidate ← (if lost then do
        let b ← directionEq d .Up
        if b != negative then kept + 1#u128 else ok kept
      else ok kept)
      if candidate = 0#u128 then ok (core.result.Result.Ok dyadic.Dyadic.ZERO)
      else
        let (magnitude, exponent2) ← (if candidate =
            1329227995784915872903807060280344576#u128 then do
          let magnitude3 ← HALF
          let exponent3 ← t + 1#i64
          ok (magnitude3, exponent3)
        else ok (candidate, t))
        let i₂ ← 128#u32 - core.num.U128.leading_zeros magnitude
        let normalizeShift ← DYADIC_BITS - i₂
        let w' ← magnitude <<< normalizeShift
        let i₃ ← I64.Insts.CoreConvertFromU32.from normalizeShift
        let exp ← exponent2 - i₃
        let r ← I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from exp
        let r₁ ← core.result.Result.map_err
          dyadic.Dyadic.round.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCertificateRefusal r ()
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r₁
        match cf with
        | .Continue val =>
          if negative then
            let mantissa ← -. (UScalar.hcast .I128 w')
            ok (core.result.Result.Ok ({ mantissa, exponent := val } : dyadic.Dyadic))
          else ok (core.result.Result.Ok
            ({ mantissa := UScalar.hcast .I128 w', exponent := val } : dyadic.Dyadic))
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            dyadic.Dyadic (core.convert.FromSame CertificateRefusal) residual) = _
    rw [uc, bind_tc_ok, if_neg uNZ, nc, bind_tc_ok]
    exact outCall
  · cases out with
    | Ok _ => exact ⟨outMeaning.1.trans (by rw [wval]), outMeaning.2.trans exponentVal⟩
    | Err _ => exact ⟨outMeaning.1, exponentVal ▸ outMeaning.2⟩

open NavierStokes3DyadicShiftCapture (NormalizedWord value)

private abbrev productPolarity (x y : dyadic.Dyadic) : Bool :=
  decide (x.mantissa.val < 0) != decide (y.mantissa.val < 0)

private theorem zero_val : (0#i128).val = 0 := by decide
private theorem zero_test (x : dyadic.Dyadic) :
    dyadic.Dyadic.is_zero x = ok (decide (x.mantissa.val = 0)) := by
  have meaning : x.mantissa = 0#i128 ↔ x.mantissa.val = 0 := by
    constructor
    · intro h
      exact (IScalar.val_eq_of_eq h).trans zero_val
    · intro h
      exact IScalar.eq_of_val_eq (h.trans zero_val.symm)
  simp only [dyadic.Dyadic.is_zero, meaning]

private theorem sign_test (x : dyadic.Dyadic) :
    dyadic.Dyadic.is_negative x = ok (decide (x.mantissa.val < 0)) := by
  simp only [dyadic.Dyadic.is_negative, IScalar.lt_equiv, zero_val]

private theorem add_exponents (x y : I32) :
    ∃ e, (core.convert.num.FromI64I32.from x + core.convert.num.FromI64I32.from y) =
        ok e ∧ e.val = x.val + y.val ∧ -(2 ^ 32) ≤ e.val ∧ e.val ≤ 2 ^ 32 := by
  let u := core.convert.num.FromI64I32.from x
  let v := core.convert.num.FromI64I32.from y
  have uv : u.val = x.val := core.convert.num.FromI64I32.from_val_eq _
  have vv : v.val = y.val := core.convert.num.FromI64I32.from_val_eq _
  have h : -(2 ^ 32) ≤ x.val + y.val ∧ x.val + y.val ≤ 2 ^ 32 := by
    have xLim : -2147483648 ≤ x.val ∧ x.val < 2147483648 := x.hBounds
    have yLim : -2147483648 ≤ y.val ∧ y.val < 2147483648 := y.hBounds
    norm_num
    omega
  have lo : I64.min ≤ u.val + v.val := by
    rw [I64.min_eq, uv, vv]
    norm_num at h ⊢
    omega
  have hi : u.val + v.val ≤ I64.max := by
    rw [I64.max_eq, uv, vv]
    norm_num at h ⊢
    omega
  obtain ⟨e, called, ev⟩ := spec_imp_exists (I64.add_spec lo hi)
  have v' : e.val = x.val + y.val := by rw [ev, uv, vv]
  exact ⟨e, called, v', v' ▸ h.1, v' ▸ h.2⟩

private theorem product_bounds (x y : Nat)
    (xlo : 2 ^ 119 ≤ x) (xhi : x < 2 ^ 120) (ylo : 2 ^ 119 ≤ y) (yhi : y < 2 ^ 120) :
    2 ^ 238 ≤ x * y ∧ x * y < 2 ^ 240 := by
  have lo : (2 ^ 119 : Nat) * 2 ^ 119 ≤ x * y := Nat.mul_le_mul xlo ylo
  have hi : x * y < (2 ^ 120 : Nat) * 2 ^ 120 :=
    Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt xhi) yhi (by decide)
  exact ⟨lo, hi⟩

def ProductMeaning (x y : dyadic.Dyadic) (d : Direction) :
    core.result.Result dyadic.Dyadic CertificateRefusal → Prop :=
  if x.mantissa.val = 0 ∨ y.mantissa.val = 0 then (· = .Ok dyadic.Dyadic.ZERO)
  else RoundMeaning (productPolarity x y) d (x.exponent.val + y.exponent.val)
    (x.mantissa.val.natAbs * y.mantissa.val.natAbs)

/-- The checked root returns canonical zero, a directed normalized word, or exponent Capacity. -/
theorem multiply_dyadic_returns (x y : dyadic.Dyadic) (d : Direction)
    (xNormal : NormalizedWord x.mantissa x.exponent)
    (yNormal : NormalizedWord y.mantissa y.exponent) :
    ∃ out, capture_roots.multiply_dyadic x y d = ok out ∧ ProductMeaning x y d out := by
  by_cases xZero : x.mantissa.val = 0
  · refine ⟨.Ok dyadic.Dyadic.ZERO, ?_, ?_⟩
    · simp [capture_roots.multiply_dyadic, dyadic.Dyadic.multiply, zero_test, xZero]
    · simp [ProductMeaning, xZero]
  by_cases yZero : y.mantissa.val = 0
  · refine ⟨.Ok dyadic.Dyadic.ZERO, ?_, ?_⟩
    · simp [capture_roots.multiply_dyadic, dyadic.Dyadic.multiply, zero_test, xZero, yZero]
    · simp [ProductMeaning, yZero]
  have xNorm := xNormal
  have yNorm := yNormal
  rw [NormalizedWord, if_neg xZero] at xNorm
  rw [NormalizedWord, if_neg yZero] at yNorm
  obtain ⟨w, wCall, wVal⟩ := abs_i128_call x.mantissa
  obtain ⟨z, zCall, zVal⟩ := abs_i128_call y.mantissa
  obtain ⟨hi, lo, productCall, productVal⟩ := wide_product_returns w z
  have natural : raw hi lo = x.mantissa.val.natAbs * y.mantissa.val.natAbs := by
    simpa only [wVal, zVal] using productVal
  obtain ⟨nLo, nHi⟩ := product_bounds _ _ xNorm.1 xNorm.2 yNorm.1 yNorm.2
  obtain ⟨e, eCall, eVal, eLo, eHi⟩ := add_exponents x.exponent y.exponent
  obtain ⟨out, returned, meaning⟩ :=
    round_product_returns (productPolarity x y) hi lo e d (natural ▸ nLo) (natural ▸ nHi) eLo eHi
  refine ⟨out, ?_, ?_⟩
  · exact (by
      unfold capture_roots.multiply_dyadic dyadic.Dyadic.multiply
      simp only [zero_test, xZero, yZero, decide_false, bind_tc_ok, wCall, zCall, productCall,
        lift, eCall, sign_test]
      exact returned)
  · simpa only [ProductMeaning, xZero, yZero, false_or, if_false, natural, eVal] using meaning

private abbrev signedI (negative : Bool) (n : Nat) : Int :=
  if negative then -(n : Int) else (n : Int)

private theorem signed_product (x y : dyadic.Dyadic) :
    signedI (productPolarity x y) (x.mantissa.val.natAbs * y.mantissa.val.natAbs) =
      x.mantissa.val * y.mantissa.val := by
  by_cases hx : x.mantissa.val < 0
  · by_cases hy : y.mantissa.val < 0
    · simp [productPolarity, signedI, hx, hy, Int.ofNat_natAbs_of_nonpos (le_of_lt hx),
        Int.ofNat_natAbs_of_nonpos (le_of_lt hy)]
    · simp [productPolarity, signedI, hx, hy, Int.ofNat_natAbs_of_nonpos (le_of_lt hx),
        Int.natAbs_of_nonneg (le_of_not_gt hy)]
  · by_cases hy : y.mantissa.val < 0
    · simp [productPolarity, signedI, hx, hy, Int.natAbs_of_nonneg (le_of_not_gt hx),
        Int.ofNat_natAbs_of_nonpos (le_of_lt hy)]
    · simp [productPolarity, signedI, hx, hy, Int.natAbs_of_nonneg (le_of_not_gt hx),
        Int.natAbs_of_nonneg (le_of_not_gt hy)]

private abbrev directed (d : Direction) (trueValue bound : ℚ) : Prop :=
  match d with
  | .Down => bound ≤ trueValue
  | .Up => trueValue ≤ bound

private theorem normalized_pack_value (negative : Bool) (e : Int) (n u : Nat) :
    ((signedI negative (normalizedMagnitude u) : Int) : ℚ) *
      (2 : ℚ) ^ (packedExponent e n u) =
      ((signedI negative u : Int) : ℚ) * (2 : ℚ) ^ (e + (productShift n : Int)) := by
  have twoNZ : (2 : ℚ) ≠ 0 := by decide
  by_cases carry : u = 2 ^ 120
  · subst u
    unfold normalizedMagnitude packedExponent
    rw [if_pos rfl, if_pos rfl, zpow_add₀ twoNZ, zpow_one]
    cases negative <;> norm_num [signedI] <;> ring
  · simp only [normalizedMagnitude, packedExponent, if_neg carry, Int.add_zero]

private theorem magnitude_bound (negative : Bool) (d : Direction) (n : Nat) :
    directed d (signedI negative n : ℚ)
      ((signedI negative (roundedMagnitude negative d n) : ℚ) * (2 ^ productShift n : ℕ)) := by
  let scale := 2 ^ productShift n
  have scalePos : 0 < scale := Nat.two_pow_pos _
  have decomp : n % scale + scale * (n / scale) = n := Nat.mod_add_div _ _
  have remBound : n % scale < scale := Nat.mod_lt _ scalePos
  have floor : n / scale * scale ≤ n := Nat.div_mul_le_self _ _
  have ceil : n ≤ (n / scale + if n % scale = 0 then 0 else 1) * scale := by
    split_ifs with exact
    · rw [exact, Nat.zero_add] at decomp
      rw [Nat.add_zero, Nat.mul_comm, decomp]
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / scale)]
      omega
  change directed d (signedI negative n : ℚ)
    ((signedI negative (n / scale + if n % scale = 0 ∨ isUp d = negative then 0 else 1) : ℚ) *
      (scale : ℚ))
  cases d <;> cases negative
  · simp only [directed, signedI, isUp, or_true, Bool.false_eq_true, if_false,
      if_true, Nat.add_zero]
    exact_mod_cast floor
  · simp only [directed, signedI, isUp, Bool.false_eq_true, or_false, if_true,
      Int.cast_neg, Int.cast_natCast, neg_mul, neg_le_neg_iff]
    exact_mod_cast ceil
  · simp only [directed, signedI, isUp, Bool.true_eq_false, Bool.false_eq_true, or_false, if_false]
    exact_mod_cast ceil
  · simp only [directed, signedI, isUp, or_true, if_true, Nat.add_zero, Int.cast_neg,
      Int.cast_natCast, neg_mul, neg_le_neg_iff]
    exact_mod_cast floor

private theorem roundMeaning_directed (negative : Bool) (d : Direction) (e : Int)
    (n : Nat) (out : dyadic.Dyadic) (meaning : RoundMeaning negative d e n (.Ok out)) :
    directed d ((signedI negative n : ℚ) * (2 : ℚ) ^ e) (value out) := by
  obtain ⟨mantissa, exponent⟩ := meaning
  rw [value, mantissa, exponent, normalized_pack_value,
    zpow_add₀ (by decide : (2 : ℚ) ≠ 0), zpow_natCast]
  rw [mul_left_comm _ ((2 : ℚ) ^ e), mul_comm ((2 : ℚ) ^ e)]
  have factor : 0 ≤ (2 : ℚ) ^ e := (zpow_pos (by decide) _).le
  have bound : directed d (signedI negative n : ℚ)
      ((signedI negative (roundedMagnitude negative d n) : ℚ) * (2 : ℚ) ^ productShift n) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using magnitude_bound negative d n
  cases d
  · exact mul_le_mul_of_nonneg_right bound factor
  · exact mul_le_mul_of_nonneg_right bound factor

/-- A successful multiply is outward in the requested direction and preserves normalization. -/
theorem multiply_dyadic_outward {x y out : dyadic.Dyadic} {d : Direction}
    (xNormal : NormalizedWord x.mantissa x.exponent)
    (yNormal : NormalizedWord y.mantissa y.exponent)
    (actual : capture_roots.multiply_dyadic x y d = ok (.Ok out)) :
    NormalizedWord out.mantissa out.exponent ∧ directed d (value x * value y) (value out) := by
  obtain ⟨result, called, meaning⟩ := multiply_dyadic_returns x y d xNormal yNormal
  rw [actual] at called
  cases called
  by_cases hasZero : x.mantissa.val = 0 ∨ y.mantissa.val = 0
  · rw [ProductMeaning, if_pos hasZero] at meaning
    have outZero : out = dyadic.Dyadic.ZERO := core.result.Result.Ok.inj meaning
    subst out
    rw [dyadic.Dyadic.ZERO.eq_def]
    constructor
    · simp [NormalizedWord]
    · rcases hasZero with hx | hy
      · cases d <;> simp [directed, value, hx]
      · cases d <;> simp [directed, value, hy]
  · rw [ProductMeaning, if_neg hasZero] at meaning
    have xNZ : x.mantissa.val ≠ 0 := fun h => hasZero (.inl h)
    have yNZ : y.mantissa.val ≠ 0 := fun h => hasZero (.inr h)
    rw [NormalizedWord, if_neg xNZ] at xNormal
    rw [NormalizedWord, if_neg yNZ] at yNormal
    obtain ⟨nLo, nHi⟩ := product_bounds _ _ xNormal.1 xNormal.2 yNormal.1 yNormal.2
    obtain ⟨magLo, magHi⟩ := bounded_magnitude _ (productPolarity x y) d nLo nHi
    obtain ⟨outLo, outHi⟩ := normal_magnitude _ magLo magHi
    constructor
    · have m := meaning.1
      have abs : out.mantissa.val.natAbs =
          normalizedMagnitude (roundedMagnitude (productPolarity x y) d
            (x.mantissa.val.natAbs * y.mantissa.val.natAbs)) := by
        rw [m]
        split <;> simp
      have nz : out.mantissa.val ≠ 0 := by
        intro h
        rw [h] at abs
        norm_num at outLo abs
        omega
      rw [NormalizedWord, if_neg nz, abs]
      exact ⟨outLo, outHi⟩
    · have signed := roundMeaning_directed _ d _ _ out meaning
      rw [signed_product, zpow_add₀ (by decide : (2 : ℚ) ≠ 0), Int.cast_mul] at signed
      have productEq : value x * value y =
          ((x.mantissa.val : ℚ) * (y.mantissa.val : ℚ)) *
            ((2 : ℚ) ^ x.exponent.val * (2 : ℚ) ^ y.exponent.val) := by
        unfold value
        ring
      rw [productEq]
      exact signed

/-- info: 'NavierStokes3DyadicProductCapture.round_product_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms round_product_returns

/-- info: 'NavierStokes3DyadicProductCapture.multiply_dyadic_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiply_dyadic_returns

/-- info: 'NavierStokes3DyadicProductCapture.multiply_dyadic_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiply_dyadic_outward

end NavierStokes3DyadicProductCapture
