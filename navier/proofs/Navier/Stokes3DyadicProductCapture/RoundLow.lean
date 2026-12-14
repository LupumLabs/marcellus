import Navier.Stokes3DyadicProductCapture.AddFuns
import Navier.Stokes3DyadicAddMath.Round

open Aeneas Aeneas.Std Result WP
open Navier.Stokes3DyadicAddMath

namespace NavierStokes3DyadicProductCapture

open cartesian.stokes3.certificate
open cartesian.stokes3.certificate.dyadic

set_option maxRecDepth 2048

def upward : Direction → Bool
  | .Up => true
  | .Down => false

def wordMeaning (expected : Option (ℤ × ℤ)) (out : core.result.Result dyadic.Dyadic CertificateRefusal) : Prop :=
  match expected with
  | some (m, e) => ∃ dy, out = .Ok dy ∧ dy.mantissa.val = m ∧ dy.exponent.val = e
  | none => out = .Err .Capacity

private theorem model_result
    (expected : Option (ℤ × ℤ)) (out : core.result.Result dyadic.Dyadic CertificateRefusal) :
    (match out with
      | .Ok d => expected = some (d.mantissa.val, d.exponent.val)
      | .Err er => er = .Capacity ∧ expected = none) →
    wordMeaning expected out := by
  cases out <;> cases expected <;> simp_all [wordMeaning]

private theorem val0 (x : U128) : x = 0#u128 ↔ x.val = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩

private theorem bitLengthLe {n c : ℕ} (fit : n < 2 ^ c) : bitLength n ≤ c := by
  by_cases h : n = 0
  · simp [bitLength, h]
  · have log := Nat.log_lt_of_lt_pow h fit
    rw [bitLength, if_neg h]
    omega

private theorem clz_length (n : U128) :
    (core.num.U128.leading_zeros n).val = 128 - bitLength n.val := by
  have b := n.hBounds
  have bits : bitLength n.val ≤ 128 := bitLengthLe b
  by_cases zero : n.val = 0
  · have nz : n = 0#u128 := (val0 n).mpr zero
    rw [nz]
    decide
  · have nz : n.bv ≠ 0 := fun e => zero (congrArg BitVec.toNat e)
    simp only [core.num.U128.leading_zeros, Aeneas.Std.BitVec.leadingZeros,
      nz, if_false]
    change (BitVec.ofNat 32 (128 - Nat.log 2 n.val - 1)).toNat = 128 - bitLength n.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    · simp only [bitLength, if_neg zero]
      omega
    · norm_num
      omega

private theorem length_low (n : U128) :
    ∃ l, bit_length 0#u128 n = ok l ∧ l.val = bitLength n.val := by
  let c := core.num.U128.leading_zeros n
  have cval : c.val = 128 - bitLength n.val := clz_length n
  have fits : c.val ≤ (128#u32).val := by
    rw [cval]
    exact Nat.sub_le _ _
  obtain ⟨l, called, lv, _⟩ := spec_imp_exists (U32.sub_spec fits)
  refine ⟨l, ?_, ?_⟩
  · simp [bit_length, lift, ← show c = core.num.U128.leading_zeros n by rfl, called]
  · rw [lv, cval]
    have b : bitLength n.val ≤ 128 := bitLengthLe n.hBounds
    change 128 - (128 - bitLength n.val) = bitLength n.val
    omega

private theorem mask_for (x m : U128) (s : Nat) (hm : m.val = 2 ^ s - 1) :
    (x &&& m).val = x.val % 2 ^ s := by
  change (x.bv &&& m.bv).toNat = _
  rw [BitVec.toNat_and]
  change x.val &&& m.val = _
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem u32_i64_call (x : U32) :
    ∃ y, I64.Insts.CoreConvertFromU32.from x = ok y ∧ y.val = x.val := by
  refine ⟨⟨BitVec.ofInt 64 x.val⟩, rfl, ?_⟩
  change (BitVec.ofInt 64 x.val).toInt = x.val
  have hx : x.val < 4294967296 := x.lt_succ_max
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · simp
  · change (x.val : Int) < 9223372036854775808
    omega

private theorem shl_exact (x : U128) (s : U32) (hs : s.val < 128) (h : x.val * 2 ^ s.val < 2 ^ 128) :
    ∃ y, (x <<< s) = ok y ∧ y.val = x.val * 2 ^ s.val := by
  obtain ⟨y, called, val, _⟩ := spec_imp_exists (U128.ShiftLeft_spec x s hs)
  refine ⟨y, called, ?_⟩
  rw [val, Nat.shiftLeft_eq, U128.size_eq]
  exact Nat.mod_eq_of_lt h

private theorem cut_word (n : U128) (s : U32) (sticky : Bool)
    (sPos : 0 < s.val) (sLt : s.val < 128) :
    ∃ kept width mask,
      (n >>> s) = ok kept ∧ ((128#u32) - s) = ok width ∧
      ∃ zero top,
        ((0#u128) <<< width) = ok zero ∧ zero = 0#u128 ∧
        ((1#u128) <<< s) = ok top ∧ top - 1#u128 = ok mask ∧
        kept.val = n.val / 2 ^ s.val ∧
        ((n &&& mask != 0#u128) || sticky) = (decide (n.val % 2 ^ s.val ≠ 0) || sticky) := by
  have short : s.val ≤ (128#u32).val := sLt.le
  obtain ⟨kept, kc, kv, _⟩ := spec_imp_exists (U128.ShiftRight_spec n s sLt)
  obtain ⟨width, wc, wv, _⟩ := spec_imp_exists (U32.sub_spec short)
  have widthVal : width.val = 128 - s.val := wv
  have widthLt : width.val < 128 := by rw [widthVal]; omega
  obtain ⟨zero, zc, zv⟩ := shl_exact (0#u128) width widthLt (by
    change 0 * 2 ^ width.val < 2 ^ 128; simp)
  obtain ⟨top, tc, tv⟩ := shl_exact (1#u128) s sLt (by
    change 1 * 2 ^ s.val < 2 ^ 128
    rw [Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) sLt)
  have tv' : top.val = 2 ^ s.val := tv.trans (Nat.one_mul _)
  obtain ⟨mask, mc, mv, _⟩ := spec_imp_exists (U128.sub_spec
    (x := top) (y := 1#u128) (by change 1 ≤ top.val; rw [tv']; exact Nat.two_pow_pos _))
  have maskVal : mask.val = 2 ^ s.val - 1 := by rw [mv, tv']; rfl
  refine ⟨kept, width, mask, kc, wc, zero, top, zc, (val0 zero).mpr (zv.trans (Nat.zero_mul _)),
    tc, mc, kv.trans (Nat.shiftRight_eq_div_pow _ _), ?_⟩
  rw [bne_eq, beq_eq_decide, ← decide_not]
  simp only [ne_eq, val0 (n &&& mask), mask_for n mask _ maskVal]

private theorem bits_word : DYADIC_BITS = 120#u32 := DYADIC_BITS.eq_def

private theorem add_shift_i64 (x : I64) (s : U32)
    (xlo : -(2 ^ 32) ≤ x.val) (xhi : x.val ≤ 2 ^ 32) (small : s.val < 128) :
    ∃ z out, I64.Insts.CoreConvertFromU32.from s = ok z ∧ x + z = ok out ∧
      out.val = x.val + s.val := by
  obtain ⟨z, zc, zv⟩ := u32_i64_call s
  have lower : I64.min ≤ x.val + z.val := by rw [I64.min_eq, zv]; norm_num at xlo ⊢; omega
  have upper : x.val + z.val ≤ I64.max := by rw [I64.max_eq, zv]; norm_num at xhi ⊢; omega
  obtain ⟨out, called, val⟩ := spec_imp_exists (I64.add_spec lower upper)
  exact ⟨z, out, zc, called, val.trans (congrArg (x.val + ·) zv)⟩

private theorem short_shift (n : U128) (t : I64) (l : U32) (sticky : Bool)
    (lv : l.val = bitLength n.val) (nCap : n.val < 2 ^ 127)
    (tLo : -(2 ^ 31) ≤ t.val) (tHi : t.val < 2 ^ 31) :
    ∃ kept exp lost,
    (if l > DYADIC_BITS then do
      let shift ← l - DYADIC_BITS
      let (kept, dropped) ←
        if shift >= 128#u32 then do
          let i ← shift - 128#u32
          let d ← (0#u128) >>> i
          let b ← if n != 0#u128 then ok true else do
            let i₂ ← 1#u128 <<< i
            let i₃ ← i₂ - 1#u128
            let i₄ ← lift ((0#u128) &&& i₃)
            ok (i₄ != 0#u128)
          ok (d, b)
        else do
          let i ← n >>> shift
          let i₁ ← 128#u32 - shift
          let i₂ ← (0#u128) <<< i₁
          let i₃ ← lift (i ||| i₂)
          let i₄ ← 1#u128 <<< shift
          let i₅ ← i₄ - 1#u128
          let i₆ ← lift (n &&& i₅)
          ok (i₃, i₆ != 0#u128)
      let i ← I64.Insts.CoreConvertFromU32.from shift
      let i₁ ← t + i
      let b ← if dropped then ok true else ok sticky
      ok (kept, i₁, b)
    else ok (n, t, sticky)) = ok (kept, exp, lost) ∧
      kept.val = keptMagnitude n.val ∧ exp.val = t.val + droppedBits n.val ∧
      lost = lostBits n.val sticky := by
  rw [bits_word]
  have small := low_shift_window n.val nCap
  by_cases h : (120#u32) < l
  · have h' : 120 < l.val := (UScalar.lt_equiv _ _).1 h
    obtain ⟨s, sc, sv, _⟩ := spec_imp_exists (U32.sub_spec (x := l) (y := 120#u32) h'.le)
    have sVal : s.val = droppedBits n.val := by rw [sv, lv, droppedBits]; rfl
    have sPos : 0 < s.val := by rw [sv]; change 0 < l.val - 120; omega
    have sLt : s.val < 128 := by rw [sVal]; omega
    have test : ¬ s ≥ 128#u32 := by rw [not_le, UScalar.lt_equiv]; exact sLt
    obtain ⟨k, wid, mask, kc, wc, zero, top, zc, ze, tc, mc, kv, mev⟩ :=
      cut_word n s sticky sPos sLt
    have blo : -(2 ^ 32) ≤ t.val := by norm_num at tLo ⊢; omega
    have bhi : t.val ≤ 2 ^ 32 := by norm_num at tHi ⊢; omega
    obtain ⟨si, exp, sic, ec, ev⟩ := add_shift_i64 t s blo bhi sLt
    let dropped := n &&& mask != 0#u128
    have disj : (if dropped then ok true else ok sticky) = ok (dropped || sticky) := by
      cases dropped <;> rfl
    have nor : k ||| (0#u128) = k := by
      apply UScalar.eq_of_val_eq
      change (k.bv ||| (0#u128).bv).toNat = _
      rw [BitVec.toNat_or]
      change k.val ||| 0 = _
      exact Nat.or_zero _
    refine ⟨k, exp, dropped || sticky, ?_, ?_, ?_, ?_⟩
    · simp only [if_pos h, sc, bind_tc_ok, if_neg test, kc, wc, zc, ze, lift, nor, tc, mc, sic, ec]
      have actualDisj : (if (n &&& mask != 0#u128) then ok true else ok sticky) =
          ok (dropped || sticky) := disj
      conv_lhs => whnf
      rw [actualDisj]
    · rw [kv, sVal, keptMagnitude]
    · rw [ev, sVal]
    · rw [sVal] at mev
      exact mev
  · have h' : l.val ≤ 120 := le_of_not_gt (fun g => h ((UScalar.lt_equiv _ _).2 g))
    have drop0 : droppedBits n.val = 0 := by unfold droppedBits; omega
    obtain ⟨keep, lost⟩ := dropped_zero_exact drop0 sticky
    exact ⟨n, t, sticky, by rw [if_neg h], keep.symm, by rw [drop0]; simp, lost.symm⟩

private abbrev directionEq := Direction.Insts.CoreCmpPartialEqDirection.eq

private theorem directionEq_up (d : Direction) : directionEq d .Up = ok (upward d) := by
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

private theorem bump_word (n k : U128) (negative sticky lost : Bool) (d : Direction)
    (kv : k.val = keptMagnitude n.val) (lv : lost = lostBits n.val sticky)
    (fit : k.val < 2 ^ 120) :
    ∃ u, (if lost then do
      let b ← directionEq d .Up
      if b != negative then k + 1#u128 else ok k
    else ok k) = ok u ∧ u.val = bumpedMagnitude negative (upward d) n.val sticky := by
  have sumFit : k.val + (1#u128).val ≤ U128.max := by
    rw [U128.max_eq]
    change k.val + 1 ≤ 2 ^ 128 - 1
    norm_num at fit ⊢
    omega
  obtain ⟨u, uc, uv⟩ := spec_imp_exists (U128.add_spec sumFit)
  unfold bumpedMagnitude bumpsMagnitude
  rw [← kv, ← lv]
  cases lost <;> cases negative <;> cases d <;>
    first
    | exact ⟨u, by simp [directionEq_up, upward, uc], uv⟩
    | exact ⟨k, by simp [directionEq_up, upward], rfl⟩

private abbrev top128 : U128 := 1329227995784915872903807060280344576#u128
private abbrev half128 : U128 := 664613997892457936451903530140172288#u128

private theorem top_call : TOP = ok top128 := by rw [TOP.eq_def, bits_word]; rfl
private theorem half_call : HALF = ok half128 := by rw [HALF.eq_def, bits_word]; rfl

private theorem carry_word (u : U128) (exp : I64) (expHi : exp.val < 2 ^ 33) :
    ∃ w e, (if u = top128 then do
      let half ← HALF
      let t ← exp + 1#i64
      ok (half, t)
    else ok (u, exp)) = ok (w, e) ∧
      w.val = carryMagnitude u.val ∧ e.val = exp.val + carryBit u.val := by
  by_cases h : u.val = 2 ^ 120
  · have eq : u = top128 := UScalar.eq_of_val_eq h
    have eLo := exp.hmin
    have lo : I64.min ≤ exp.val + (1#i64).val := by
      rw [I64.min_eq]
      change -9223372036854775808 ≤ exp.val at eLo
      change -9223372036854775808 ≤ exp.val + 1
      omega
    have hi : exp.val + (1#i64).val ≤ I64.max := by
      rw [I64.max_eq]
      change exp.val + 1 ≤ 9223372036854775807
      norm_num at expHi
      omega
    obtain ⟨e, ec, ev⟩ := spec_imp_exists (I64.add_spec lo hi)
    exact ⟨half128, e, by simp [eq, half_call, ec], by rw [carryMagnitude, if_pos h]; rfl,
      by rw [carryBit, if_pos h]; exact ev⟩
  · have different : u ≠ top128 := fun eq => h (UScalar.val_eq_of_eq eq)
    exact ⟨u, exp, by simp [different], by rw [carryMagnitude, if_neg h],
      by rw [carryBit, if_neg h]; exact (Int.add_zero _).symm⟩

private theorem cast_mantissa (w : U128) (negative : Bool) (hi : w.val < 2 ^ 120) :
    ∃ m, (if negative then -. (UScalar.hcast .I128 w) else ok (UScalar.hcast .I128 w)) =
        ok m ∧ m.val = dyadicMantissa negative w.val := by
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

private theorem sub_shift_i64 (x : I64) (s : U32) (xlo : -(2 ^ 33) ≤ x.val)
    (xhi : x.val < 2 ^ 33) :
    ∃ z out, I64.Insts.CoreConvertFromU32.from s = ok z ∧ x - z = ok out ∧
      out.val = x.val - s.val := by
  obtain ⟨z, zc, zv⟩ := u32_i64_call s
  have cap : s.val < 4294967296 := s.lt_succ_max
  have lower : I64.min ≤ x.val - z.val := by rw [I64.min_eq, zv]; norm_num at xlo ⊢; omega
  have upper : x.val - z.val ≤ I64.max := by rw [I64.max_eq, zv]; norm_num at xhi ⊢; omega
  obtain ⟨out, called, val⟩ := spec_imp_exists (I64.sub_spec lower upper)
  exact ⟨z, out, zc, called, val.trans (congrArg (x.val - ·) zv)⟩

private theorem lift_suffix (u w : U128) (t : I64) (negative : Bool)
    (wVal : w.val = carryMagnitude u.val) (wHi : w.val < 2 ^ 120)
    (tLo : -(2 ^ 33) ≤ t.val) (tHi : t.val < 2 ^ 33)
    (packedHi : packedMantissa u.val < 2 ^ 120) :
    ∃ out,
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
        let m ← lift (UScalar.hcast .I128 w')
        if negative then
          let m' ← -. m
          ok (core.result.Result.Ok ({ mantissa := m', exponent := val } : dyadic.Dyadic))
        else ok (core.result.Result.Ok ({ mantissa := m, exponent := val } : dyadic.Dyadic))
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          dyadic.Dyadic (core.convert.FromSame CertificateRefusal) residual) = ok out ∧
      match out with
      | .Ok d => d.mantissa.val = dyadicMantissa negative (packedMantissa u.val) ∧
        d.exponent.val = t.val - normalizeLift u.val
      | .Err e => e = .Capacity ∧ ¬ IScalar.inBounds .I32 (t.val - normalizeLift u.val) := by
  obtain ⟨l, lCall, lVal⟩ := length_low w
  have lCall' : 128#u32 - core.num.U128.leading_zeros w = ok l := by
    simpa [bit_length, lift] using lCall
  have lFit : l.val ≤ (120#u32).val := by rw [lVal]; exact bitLengthLe wHi
  obtain ⟨s, sc, sv, _⟩ := spec_imp_exists (U32.sub_spec lFit)
  have sVal : s.val = normalizeLift u.val := by rw [sv, lVal, wVal, normalizeLift]; rfl
  have sLt : s.val < 128 := by
    rw [sVal]
    unfold normalizeLift
    omega
  have w'Fit : w.val * 2 ^ s.val < 2 ^ 128 := by rw [wVal, sVal, ← packedMantissa]; omega
  obtain ⟨w', wc, wv⟩ := shl_exact w s sLt w'Fit
  have w'Val : w'.val = packedMantissa u.val := by rw [wv, sVal, wVal, packedMantissa]
  have w'Hi : w'.val < 2 ^ 120 := w'Val ▸ packedHi
  obtain ⟨si, e, sic, ec, ev⟩ := sub_shift_i64 t s tLo tHi
  have eVal : e.val = t.val - normalizeLift u.val := by rw [ev, sVal]
  obtain ⟨r, rc, rm⟩ := exact_i32_cast e
  cases r with
  | Err err =>
    refine ⟨.Err .Capacity, ?_, rfl, eVal ▸ rm⟩
    simp only [lift, bind_tc_ok, lCall', bits_word, sc, wc, sic, ec, rc]
    cases err
    rfl
  | Ok exponent =>
    obtain ⟨m, mc, mv⟩ := cast_mantissa w' negative w'Hi
    refine ⟨.Ok ⟨m, exponent⟩, ?_, mv.trans (by rw [w'Val]), rm.trans eVal⟩
    simp only [lift, bind_tc_ok, lCall', bits_word, sc, wc, sic, ec, rc]
    cases negative
    · change ok (core.result.Result.Ok (⟨UScalar.hcast .I128 w', exponent⟩ : dyadic.Dyadic)) = _
      change ok (UScalar.hcast .I128 w') = ok m at mc
      rw [Result.ok.inj mc]
    · change (do
        let m' ← -. (UScalar.hcast .I128 w')
        ok (core.result.Result.Ok (⟨m', exponent⟩ : dyadic.Dyadic))) = _
      change (-. (UScalar.hcast .I128 w')) = ok m at mc
      rw [mc, bind_tc_ok]

private theorem kept_magnitude_lt (n : Nat) : keptMagnitude n < 2 ^ 120 := by
  unfold keptMagnitude droppedBits
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  by_cases h : n = 0
  · simp [h]
  · have v := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have bw : bitLength n ≤ 120 + (bitLength n - 120) := by omega
    exact v.trans_le (Nat.pow_le_pow_right (by decide) (by simpa [bitLength, h] using bw))

private theorem round_admitted
    (negative sticky : Bool) (n : U128) (base : I64) (d : Direction)
    (cap : n.val < 2 ^ 127) (stickyNZ : sticky = true → n.val ≠ 0)
    (baseLo : -(2 ^ 31) ≤ base.val) (baseHi : base.val < 2 ^ 31) :
    ∃ out, dyadic.Dyadic.round negative (0#u128, n) base sticky d = ok out ∧
      (match out with
      | .Ok dy => roundWords base.val n.val negative (upward d) sticky =
          some (dy.mantissa.val, dy.exponent.val)
      | .Err er => er = .Capacity ∧ roundWords base.val n.val negative (upward d) sticky = none) := by
  obtain ⟨l, lCall, lVal⟩ := length_low n
  obtain ⟨k, exp, lost, preCall, kv, ev, lv⟩ :=
    short_shift n base l sticky lVal cap baseLo baseHi
  obtain ⟨u, bumpCall, uv⟩ := bump_word n k negative sticky lost d kv lv (kv ▸ kept_magnitude_lt n.val)
  have hCut := low_shift_window n.val cap
  have eHi : exp.val < 2 ^ 33 := by
    rw [ev]
    norm_num at baseHi ⊢
    omega
  have eLo : -(2 ^ 31) ≤ exp.val := by rw [ev]; omega
  have tail : ∃ out,
      (do
        if u = 0#u128 then ok (core.result.Result.Ok dyadic.Dyadic.ZERO)
        else
          let top ← TOP
          let (w, t) ← if u = top then do
            let half ← HALF
            let next ← exp + 1#i64
            ok (half, next)
          else ok (u, exp)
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
            let m ← lift (UScalar.hcast .I128 w')
            if negative then
              let m' ← -. m
              ok (core.result.Result.Ok ({ mantissa := m', exponent := val } : dyadic.Dyadic))
            else ok (core.result.Result.Ok ({ mantissa := m, exponent := val } : dyadic.Dyadic))
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              dyadic.Dyadic (core.convert.FromSame CertificateRefusal) residual) = ok out ∧
      (match out with
      | .Ok dy => roundWords base.val n.val negative (upward d) sticky =
          some (dy.mantissa.val, dy.exponent.val)
      | .Err er => er = .Capacity ∧ roundWords base.val n.val negative (upward d) sticky = none) := by
    by_cases zero : u = 0#u128
    · have uv0 := (val0 u).mp zero
      have q0 := uv.symm.trans uv0
      refine ⟨.Ok dyadic.Dyadic.ZERO, ?_, ?_⟩
      · simp only [zero, if_true]
      · rw [dyadic.Dyadic.ZERO.eq_def, roundWords, if_pos q0]
        rfl
    have qNZ : bumpedMagnitude negative (upward d) n.val sticky ≠ 0 := by
      intro h
      exact zero ((val0 u).mpr (uv.trans h))
    have nNZ : n.val ≠ 0 := fun h => qNZ ((bumped_zero_nonzero_sticky _ _ _ _ stickyNZ).mpr h)
    let q := bumpedMagnitude negative (upward d) n.val sticky
    have bounds := low_pack_bounds base.val n.val negative (upward d) sticky baseLo baseHi cap nNZ stickyNZ
    have packedHi : packedMantissa u.val < 2 ^ 120 := by rw [uv]; exact bounds.2.2.1
    obtain ⟨w, t, cCall, wv, tv⟩ := carry_word u exp eHi
    have cbit : carryBit u.val ≤ 1 := by unfold carryBit; split <;> decide
    have wHi : w.val < 2 ^ 120 := by
      exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (normalizeLift u.val))).trans_lt (wv ▸ packedHi)
    have tLo : -(2 ^ 33) ≤ t.val := by rw [tv]; norm_num at eLo ⊢; omega
    have tHi : t.val < 2 ^ 33 := by rw [tv, ev]; norm_num at baseHi ⊢; omega
    have expEq : t.val - normalizeLift u.val = packedExponent base.val n.val q := by
      rw [tv, ev, uv, packedExponent]
    obtain ⟨out, finalCall, finalMeaning⟩ :=
      lift_suffix u w t negative wv wHi tLo tHi packedHi
    refine ⟨out, ?_, ?_⟩
    · simp only [if_neg zero, top_call, bind_tc_ok, cCall]
      exact finalCall
    · cases out with
      | Err error =>
        have bad := finalMeaning.2
        rw [expEq] at bad
        change ¬ (-(2 ^ 31) ≤ packedExponent base.val n.val q ∧
          packedExponent base.val n.val q < 2 ^ 31) at bad
        refine ⟨finalMeaning.1, ?_⟩
        rw [roundWords, if_neg qNZ, if_neg bad]
      | Ok dy =>
        have fm := finalMeaning.1
        have fe := finalMeaning.2.trans expEq
        have fit : -(2 ^ 31) ≤ packedExponent base.val n.val q ∧
            packedExponent base.val n.val q < 2 ^ 31 := fe ▸ dy.exponent.hBounds
        change roundWords base.val n.val negative (upward d) sticky =
          some (dy.mantissa.val, dy.exponent.val)
        rw [roundWords, if_neg qNZ, if_pos fit, fm, fe, uv]
  obtain ⟨out, tailCall, meaning⟩ := tail
  refine ⟨out, ?_, meaning⟩
  unfold dyadic.Dyadic.round
  conv_lhs => whnf
  rw [lCall]
  conv_lhs => whnf
  simp only [preCall]
  conv_lhs => whnf
  rw [bumpCall]
  exact tailCall

/-- Exact result of the shared emitted round on an admitted low word. -/
theorem round_low_returns_nonzero_sticky
    (negative sticky : Bool) (n : U128) (base : I64) (d : Direction)
    (cap : n.val < 2 ^ 127) (stickyNZ : sticky = true → n.val ≠ 0)
    (baseLo : -(2 ^ 31) ≤ base.val) (baseHi : base.val < 2 ^ 31) :
    ∃ out, dyadic.Dyadic.round negative (0#u128, n) base sticky d = ok out ∧
      wordMeaning (roundWords base.val n.val negative (upward d) sticky) out := by
  obtain ⟨out, call, meaning⟩ := round_admitted negative sticky n base d cap stickyNZ baseLo baseHi
  exact ⟨out, call, model_result _ _ meaning⟩

theorem round_low_returns
    (negative sticky : Bool) (n : U128) (base : I64) (d : Direction)
    (cap : n.val < 2 ^ 127) (stickyLo : sticky = true → 2 ^ 124 ≤ n.val)
    (baseLo : -(2 ^ 31) ≤ base.val) (baseHi : base.val < 2 ^ 31) :
    ∃ out, dyadic.Dyadic.round negative (0#u128, n) base sticky d = ok out ∧
      wordMeaning (roundWords base.val n.val negative (upward d) sticky) out := by
  apply round_low_returns_nonzero_sticky negative sticky n base d cap _ baseLo baseHi
  intro stickyTrue empty
  have fit := stickyLo stickyTrue
  simp [empty] at fit

/-- info: 'NavierStokes3DyadicProductCapture.round_low_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms round_low_returns

end NavierStokes3DyadicProductCapture

/-- info: 'NavierStokes3DyadicProductCapture.round_low_returns_nonzero_sticky' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3DyadicProductCapture.round_low_returns_nonzero_sticky
