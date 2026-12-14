import Navier.Stokes3ReferenceTableCapture.ReduceSource
import Navier.Stokes3ReferenceTableCapture.Retained
import Navier.Stokes3ReferenceTableCapture.Count

/-! Directed low-word rounding includes carry and exact normalization. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate
open Navier.Stokes3ViscosityProducerCapture (bind_successful)

namespace Navier.Stokes3ReferenceTableCapture.Round

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev top : U128 := 1329227995784915872903807060280344576#u128
abbrev half : U128 := 664613997892457936451903530140172288#u128

namespace Internal

theorem top_call : dyadic.TOP=ok top := by rw [dyadic.TOP.eq_def,dyadic.DYADIC_BITS.eq_def]; rfl
theorem half_call : dyadic.HALF=ok half := by rw [dyadic.HALF.eq_def,dyadic.DYADIC_BITS.eq_def]; rfl

def pack (negative : Bool) (magnitude : U128) (exponent : I64) :
    Result (core.result.Result dyadic.Dyadic CertificateRefusal) := do
  if magnitude=0#u128 then ok (.Ok dyadic.Dyadic.ZERO)
  else
    let bound ← dyadic.TOP
    let (m,e) ← if magnitude=bound then do
      let m ← dyadic.HALF
      let e ← exponent+1#i64
      ok (m,e)
      else ok (magnitude,exponent)
    Normalize.tail negative m e

theorem pack_successful (negative : Bool) (magnitude : U128) (exponent : I64) (out : dyadic.Dyadic)
    (bounded : magnitude.val≤2^120) (called : pack negative magnitude exponent=ok (.Ok out)) :
    Normalize.value out=Math.signed negative (magnitude.val:ℚ)*(2:ℚ)^exponent.val := by
  by_cases zero : magnitude=0#u128
  · subst magnitude
    simp only [pack] at called
    have same : dyadic.Dyadic.ZERO=out := core.result.Result.Ok.inj (Result.ok.inj called)
    rw [←same,dyadic.Dyadic.ZERO.eq_def]
    cases negative <;> simp [Normalize.value,Navier.Stokes3FrameInitCapture.FixedEnclosure.dyadicValue,Math.signed]
  · have positive : 0<magnitude.val := by
      by_contra! notPositive
      exact zero (UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero notPositive))
    unfold pack at called
    rw [if_neg zero,top_call,bind_tc_ok] at called
    by_cases carry : magnitude=top
    · rw [if_pos carry,half_call,bind_tc_ok] at called
      simp only [bind_assoc_eq,bind_tc_ok] at called
      obtain ⟨next,addCall,called⟩ := bind_successful _ _ _ called
      have addMeaning := IScalar.tryMk_eq .I64 (exponent.val+1)
      change IScalar.tryMk .I64 (exponent.val+1)=ok next at addCall
      rw [addCall] at addMeaning
      change Normalize.tail negative half next=ok (.Ok out) at called
      have exactValue := Normalize.tail_successful negative half next out (by decide) (by decide) called
      rw [exactValue,carry,addMeaning.1,zpow_add₀ (by norm_num : (2:ℚ)≠0),zpow_one]
      cases negative <;> simp only [Math.signed,reduceIte,Bool.false_eq_true] <;> norm_num [half,top] <;> ring
    · rw [if_neg carry] at called
      change Normalize.tail negative magnitude exponent=ok (.Ok out) at called
      have below : magnitude.val<2^120 := by
        have unequal : magnitude.val≠2^120 := by intro h; exact carry (UScalar.eq_of_val_eq h)
        omega
      exact Normalize.tail_successful negative magnitude exponent out positive below called

theorem bit_length_low (n : U128) : ∃ out,
    dyadic.bit_length 0#u128 n=ok out ∧ out.val=Bits.length n.val := by
  obtain ⟨out,called,value⟩ := Bits.leading_count_returns n
  exact ⟨out,by simpa only [dyadic.bit_length,bne_self_eq_false,Bool.false_eq_true,reduceIte,lift,bind_tc_ok] using called,value⟩

abbrev reduce_low := ReduceSource.run

theorem low_equation (negative : Bool) (n : U128) (exponent : I64) (sticky : Bool) (direction : dyadic.Direction) :
    dyadic.Dyadic.round negative (0#u128,n) exponent sticky direction = (do
      let (m,e,lost) ← reduce_low n exponent sticky
      let bumped ← if lost then do
        let upward ← dyadic.Direction.Insts.CoreCmpPartialEqDirection.eq direction .Up
        if upward != negative then m+1#u128 else ok m
        else ok m
      pack negative bumped e) := by
  unfold dyadic.Dyadic.round reduce_low ReduceSource.run ReduceSource.choose ReduceSource.trim
    ShiftLow.run ReduceTail.run pack Normalize.tail
  simp only [bind_assoc_eq]
  rfl

theorem reduce_calls (n : U128) (exponent : I64) (sticky : Bool) (m : U128) (e : I64) (lost : Bool)
    (called : reduce_low n exponent sticky=ok (m,e,lost)) :
    m.val<2^120 ∧ ∃ k : Nat, ∃ word : U128,
      m.val=n.val/2^k ∧ e.val=exponent.val+(k:Int) ∧
      lost=(if word != 0#u128 then true else sticky) ∧ word.val=n.val%2^k := by
  have bitValue : dyadic.DYADIC_BITS.val=120 := by rw [dyadic.DYADIC_BITS.eq_def];rfl
  have trace := ReduceSource.successful n exponent sticky m e lost called
  cases trace with
  | cut length shift kept dropped countCall large shiftCall trimCall tailCall =>
    obtain ⟨lengthBound,nUpper⟩ := Count.low_successful n length countCall
    have countLarge : 120<length.val := by simpa only [bitValue] using (UScalar.lt_equiv _ _).mp large
    have shiftMeaning := U32.sub_spec (x:=length) (y:=dyadic.DYADIC_BITS) (by rw [bitValue];omega)
    have shiftValue : shift.val=length.val-120 ∧ 120≤length.val := by
      have properties : shift.val=length.val-dyadic.DYADIC_BITS.val ∧ dyadic.DYADIC_BITS.val≤length.val := by
        simpa only [shiftCall,spec_ok] using shiftMeaning
      simpa only [bitValue] using properties
    have shiftPositive : 0<shift.val := by omega
    have shiftBound : shift.val≤8 := by omega
    have below128 : ¬shift≥128#u32 := by
      intro h
      have bound := (UScalar.le_equiv _ _).mp h
      change 128≤shift.val at bound
      omega
    unfold ReduceSource.trim at trimCall
    rw [if_neg below128] at trimCall
    obtain ⟨keptValue,word,droppedValue,wordValue⟩ :=
      ShiftLow.successful n shift kept dropped shiftPositive shiftBound trimCall
    obtain ⟨mSame,eValue,lostValue⟩ := ReduceTail.successful kept exponent sticky dropped shift m e lost tailCall
    have mValue : m.val=n.val/2^shift.val := (congrArg UScalar.val mSame).trans keptValue
    have exponents : length.val=120+shift.val := by omega
    have retained : n.val/2^shift.val<2^120 :=
      Retained.small n.val shift.val (by simpa only [exponents] using nUpper)
    refine ⟨by rw [mValue];exact retained,shift.val,word,mValue,eValue,?_,wordValue⟩
    simpa only [droppedValue] using lostValue
  | keep length countCall short same =>
    obtain ⟨_,nUpper⟩ := Count.low_successful n length countCall
    have mSame : n=m := congrArg Prod.fst same
    have eSame : exponent=e := congrArg (fun p : U128×I64×Bool => p.2.1) same
    have lostSame : sticky=lost := congrArg (fun p : U128×I64×Bool => p.2.2) same
    have mValue : m.val=n.val := (congrArg UScalar.val mSame).symm
    have eValue : e.val=exponent.val := (congrArg IScalar.val eSame).symm
    have small : length.val≤120 := by
      exact Nat.le_of_not_gt (fun h => short ((UScalar.lt_equiv _ _).mpr (by simpa only [bitValue] using h)))
    have monotone : (2:Nat)^length.val≤2^120 :=
      Nat.pow_le_pow_right (n:=2) (by decide : 0<2) small
    have bounded : n.val<2^120 := lt_of_lt_of_le nUpper monotone
    refine ⟨by rw [mValue];exact bounded,0,0#u128,?_,?_,?_,?_⟩
    · simpa only [pow_zero,Nat.div_one] using mValue
    · simpa only [Nat.cast_zero,add_zero] using eValue
    · simpa only [bne_self_eq_false,Bool.false_eq_true,reduceIte] using lostSame.symm
    · norm_num [Nat.mod_one]

theorem reduce_successful (n : U128) (exponent : I64) (sticky : Bool) (m : U128) (e : I64) (lost : Bool)
    (f : ℚ) (fraction : Math.Remainder sticky f)
    (called : reduce_low n exponent sticky=ok (m,e,lost)) :
    m.val<2^120 ∧ ∃ g : ℚ, Math.Remainder lost g ∧
      ((m.val:ℚ)+g)*(2:ℚ)^e.val=((n.val:ℚ)+f)*(2:ℚ)^exponent.val := by
  obtain ⟨small,k,word,mValue,eValue,lostValue,wordValue⟩ := reduce_calls n exponent sticky m e lost called
  obtain ⟨g,remainder,value⟩ := Remainder.after_cut n.val k word wordValue sticky f fraction exponent.val
  refine ⟨small,g,?_,?_⟩
  · rw [lostValue]
    exact remainder
  · rw [mValue,eValue]
    exact value

end Internal

def upward (direction : dyadic.Direction) : Bool := match direction with | .Down => false | .Up => true

namespace Internal

def adjust (negative : Bool) (magnitude : U128) (sticky : Bool) (direction : dyadic.Direction) : Result U128 := do
  if sticky then
    let up ← dyadic.Direction.Insts.CoreCmpPartialEqDirection.eq direction .Up
    if up != negative then magnitude+1#u128 else ok magnitude
  else ok magnitude

theorem adjust_equation (negative : Bool) (magnitude : U128) (sticky : Bool) (direction : dyadic.Direction) :
    adjust negative magnitude sticky direction =
      if sticky && (upward direction != negative) then magnitude+1#u128 else ok magnitude := by
  cases negative <;> cases sticky <;> cases direction <;>
    simp [adjust,upward,dyadic.Direction.Insts.CoreCmpPartialEqDirection.eq,
      dyadic.Direction.read_discriminant]

theorem adjust_returns (negative : Bool) (magnitude : U128) (sticky : Bool) (direction : dyadic.Direction)
    (small : magnitude.val<2^120) : ∃ out : U128,
    adjust negative magnitude sticky direction=ok out ∧
      out.val=Math.bump negative (upward direction) sticky magnitude.val ∧ out.val≤2^120 := by
  rw [adjust_equation]
  by_cases bump : (sticky && (upward direction != negative))=true
  · rw [if_pos bump]
    obtain ⟨out,called,value⟩ := spec_imp_exists (U128.add_spec
      (x:=magnitude) (y:=1#u128) (by scalar_tac))
    have exactValue : out.val=magnitude.val+1 := by simpa using value
    exact ⟨out,called,by simpa only [Math.bump,bump,reduceIte] using exactValue,by omega⟩
  · rw [if_neg bump]
    exact ⟨magnitude,rfl,by simp only [Math.bump,bump,Bool.false_eq_true,reduceIte],by omega⟩

theorem adjust_successful (negative : Bool) (magnitude : U128) (sticky : Bool) (direction : dyadic.Direction)
    (out : U128) (small : magnitude.val<2^120)
    (called : adjust negative magnitude sticky direction=ok out) :
    out.val=Math.bump negative (upward direction) sticky magnitude.val ∧ out.val≤2^120 := by
  obtain ⟨expected,expectedCall,value,bounded⟩ := adjust_returns negative magnitude sticky direction small
  have same : expected=out := Result.ok.inj (expectedCall.symm.trans called)
  exact same ▸ ⟨value,bounded⟩

end Internal

/-- Successful signed source rounding is outward, including a conservative sticky bit and carry. -/
theorem low_successful (negative : Bool) (n : U128) (exponent : I64) (sticky : Bool)
    (direction : dyadic.Direction) (out : dyadic.Dyadic) (f : ℚ) (fraction : Math.Remainder sticky f)
    (called : dyadic.Dyadic.round negative (0#u128,n) exponent sticky direction=ok (.Ok out)) :
    Math.Directed (upward direction)
      (Math.signed negative ((n.val:ℚ)+f)*(2:ℚ)^exponent.val) (Normalize.value out) := by
  rw [Internal.low_equation] at called
  change (do
    let (m,e,lost) ← Internal.reduce_low n exponent sticky
    let bumped ← Internal.adjust negative m lost direction
    Internal.pack negative bumped e)=ok (.Ok out) at called
  obtain ⟨state,reduced,called⟩ := bind_successful (Internal.reduce_low n exponent sticky)
    (fun (m,e,lost) => do
      let bumped ← Internal.adjust negative m lost direction
      Internal.pack negative bumped e) (.Ok out) called
  rcases state with ⟨m,e,lost⟩
  obtain ⟨small,g,remainder,rescaled⟩ := Internal.reduce_successful n exponent sticky m e lost f fraction reduced
  obtain ⟨bumped,adjusted,called⟩ := bind_successful (Internal.adjust negative m lost direction)
    (fun bumped => Internal.pack negative bumped e) (.Ok out) called
  obtain ⟨adjustValue,adjustBound⟩ := Internal.adjust_successful negative m lost direction bumped small adjusted
  have packed := Internal.pack_successful negative bumped e out adjustBound called
  rw [adjustValue] at packed
  have bound := Math.directed_scale (upward direction)
    (Math.signed negative ((m.val:ℚ)+g)) (Math.signed negative (Math.bump negative (upward direction) lost m.val))
    ((2:ℚ)^e.val) (by positivity) (Math.bump_outward negative (upward direction) lost m.val g remainder)
  have signedValue : Math.signed negative ((m.val:ℚ)+g)*(2:ℚ)^e.val=
      Math.signed negative ((n.val:ℚ)+f)*(2:ℚ)^exponent.val := by
    cases negative with
    | false => simpa only [Math.signed,Bool.false_eq_true,reduceIte] using rescaled
    | true => simpa only [Math.signed,reduceIte,neg_mul] using congrArg Neg.neg rescaled
  rw [signedValue,←packed] at bound
  exact bound

end Navier.Stokes3ReferenceTableCapture.Round
