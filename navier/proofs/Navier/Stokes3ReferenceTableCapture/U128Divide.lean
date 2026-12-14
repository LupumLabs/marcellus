import Navier.Stokes3ReferenceTableCapture.ShiftLow

/-! Successful source long division retains the quotient and its exact remainder. -/

open Aeneas Aeneas.Std Result WP ControlFlow
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate
open Navier.Stokes3ViscosityProducerCapture (bind_successful)

namespace Navier.Stokes3ReferenceTableCapture.U128Divide

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Internal

abbrev top : U128 := 1329227995784915872903807060280344576#u128
abbrev half : U128 := 664613997892457936451903530140172288#u128

theorem half_call : dyadic.HALF=ok half := by rw [dyadic.HALF.eq_def,dyadic.DYADIC_BITS.eq_def]; rfl

theorem half_twice : half <<< 1#i32=ok top := rfl

theorem wrapped_double (remainder denominator doubled : U128)
    (proper : remainder.val<denominator.val)
    (value : doubled.val=2*remainder.val % 2^128)
    (subtract : denominator.val≤2*remainder.val) :
    (core.num.U128.wrapping_sub doubled denominator).val=2*remainder.val-denominator.val := by
  have rh := remainder.hBounds
  have dh := denominator.hBounds
  change remainder.val<2^128 at rh
  change denominator.val<2^128 at dh
  rw [core.num.U128.wrapping_sub_val_eq,value]
  norm_num [UScalar.size,UScalarTy.numBits,U128.size,U128.numBits] at *
  omega

theorem appended_bit (q shifted : U128) (value : shifted.val=2*q.val) :
    (shifted ||| 1#u128).val=2*q.val+1 := by
  rw [UScalar.val_or,value]
  have append := Nat.shiftLeft_add_eq_or_of_lt (i:=1) (b:=1) (by decide : 1<2^1) q.val
  simpa [Nat.shiftLeft_eq,pow_one,Nat.mul_comm] using append.symm

theorem body_successful (denominator q r : U128) (exponent : I64)
    (flow : ControlFlow (U128×U128×I64) (U128×U128×I64))
    (proper : r.val<denominator.val)
    (called : dyadic.divide_loop.body denominator q r exponent=ok flow) :
    (q.val<2^120 ∧ ∃ nextQ nextR nextE,
      flow=.cont (nextQ,nextR,nextE) ∧ nextR.val<denominator.val ∧
      nextQ.val<2^121 ∧ nextQ.val*denominator.val+nextR.val=2*(q.val*denominator.val+r.val) ∧
      nextE.val=exponent.val-1) ∨
    (2^120≤q.val ∧ flow=.done (q,r,exponent)) := by
  unfold dyadic.divide_loop.body at called
  rw [half_call,bind_tc_ok,half_twice,bind_tc_ok] at called
  by_cases active : q<top
  · rw [if_pos active] at called
    have qSmall : q.val<2^120 := by scalar_tac
    obtain ⟨high,highCall,highValue,_⟩ := spec_imp_exists
      (U128.ShiftRight_IScalar_spec r 127#i32 (by decide) (by decide))
    obtain ⟨doubled,doubleCall,doubleValue,_⟩ := spec_imp_exists
      (U128.ShiftLeft_IScalar_spec r 1#i32 (by decide) (by decide))
    obtain ⟨twiceQ,qCall,qValue,_⟩ := spec_imp_exists
      (U128.ShiftLeft_IScalar_spec q 1#i32 (by decide) (by decide))
    have highExact : high.val=r.val/2^127 := by
      simpa [Nat.shiftRight_eq_div_pow] using highValue
    have doubleExact : doubled.val=2*r.val % 2^128 := by
      simpa [Nat.shiftLeft_eq,U128.size,U128.numBits,Nat.mul_comm] using doubleValue
    have twiceExact : twiceQ.val=2*q.val := by
      have small : 2*q.val<2^128 := by omega
      have formula : twiceQ.val=(2*q.val)%2^128 := by
        simpa [Nat.shiftLeft_eq,U128.size,U128.numBits,Nat.mul_comm] using qValue
      exact formula.trans (Nat.mod_eq_of_lt small)
    have qBit := appended_bit q twiceQ twiceExact
    have rh := r.hBounds
    have dh := denominator.hBounds
    change r.val<2^128 at rh
    change denominator.val<2^128 at dh
    rw [highCall,bind_tc_ok,doubleCall,bind_tc_ok,qCall,bind_tc_ok] at called
    have finish (nextQ nextR : U128)
        (lastCall : (do
          let nextE ← exponent-1#i64
          ok (.cont (nextQ,nextR,nextE)))=ok flow)
        (properNext : nextR.val<denominator.val)
        (smallNext : nextQ.val<2^121)
        (balance : nextQ.val*denominator.val+nextR.val=2*(q.val*denominator.val+r.val)) :
        ∃ nextQ nextR nextE,
          flow=.cont (nextQ,nextR,nextE) ∧ nextR.val<denominator.val ∧ nextQ.val<2^121 ∧
          nextQ.val*denominator.val+nextR.val=2*(q.val*denominator.val+r.val) ∧
          nextE.val=exponent.val-1 := by
      obtain ⟨nextE,subtractCall,lastCall⟩ := bind_successful _ _ _ lastCall
      have subtractValue := IScalar.tryMk_eq .I64 (exponent.val-1)
      change IScalar.tryMk .I64 (exponent.val-1)=ok nextE at subtractCall
      rw [subtractCall] at subtractValue
      exact ⟨nextQ,nextR,nextE,(Result.ok.inj lastCall).symm,properNext,smallNext,balance,subtractValue.1⟩
    refine .inl ⟨qSmall,?_⟩
    by_cases highBit : high=1#u128
    · rw [if_pos highBit] at called
      have highIsOne : high.val=1 := congrArg UScalar.val highBit
      have subtract : denominator.val≤2*r.val := by norm_num at highExact rh dh;omega
      have wrapValue := wrapped_double r denominator doubled proper doubleExact subtract
      simp only [lift,bind_tc_ok] at called
      change (do
        let nextE ← exponent-1#i64
        ok (.cont (twiceQ ||| 1#u128,core.num.U128.wrapping_sub doubled denominator,nextE)))=ok flow at called
      apply finish _ _ called
      · rw [wrapValue];omega
      · rw [qBit];omega
      · rw [qBit,wrapValue]
        have removed := Nat.sub_add_cancel subtract
        nlinarith
    · rw [if_neg highBit] at called
      have highNotOne : high.val≠1 := by intro h;exact highBit (UScalar.eq_of_val_eq h)
      have lowRange : r.val<2^127 := by norm_num at highExact rh;omega
      have noWrap : doubled.val=2*r.val := by rw [doubleExact];apply Nat.mod_eq_of_lt;omega
      by_cases subtract : doubled≥denominator
      · rw [if_pos subtract] at called
        have canSubtract : denominator.val≤2*r.val := by
          rw [←noWrap]
          exact (UScalar.le_equiv _ _).mp subtract
        have wrapValue := wrapped_double r denominator doubled proper doubleExact canSubtract
        simp only [lift,bind_tc_ok] at called
        change (do
          let nextE ← exponent-1#i64
          ok (.cont (twiceQ ||| 1#u128,core.num.U128.wrapping_sub doubled denominator,nextE)))=ok flow at called
        apply finish _ _ called
        · rw [wrapValue];omega
        · rw [qBit];omega
        · rw [qBit,wrapValue]
          have removed := Nat.sub_add_cancel canSubtract
          nlinarith
      · rw [if_neg subtract] at called
        change (do
          let nextE ← exponent-1#i64
          ok (.cont (twiceQ,doubled,nextE)))=ok flow at called
        apply finish _ _ called
        · exact Nat.lt_of_not_ge (fun h => subtract ((UScalar.le_equiv _ _).mpr h))
        · rw [twiceExact];omega
        · rw [twiceExact,noWrap];ring
  · rw [if_neg active] at called
    exact .inr ⟨by scalar_tac,(Result.ok.inj called).symm⟩


theorem active_steps (n denominator q r : U128) (k : Nat) (positive : 0<n.val)
    (proper : r.val<denominator.val) (small : q.val<2^120)
    (balance : q.val*denominator.val+r.val=n.val*2^k) : k<248 := by
  have dh : denominator.val<2^128 := denominator.hBounds
  have upper : q.val*denominator.val+r.val<2^248 := by
    calc
      _ < (q.val+1)*denominator.val := by nlinarith
      _ ≤ 2^120*denominator.val := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt small)
      _ < 2^120*2^128 := Nat.mul_lt_mul_of_pos_left dh (by decide)
      _ = _ := by norm_num
  have lower : 2^k≤n.val*2^k := by
    simpa only [one_mul] using Nat.mul_le_mul_right (2^k) (show 1≤n.val by omega)
  by_contra! after
  have monotone : (2:Nat)^248≤2^k := Nat.pow_le_pow_right (by decide) after
  omega

theorem loop_successful (n denominator q r : U128) (exponent : I64) (k : Nat)
    (outQ outR : U128) (outE : I64) (positive : 0<n.val)
    (proper : r.val<denominator.val)
    (balance : q.val*denominator.val+r.val=n.val*2^k)
    (eValue : exponent.val=-(k:Int))
    (called : dyadic.divide_loop denominator q r exponent=ok (outQ,outR,outE)) :
    ∃ finalK : Nat, outR.val<denominator.val ∧
      outQ.val*denominator.val+outR.val=n.val*2^finalK ∧ outE.val=-(finalK:Int) := by
  unfold dyadic.divide_loop at called
  rw [loop] at called
  dsimp only at called
  cases stepCall : dyadic.divide_loop.body denominator q r exponent with
  | fail error => simp only [stepCall] at called;cases called
  | div => simp only [stepCall] at called;cases called
  | ok flow =>
    rw [stepCall] at called
    rcases body_successful denominator q r exponent flow proper stepCall with continued | stopped
    · obtain ⟨small,nextQ,nextR,nextE,same,nextProper,_,nextBalance,nextExponent⟩ := continued
      rw [same] at called
      change dyadic.divide_loop denominator nextQ nextR nextE=ok (outQ,outR,outE) at called
      have steps := active_steps n denominator q r k positive proper small balance
      have newBalance : nextQ.val*denominator.val+nextR.val=n.val*2^(k+1) := by
        rw [nextBalance,balance,pow_succ]
        ring
      have newExponent : nextE.val=-((k+1:Nat):Int) := by rw [nextExponent,eValue];omega
      exact loop_successful n denominator nextQ nextR nextE (k+1) outQ outR outE
        positive nextProper newBalance newExponent called
    · obtain ⟨_,same⟩ := stopped
      rw [same] at called
      have sameOutput := Result.ok.inj called
      have qSame : q=outQ := congrArg Prod.fst sameOutput
      have rSame : r=outR := congrArg (fun p : U128×U128×I64 => p.2.1) sameOutput
      have eSame : exponent=outE := congrArg (fun p : U128×U128×I64 => p.2.2) sameOutput
      refine ⟨k,?_,?_,?_⟩
      · exact (congrArg UScalar.val rSame).symm ▸ proper
      · rw [←qSame,←rSame]
        exact balance
      · exact (congrArg IScalar.val eSame).symm.trans eValue
termination_by 248-k

theorem ratio_value (n d q r k : Nat) (positive : 0<d)
    (balance : q*d+r=n*2^k) :
    ((q:ℚ)+(r:ℚ)/d)*(2:ℚ)^(-(k:Int))=(n:ℚ)/d := by
  have den : (d:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt positive)
  have power : (2:ℚ)^k≠0 := by positivity
  have castBalance : (q:ℚ)*(d:ℚ)+(r:ℚ)=(n:ℚ)*(2:ℚ)^k := by exact_mod_cast balance
  rw [zpow_neg,zpow_natCast]
  field_simp
  nlinarith

end Internal

/-- A successful source division represents the exact nonnegative ratio with a fractional remainder. -/
theorem successful (n denominator q : U128) (exponent : I64) (sticky : Bool)
    (positive : 0<denominator.val)
    (called : dyadic.divide n denominator=ok (q,exponent,sticky)) :
    ∃ f : ℚ, Math.Remainder sticky f ∧
      ((q.val:ℚ)+f)*(2:ℚ)^exponent.val=(n.val:ℚ)/denominator.val := by
  unfold dyadic.divide at called
  by_cases zero : n=0#u128
  · subst n
    rw [if_pos rfl] at called
    cases called
    refine ⟨0,⟨by norm_num,by norm_num,by intro;rfl⟩,?_⟩
    norm_num
  · rw [if_neg zero] at called
    have nPositive : 0<n.val := by
      by_contra! notPositive
      exact zero (UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero notPositive))
    obtain ⟨initialQ,qCall,qValue⟩ := spec_imp_exists (U128.div_spec n (by omega : denominator.val≠0))
    obtain ⟨initialR,rCall,rValue⟩ := spec_imp_exists (U128.rem_spec n (by omega : denominator.val≠0))
    have proper : initialR.val<denominator.val := by rw [rValue];exact Nat.mod_lt _ positive
    have balance : initialQ.val*denominator.val+initialR.val=n.val*2^0 := by
      rw [qValue,rValue,pow_zero,mul_one]
      simpa only [Nat.mul_comm] using Nat.div_add_mod n.val denominator.val
    rw [qCall,bind_tc_ok,rCall,bind_tc_ok] at called
    obtain ⟨state,loopCall,called⟩ := bind_successful
      (dyadic.divide_loop denominator initialQ initialR 0#i64)
      (fun (outQ,outR,outE) => ok (outQ,outE,outR != 0#u128)) (q,exponent,sticky) called
    rcases state with ⟨outQ,outR,outE⟩
    obtain ⟨k,outProper,outBalance,outExponent⟩ := Internal.loop_successful n denominator
      initialQ initialR 0#i64 0 outQ outR outE nPositive proper balance rfl loopCall
    change ok (outQ,outE,outR != 0#u128)=ok (q,exponent,sticky) at called
    have same := Result.ok.inj called
    have qSame : outQ=q := congrArg Prod.fst same
    have eSame : outE=exponent := congrArg (fun p : U128×I64×Bool => p.2.1) same
    have stickySame : (outR != 0#u128)=sticky := congrArg (fun p : U128×I64×Bool => p.2.2) same
    let f : ℚ := (outR.val:ℚ)/(denominator.val:ℚ)
    have denominatorPositive : (0:ℚ)<denominator.val := by exact_mod_cast positive
    have fraction : Math.Remainder (outR != 0#u128) f := by
      refine ⟨div_nonneg (by positivity) denominatorPositive.le,?_,?_⟩
      · apply (div_lt_one denominatorPositive).mpr
        exact_mod_cast outProper
      · intro clear
        have wordZero : outR=0#u128 := bne_eq_false_iff_eq.mp clear
        norm_num [f,wordZero]
    have value := Internal.ratio_value n.val denominator.val outQ.val outR.val k positive outBalance
    refine ⟨f,?_,?_⟩
    · rw [←stickySame]
      exact fraction
    · rw [←qSame,←eSame,outExponent]
      exact value

end Navier.Stokes3ReferenceTableCapture.U128Divide
