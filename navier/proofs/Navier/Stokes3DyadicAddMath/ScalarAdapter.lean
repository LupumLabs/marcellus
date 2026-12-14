import Aeneas
import Navier.Stokes3DyadicAddMath.Round

open Aeneas Aeneas.Std Result WP

namespace Navier.Stokes3DyadicAddMath

private theorem signed_min : I128.min = -(2 ^ 127) := by
  rw [I128.min_eq]
  decide

private theorem signed_max : I128.max = 2 ^ 127 - 1 := by
  rw [I128.max_eq]
  decide

private theorem shift_left_exact (m : I128) (s : I64) (sLo : 0 ≤ s.val) (sHi : s.val < 128)
    (fit : FitsI128 (m.val <<< s.toNat)) :
    ∃ x, (m <<< s) = ok x ∧ x.val = m.val <<< s.toNat := by
  obtain ⟨x, called, val, _⟩ := spec_imp_exists (I128.ShiftLeft_IScalar_spec m s sLo sHi)
  refine ⟨x, called, ?_⟩
  have sz : I128.size = (2 : Nat)^128 := by rw [I128.size_eq]; decide
  rw [val, sz]
  exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds 127 _ fit.1 fit.2

private theorem shift_right_exact (m : I128) (s : I64) (sLo : 0 ≤ s.val) (sHi : s.val < 128) :
    ∃ x, (m >>> s) = ok x ∧ x.val = m.val >>> s.toNat := by
  obtain ⟨x, called, val, _⟩ := spec_imp_exists (I128.ShiftRight_IScalar_spec m s sLo sHi)
  exact ⟨x, called, val⟩

/-- The two actual word shifts used when the source's large-drop test is false. -/
theorem small_drop_words (m : I128) (drop : I64) (normal : NormalMantissa m.val)
    (d0 : 0 ≤ drop.val) (dHi : drop.val < 127) :
    ∃ floor restored, (m >>> drop) = ok floor ∧ (floor <<< drop) = ok restored ∧
      floor.val = alignedFloor m.val drop.toNat ∧
      (restored ≠ m ↔ alignedSticky m.val drop.toNat = true) := by
  have small : ¬ 127 ≤ drop.toNat := by
    change ¬ 127 ≤ drop.val.toNat
    omega
  obtain ⟨floor, floorCall, floorVal⟩ := shift_right_exact m drop d0 (dHi.trans (by decide))
  have fv : floor.val = alignedFloor m.val drop.toNat := by
    rw [floorVal, alignedFloor, if_neg small]
  have f := (aligned_floor_fit m.val drop.toNat normal).resolve_right small
  have restoreFit : FitsI128 (floor.val <<< drop.toNat) := by rw [fv]; exact f.2
  obtain ⟨restored, restoreCall, restoreVal⟩ :=
    shift_left_exact floor drop d0 (dHi.trans (by decide)) restoreFit
  refine ⟨floor, restored, floorCall, restoreCall, fv, ?_⟩
  rw [alignedSticky, if_neg small, decide_eq_true_eq, ← fv, ← restoreVal]
  exact ⟨fun h v => h (IScalar.eq_of_val_eq v), fun h v => h (IScalar.val_eq_of_eq v)⟩

/-- The saturating branch returns a signed floor and forces sticky without a word shift. -/
theorem large_drop_words (m : I128) (drop : I64) (large : 127 ≤ drop.val) :
    let floor := if m < 0#i128 then (-1)#i128 else 0#i128
    floor.val = alignedFloor m.val drop.toNat ∧ alignedSticky m.val drop.toNat = true := by
  have largeNat : 127 ≤ drop.toNat := by
    change 127 ≤ drop.val.toNat
    omega
  dsimp only
  rw [alignedFloor, alignedSticky, if_pos largeNat, if_pos largeNat]
  by_cases neg : m.val < 0
  · have wordNeg : m < 0#i128 := (IScalar.lt_equiv _ _).mpr neg
    rw [if_pos wordNeg, if_pos neg]
    exact ⟨by decide, rfl⟩
  · have wordNotNeg : ¬m < 0#i128 := fun h => neg ((IScalar.lt_equiv _ _).mp h)
    rw [if_neg wordNotNeg, if_neg neg]
    exact ⟨by decide, rfl⟩

/-- The checked I64 alignment prefix after sign-extending the ordered I32 exponents. -/
theorem alignment_i64_words (eb es : I32) (order : es.val ≤ eb.val) :
    let big := core.convert.num.FromI64I32.from eb
    let small := core.convert.num.FromI64I32.from es
    ∃ offset lift drop, (big - (6#i64)) = ok offset ∧
      (big - core.cmp.impls.OrdI64.max small offset) = ok lift ∧
      (core.cmp.impls.OrdI64.max small offset - small) = ok drop ∧
      (core.cmp.impls.OrdI64.max small offset).val = target eb.val es.val ∧
      lift.val = liftAmount eb.val es.val ∧ drop.val = dropAmount eb.val es.val := by
  let big := core.convert.num.FromI64I32.from eb
  let small := core.convert.num.FromI64I32.from es
  have bigV : big.val = eb.val := core.convert.num.FromI64I32.from_val_eq eb
  have smallV : small.val = es.val := core.convert.num.FromI64I32.from_val_eq es
  have blo : -(2 ^ 31 : ℤ) ≤ eb.val := eb.hmin
  have bhi : eb.val < (2 ^ 31 : ℤ) := eb.hmax
  have slo : -(2 ^ 31 : ℤ) ≤ es.val := es.hmin
  have min64 : I64.min = -(9223372036854775808 : ℤ) := by rw [I64.min_eq]
  have max64 : I64.max = (9223372036854775807 : ℤ) := by rw [I64.max_eq]
  have six : (6#i64).val = 6 := by decide
  have offlo : I64.min ≤ big.val - (6#i64).val := by
    rw [min64, bigV, six]
    norm_num at blo
    omega
  have offhi : big.val - (6#i64).val ≤ I64.max := by
    rw [max64, bigV, six]
    norm_num at bhi
    omega
  obtain ⟨offset, offsetCall, offsetVal⟩ := spec_imp_exists (I64.sub_spec offlo offhi)
  let t := core.cmp.impls.OrdI64.max small offset
  have tv : t.val = target eb.val es.val := by
    rw [core.cmp.impls.OrdI64.max_val, smallV, offsetVal, bigV, six, target]
  have liftV : big.val - t.val = liftAmount eb.val es.val := by rw [bigV, tv, liftAmount]
  have dropV : t.val - small.val = dropAmount eb.val es.val := by rw [smallV, tv, dropAmount]
  obtain ⟨_, _, dropLo, dropHi, liftLo, liftHi⟩ :=
    alignment_exponent_bounds eb.val es.val order slo bhi
  have ll : I64.min ≤ big.val - t.val := by rw [min64, liftV]; omega
  have lh : big.val - t.val ≤ I64.max := by rw [max64, liftV]; omega
  have dl : I64.min ≤ t.val - small.val := by rw [min64, dropV]; omega
  have dh : t.val - small.val ≤ I64.max := by rw [max64, dropV]; norm_num at dropHi; omega
  obtain ⟨lift, liftCall, liftVal⟩ := spec_imp_exists (I64.sub_spec ll lh)
  obtain ⟨drop, dropCall, dropVal⟩ := spec_imp_exists (I64.sub_spec dl dh)
  exact ⟨offset, lift, drop, offsetCall, liftCall, dropCall, tv, liftVal.trans liftV, dropVal.trans dropV⟩

/-- The exact lifted word and checked I128 addition reached after alignment. -/
theorem aligned_sum_words (big small : I128) (eb es : ℤ) (lift : I64) (floor : I128)
    (bigNorm : NormalMantissa big.val) (smallNorm : NormalMantissa small.val) (order : es ≤ eb)
    (liftValue : lift.val = liftAmount eb es)
    (floorValue : floor.val = alignedFloor small.val (dropAmount eb es).toNat) :
    ∃ lifted sum, (big <<< lift) = ok lifted ∧ lifted + floor = ok sum ∧
      lifted.val = big.val <<< (liftAmount eb es).toNat ∧
      sum.val = roundedInput big.val small.val eb es := by
  obtain ⟨liftLo, liftHi, _⟩ := shift_amounts eb es order
  have lo : 0 ≤ lift.val := by rwa [liftValue]
  have hi : lift.val < 128 := by rw [liftValue]; omega
  have natValue : lift.toNat = (liftAmount eb es).toNat := congrArg Int.toNat liftValue
  obtain ⟨fit, sumLo, sumHi⟩ := aligned_sum_fit big.val small.val eb es bigNorm smallNorm order
  rw [← natValue] at fit
  obtain ⟨lifted, liftCall, lv⟩ := shift_left_exact big lift lo hi fit
  have sumValue : lifted.val + floor.val = roundedInput big.val small.val eb es := by
    rw [lv, natValue, floorValue, roundedInput]
  have addLo : I128.min ≤ lifted.val + floor.val := by
    rw [signed_min, sumValue]
    exact sumLo.le
  have addHi : lifted.val + floor.val ≤ I128.max := by
    rw [signed_max, sumValue]
    omega
  obtain ⟨sum, addCall, av⟩ := spec_imp_exists (I128.add_spec addLo addHi)
  exact ⟨lifted, sum, liftCall, addCall, lv.trans (by rw [natValue]), av.trans sumValue⟩

/-- The normalized word equality used after an actual I32 packing cast. -/
theorem fit_i32_word (e : ℤ) :
    (∃ word : I32, word.val = e) ↔ -(2 ^ 31) ≤ e ∧ e < 2 ^ 31 := by
  constructor
  · intro h
    obtain ⟨word, wordValue⟩ := h
    rw [← wordValue]
    exact word.hBounds
  · intro fit
    exact ⟨I32.ofIntCore e fit, I32.ofInt_val_eq fit⟩

/-- info: 'Navier.Stokes3DyadicAddMath.small_drop_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_drop_words

/-- info: 'Navier.Stokes3DyadicAddMath.large_drop_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms large_drop_words

/-- info: 'Navier.Stokes3DyadicAddMath.alignment_i64_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms alignment_i64_words

/-- info: 'Navier.Stokes3DyadicAddMath.aligned_sum_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aligned_sum_words

/-- info: 'Navier.Stokes3DyadicAddMath.fit_i32_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fit_i32_word

end Navier.Stokes3DyadicAddMath
