import Navier.Stokes3ViscosityProducerCapture.LimbBasics

/-! Partial correctness of the emitted fixed-capacity schoolbook product.
The two loop invariants retain the carry and the untouched high limbs. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic (LIMBS CERTIFICATE_LIMBS)

namespace Navier.Stokes3ViscosityProducerCapture
namespace LimbProduct

set_option autoImplicit false
set_option maxRecDepth 8192

/-- Prefix values depend only on the words actually read. -/
theorem value_agree (xs ys : List U64) (n : ℕ)
    (same : ∀ i < n, xs[i]! = ys[i]!) : value xs n = value ys n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value_succ, value_succ, ih (fun i hi => same i (by omega)), same n (by omega)]

/-- Replacing one digit preserves the weighted value after balancing the old digit. -/
theorem value_set_balance (xs : List U64) (i n : ℕ) (x : U64)
    (inside : i < n) (length : n ≤ xs.length) :
    value (xs.set i x) n + xs[i]!.val * radix ^ i =
      value xs n + x.val * radix ^ i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases before : i < n
    · have hi := ih before (by omega)
      have hn : n < xs.length := by omega
      have unchanged : (xs.set i x)[n]! = xs[n]! := by
        rw [getElem!_pos (xs.set i x) n (by simpa using hn), getElem!_pos xs n hn]
        exact List.getElem_set_ne (by omega) (by simpa using hn)
      rw [value_succ, value_succ, unchanged]
      omega
    · have eq : i = n := by omega
      subst i
      have prefix_eq : value (xs.set n x) n = value xs n := by
        apply value_agree
        intro j hj
        rw [getElem!_pos (xs.set n x) j (by simp; omega), getElem!_pos xs j (by omega)]
        exact List.getElem_set_ne (by omega) (by simp; omega)
      have digit : (xs.set n x)[n]! = x := by
        rw [getElem!_pos (xs.set n x) n (by simp; omega)]
        exact List.getElem_set_self _
      rw [value_succ, value_succ, prefix_eq, digit]
      omega

theorem limb_eq_getElem! {N : Usize} (words : Array U64 N) (i : Fin N.val) :
    limb words i = words.val[i.val]! := by
  simp only [limb, getElem!_pos words.val i.val (by rw [words.length_eq]; exact i.isLt)]

theorem array_set_balance {N : Usize} (words : Array U64 N) (i : Usize) (x : U64)
    (inside : i.val < N.val) :
    wordsValue (words.set i x) + (limb words ⟨i.val, inside⟩).val * radix ^ i.val =
      wordsValue words + x.val * radix ^ i.val := by
  simpa only [wordsValue, Array.set_val_eq, limb_eq_getElem!] using
    value_set_balance words.val i.val N.val x inside (by rw [words.length_eq])

theorem limb_set_ne {N : Usize} (words : Array U64 N) (i : Usize) (x : U64)
    (j : Fin N.val) (different : i.val ≠ j.val) :
    limb (words.set i x) j = limb words j := by
  simp only [limb, Array.set_val_eq]
  exact List.getElem_set_ne different (by simp [words.length_eq])

theorem zeroSuffix_mono {N : Usize} (words : Array U64 N) {m n : ℕ}
    (suffix : ZeroSuffix words m) (order : m ≤ n) : ZeroSuffix words n := by
  intro i hi
  exact suffix i (order.trans hi)

theorem zeroSuffix_set_below {N : Usize} (words : Array U64 N) (i : Usize) (x : U64)
    {start : ℕ} (suffix : ZeroSuffix words start) (below : i.val < start) :
    ZeroSuffix (words.set i x) start := by
  intro j hj
  rw [limb_set_ne words i x j (by omega)]
  exact suffix j hj

theorem value_of_zeroSuffix {N : Usize} (words : Array U64 N) (start : ℕ)
    (inside : start ≤ N.val) (suffix : ZeroSuffix words start) :
    wordsValue words = value words.val start := by
  have stable (n : ℕ) (lower : start ≤ n) (upper : n ≤ N.val) :
      value words.val n = value words.val start := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases eq : n = start
      · rw [eq]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have digit : (limb words ⟨m, by omega⟩).val = 0 := by
          rw [suffix ⟨m, by omega⟩ (show start ≤ m by omega)]
          rfl
        rw [value_array_succ words ⟨m, by omega⟩, digit, zero_mul, add_zero]
        exact ih m (by omega) (by omega) (by omega)
  exact stable N.val inside le_rfl

theorem zeroSuffix_repeat (N : Usize) (start : ℕ) :
    ZeroSuffix (Array.repeat N 0#u64) start := by
  intro i _
  simp only [limb, Array.repeat_val]
  exact List.getElem_replicate _

theorem wordsValue_repeat_zero (N : Usize) :
    wordsValue (Array.repeat N 0#u64) = 0 := by
  rw [value_of_zeroSuffix _ 0 (Nat.zero_le _) (zeroSuffix_repeat N 0)]
  rfl

private theorem u64_small (x : U64) : x.val < radix := x.hmax

private theorem usize_room : 161 ≤ Usize.max :=
  (show (161 : ℕ) ≤ 4294967295 by decide).trans Usize.cMax_bound_concrete.1

local notation "Wide" => Array U64 161#usize
local notation "innerBody" => NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply_loop0_loop0.body
local notation "innerLoop" => NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply_loop0_loop0
local notation "outerBody" => NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply_loop0.body
local notation "outerLoop" => NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply_loop0

private theorem inner_step (a b : Words) (lb first second : Usize) (wide : Wide)
    (carry : U128) (firstIn : first.val < 160) (lbIn : lb.val ≤ 160)
    (active : second.val < lb.val) (room : first.val + lb.val < 161)
    (carryIn : carry.val < radix) (suffix : ZeroSuffix wide (first.val + lb.val)) :
    ∃ (next : Wide) (nextCarry : U128) (nextSecond : Usize),
      innerBody a b lb first wide carry second = ok (.cont (next, nextCarry, nextSecond)) ∧
      nextSecond.val = second.val + 1 ∧ nextCarry.val < radix ∧
      ZeroSuffix next (first.val + lb.val) ∧
      wordsValue next + nextCarry.val * radix ^ (first.val + second.val + 1) =
        wordsValue wide + carry.val * radix ^ (first.val + second.val) +
          (limb a ⟨first.val, firstIn⟩).val *
            (limb b ⟨second.val, by change second.val < 160; omega⟩).val * radix ^ (first.val + second.val) := by
  let x := limb a ⟨first.val, firstIn⟩
  let y := limb b ⟨second.val, by change second.val < 160; omega⟩
  let X := core.convert.num.FromU128U64.from x
  let Y := core.convert.num.FromU128U64.from y
  have xVal : X.val = x.val := core.convert.num.FromU128U64.from_val_eq x
  have yVal : Y.val = y.val := core.convert.num.FromU128U64.from_val_eq y
  obtain ⟨slot, slotCall, slotVal⟩ := spec_imp_exists
    (Usize.add_spec (x := first) (y := second) (by have := usize_room; omega))
  have slotIn : slot.val < 161 := by omega
  let old := limb wide ⟨slot.val, slotIn⟩
  let O := core.convert.num.FromU128U64.from old
  have oldVal : O.val = old.val := core.convert.num.FromU128U64.from_val_eq old
  have xSmall := u64_small x
  have ySmall := u64_small y
  have oldSmall := u64_small old
  have productBound : x.val * y.val ≤ (radix - 1) * (radix - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have maxValue : U128.max = (radix - 1) * (radix - 1) + (radix - 1) + (radix - 1) := by
    norm_num [radix, U128.max, U128.numBits]
  have totalBound : x.val * y.val + old.val + carry.val ≤ U128.max := by
    rw [maxValue]
    omega
  obtain ⟨product, productCall, productVal⟩ := spec_imp_exists
    (U128.mul_spec (x := X) (y := Y) (by rw [xVal, yVal]; omega))
  obtain ⟨subtotal, subtotalCall, subtotalVal⟩ := spec_imp_exists
    (U128.add_spec (x := product) (y := O) (by rw [productVal, xVal, yVal, oldVal]; omega))
  obtain ⟨digit, digitCall, digitVal⟩ := spec_imp_exists
    (U128.add_spec (x := subtotal) (y := carry) (by rw [subtotalVal, productVal, xVal, yVal, oldVal]; exact totalBound))
  let low := UScalar.cast .U64 digit
  have lowVal : low.val = digit.val % radix := UScalar.cast_val_eq .U64 digit
  obtain ⟨nextCarry, carryCall, carryVal, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec digit 64#i32 (by decide) (by decide))
  have carryValue : nextCarry.val = digit.val / radix := by
    change nextCarry.val = digit.val >>> 64 at carryVal
    simpa only [Nat.shiftRight_eq_div_pow] using carryVal
  have nextCarryIn : nextCarry.val < radix := by
    rw [carryValue]
    apply (Nat.div_lt_iff_lt_mul (by norm_num [radix] : 0 < radix)).2
    have digitSmall := digit.hmax
    change digit.val < 2 ^ 128 at digitSmall
    norm_num [radix] at digitSmall ⊢
    exact digitSmall
  have updated : Array.update wide slot low = ok (wide.set slot low) := by
    obtain ⟨next, call, same⟩ := spec_imp_exists
      (Array.update_spec wide slot low (by simpa using slotIn))
    simpa only [same] using call
  obtain ⟨nextSecond, nextCall, nextVal⟩ := spec_imp_exists
    (Usize.add_spec (x := second) (y := 1#usize) (by change second.val + 1 ≤ Usize.max; have := usize_room; omega))
  refine ⟨wide.set slot low, nextCarry, nextSecond, ?_, ?_, nextCarryIn, ?_, ?_⟩
  · have aRead := limb_read a first firstIn
    have bRead := limb_read b second (show second.val < 160 by omega)
    have oldRead := limb_read wide slot slotIn
    dsimp only [X, Y, x, y] at productCall
    dsimp only [O, old] at subtotalCall
    dsimp only [low] at updated
    simp only [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply_loop0_loop0.body,
      if_pos (show second < lb from active), aRead, bRead, bind_tc_ok, lift]
    simp only [productCall, slotCall, oldRead, subtotalCall, digitCall, updated,
      carryCall, nextCall, bind_tc_ok]
    rfl
  · change nextSecond.val = second.val + 1 at nextVal
    exact nextVal
  · exact zeroSuffix_set_below wide slot low suffix (by omega)
  · have balance := array_set_balance wide slot low slotIn
    have splitDigit : low.val + nextCarry.val * radix = x.val * y.val + old.val + carry.val := by
      rw [lowVal, carryValue, Nat.mul_comm (digit.val / radix) radix,
        Nat.mod_add_div, digitVal, subtotalVal, productVal, xVal, yVal, oldVal]
    have weighted := congrArg (fun n => n * radix ^ (first.val + second.val)) splitDigit
    change wordsValue (wide.set slot low) + old.val * radix ^ slot.val =
      wordsValue wide + low.val * radix ^ slot.val at balance
    rw [slotVal] at balance
    change wordsValue (wide.set slot low) + nextCarry.val * radix ^ (first.val + second.val + 1) =
      wordsValue wide + carry.val * radix ^ (first.val + second.val) +
        x.val * y.val * radix ^ (first.val + second.val)
    rw [pow_succ]
    ring_nf at balance weighted ⊢
    omega

/-- The actual inner loop conserves the complete array value and its carried digit. -/
theorem inner_returns (a b : Words) (lb first : Usize) (wide : Wide) (carry : U128)
    (second : Usize) (firstIn : first.val < 160) (lbIn : lb.val ≤ 160)
    (room : first.val + lb.val < 161) (secondIn : second.val ≤ lb.val)
    (carryIn : carry.val < radix) (suffix : ZeroSuffix wide (first.val + lb.val)) :
    ∃ (out : Wide) (outCarry : U128),
      innerLoop a b lb wide first carry second = ok (out, outCarry) ∧
      outCarry.val < radix ∧ ZeroSuffix out (first.val + lb.val) ∧
      wordsValue out + outCarry.val * radix ^ (first.val + lb.val) +
          (limb a ⟨first.val, firstIn⟩).val * value b.val second.val * radix ^ first.val =
        wordsValue wide + carry.val * radix ^ (first.val + second.val) +
          (limb a ⟨first.val, firstIn⟩).val * value b.val lb.val * radix ^ first.val := by
  have byRank (rank : ℕ) : ∀ (wide : Wide) (carry : U128) (second : Usize),
      second.val ≤ lb.val → carry.val < radix → ZeroSuffix wide (first.val + lb.val) →
      lb.val - second.val = rank →
      ∃ (out : Wide) (outCarry : U128),
        innerLoop a b lb wide first carry second = ok (out, outCarry) ∧
        outCarry.val < radix ∧ ZeroSuffix out (first.val + lb.val) ∧
        wordsValue out + outCarry.val * radix ^ (first.val + lb.val) +
            (limb a ⟨first.val, firstIn⟩).val * value b.val second.val * radix ^ first.val =
          wordsValue wide + carry.val * radix ^ (first.val + second.val) +
            (limb a ⟨first.val, firstIn⟩).val * value b.val lb.val * radix ^ first.val := by
    induction rank using Nat.strong_induction_on with
    | h rank ih =>
      intro wide carry second secondIn carryIn suffix rankEq
      by_cases active : second.val < lb.val
      · obtain ⟨next, nextCarry, nextSecond, stepCall, nextVal, carryBound, nextSuffix, stepValue⟩ :=
          inner_step a b lb first second wide carry firstIn lbIn active room carryIn suffix
        obtain ⟨out, outCarry, outCall, outBound, outSuffix, outValue⟩ :=
          ih (lb.val - nextSecond.val) (by omega) next nextCarry nextSecond
            (by omega) carryBound nextSuffix rfl
        refine ⟨out, outCarry, ?_, outBound, outSuffix, ?_⟩
        · rw [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply_loop0_loop0,
            loop.eq_def]
          simp only [stepCall]
          exact outCall
        · rw [nextVal] at outValue
          have bNext := value_array_succ b ⟨second.val, by change second.val < 160; omega⟩
          change value b.val (second.val + 1) = value b.val second.val +
            (limb b ⟨second.val, by change second.val < 160; omega⟩).val * radix ^ second.val at bNext
          rw [bNext] at outValue
          simp only [pow_add, pow_succ] at stepValue outValue ⊢
          ring_nf at stepValue outValue ⊢
          omega
      · have atEnd : second.val = lb.val := by omega
        refine ⟨wide, carry, ?_, carryIn, suffix, ?_⟩
        · rw [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply_loop0_loop0,
            loop.eq_def]
          simp only [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply_loop0_loop0.body,
            if_neg (show ¬ second < lb from active)]
        · rw [atEnd]
  exact byRank _ wide carry second secondIn carryIn suffix rfl

private theorem outer_step (a b : Words) (la lb first : Usize) (wide : Wide)
    (laIn : la.val ≤ 160) (lbIn : lb.val ≤ 160) (size : la.val + lb.val ≤ 161)
    (active : first.val < la.val) (bSuffix : ZeroSuffix b lb.val)
    (suffix : ZeroSuffix wide (first.val + lb.val))
    (meaning : wordsValue wide = value a.val first.val * wordsValue b) :
    ∃ (next : Wide) (nextFirst : Usize),
      outerBody a b la lb wide first = ok (.cont (next, nextFirst)) ∧
      nextFirst.val = first.val + 1 ∧ ZeroSuffix next (nextFirst.val + lb.val) ∧
      wordsValue next = value a.val nextFirst.val * wordsValue b := by
  have firstIn : first.val < 160 := by omega
  obtain ⟨middle, carry, innerCall, carryBound, middleSuffix, innerValue⟩ :=
    inner_returns a b lb first wide 0#u128 0#usize firstIn lbIn (by omega)
      (by change 0 ≤ lb.val; omega) (by change 0 < radix; norm_num [radix]) suffix
  have bFull : value b.val lb.val = wordsValue b :=
    (value_of_zeroSuffix b lb.val (by change lb.val ≤ 160; exact lbIn) bSuffix).symm
  have innerMeaning : wordsValue middle + carry.val * radix ^ (first.val + lb.val) =
      wordsValue wide + (limb a ⟨first.val, firstIn⟩).val * wordsValue b * radix ^ first.val := by
    simpa only [show (0#usize : Usize).val = 0 from rfl,
      show (0#u128 : U128).val = 0 from rfl, value_zero, mul_zero, zero_mul,
      add_zero, bFull] using innerValue
  obtain ⟨slot, slotCall, slotVal⟩ := spec_imp_exists
    (Usize.add_spec (x := first) (y := lb) (by have := usize_room; omega))
  have slotIn : slot.val < 161 := by omega
  let low := UScalar.cast .U64 carry
  have lowVal : low.val = carry.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt carryBound
  have updated : Array.update middle slot low = ok (middle.set slot low) := by
    obtain ⟨next, call, same⟩ := spec_imp_exists
      (Array.update_spec middle slot low (by simpa using slotIn))
    simpa only [same] using call
  obtain ⟨nextFirst, firstCall, firstVal⟩ := spec_imp_exists
    (Usize.add_spec (x := first) (y := 1#usize) (by change first.val + 1 ≤ Usize.max; have := usize_room; omega))
  change nextFirst.val = first.val + 1 at firstVal
  refine ⟨middle.set slot low, nextFirst, ?_, firstVal, ?_, ?_⟩
  · dsimp only [low] at updated
    simp only [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply_loop0.body,
      if_pos (show first < la from active), innerCall, slotCall, lift,
      firstCall, bind_tc_ok]
    change (do
      let next ← Array.update middle slot (UScalar.cast .U64 carry)
      ok (ControlFlow.cont (β := Wide) (next, nextFirst))) = _
    simp only [updated, bind_tc_ok]
    rfl
  · have after : nextFirst.val + lb.val = first.val + lb.val + 1 := by omega
    rw [after]
    exact zeroSuffix_set_below middle slot low
      (zeroSuffix_mono middle middleSuffix (Nat.le_succ _)) (by omega)
  · have empty : limb middle ⟨slot.val, slotIn⟩ = 0#u64 :=
      middleSuffix ⟨slot.val, slotIn⟩ (by change first.val + lb.val ≤ slot.val; omega)
    have written := array_set_balance middle slot low slotIn
    rw [empty, show (0#u64 : U64).val = 0 from rfl, zero_mul, add_zero, lowVal, slotVal] at written
    rw [firstVal, written, innerMeaning, meaning, value_array_succ a ⟨first.val, firstIn⟩]
    ring

/-- The emitted outer loop builds the full prefix product, preserving its high zero suffix. -/
theorem outer_returns (a b : Words) (la lb : Usize) (wide : Wide) (first : Usize)
    (laIn : la.val ≤ 160) (lbIn : lb.val ≤ 160) (size : la.val + lb.val ≤ 161)
    (firstIn : first.val ≤ la.val) (bSuffix : ZeroSuffix b lb.val)
    (suffix : ZeroSuffix wide (first.val + lb.val))
    (meaning : wordsValue wide = value a.val first.val * wordsValue b) :
    ∃ out : Wide, outerLoop a b la lb wide first = ok out ∧
      ZeroSuffix out (la.val + lb.val) ∧
      wordsValue out = value a.val la.val * wordsValue b := by
  have byRank (rank : ℕ) : ∀ (wide : Wide) (first : Usize),
      first.val ≤ la.val → ZeroSuffix wide (first.val + lb.val) →
      wordsValue wide = value a.val first.val * wordsValue b → la.val - first.val = rank →
      ∃ out : Wide, outerLoop a b la lb wide first = ok out ∧
        ZeroSuffix out (la.val + lb.val) ∧
        wordsValue out = value a.val la.val * wordsValue b := by
    induction rank using Nat.strong_induction_on with
    | h rank ih =>
      intro wide first firstIn suffix meaning rankEq
      by_cases active : first.val < la.val
      · obtain ⟨next, nextFirst, stepCall, nextVal, nextSuffix, nextMeaning⟩ :=
          outer_step a b la lb first wide laIn lbIn size active bSuffix suffix meaning
        obtain ⟨out, outCall, outSuffix, outValue⟩ :=
          ih (la.val - nextFirst.val) (by omega) next nextFirst (by omega)
            nextSuffix nextMeaning rfl
        refine ⟨out, ?_, outSuffix, outValue⟩
        rw [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply_loop0,
          loop.eq_def]
        simp only [stepCall]
        exact outCall
      · have atEnd : first.val = la.val := by omega
        refine ⟨wide, ?_, ?_, ?_⟩
        · rw [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply_loop0,
            loop.eq_def]
          simp only [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply_loop0.body,
            if_neg (show ¬ first < la from active)]
        · rwa [atEnd] at suffix
        · rwa [atEnd] at meaning
  exact byRank _ wide first firstIn suffix meaning rfl

/- Name the emitted final copy fragment. The composition below checks its
   definitional equality with the original `multiply` tail. -/
private def copyLowReply (wide : Wide) :
    Result (core.result.Result Words
      NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.Capacity) := do
  let product := Array.repeat 160#usize 0#u64
  let (s, back) ← lift (Array.to_slice_mut product)
  let s1 ← core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U64)) wide
    { «end» := NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.LIMBS }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  let product1 := back s2
  ok (.Ok product1)

private theorem copy_low_returns (wide : Wide) :
    ∃ out : Words, copyLowReply wide = ok (.Ok out) ∧
      wordsValue out = value wide.val 160 := by
  let range : core.ops.range.RangeTo Usize :=
    { «end» := NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.LIMBS }
  obtain ⟨s, rangeCall, sliceValue, sliceLength⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec range wide.to_slice
      (by simp only [range, LIMBS, CERTIFICATE_LIMBS, Array.length_to_slice]; decide))
  have indexCall : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) wide range = ok s := by
    simpa only [Array.index_SliceIndexRangeToUsizeSlice] using rangeCall
  simp only [range, LIMBS, CERTIFICATE_LIMBS, Slice.length] at sliceLength
  change s.val.length = 160 at sliceLength
  simp only [range, LIMBS, CERTIFICATE_LIMBS, Array.val_to_slice] at sliceValue
  change s.val = wide.val.slice 0 160 at sliceValue
  rw [List.slice_zero_j] at sliceValue
  let product := Array.repeat 160#usize 0#u64
  have sameLength : product.to_slice.length = s.length := by
    change product.val.length = s.val.length
    rw [product.length_eq, sliceLength]
    rfl
  obtain ⟨copied, copyCall, same⟩ := spec_imp_exists
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 product.to_slice s sameLength)
  have copiedCall : core.slice.Slice.copy_from_slice core.marker.CopyU64 product.to_slice s = ok s := by
    simpa only [same] using copyCall
  let out := Array.from_slice product s
  have outValue : out.val = wide.val.take 160 := by
    rw [Array.from_slice_val product s (show s.val.length = (160#usize : Usize).val from sliceLength)]
    exact sliceValue
  refine ⟨out, ?_, ?_⟩
  · dsimp only [range] at indexCall
    simp only [copyLowReply, lift, Array.to_slice_mut, bind_tc_ok]
    change (do
      let source ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U64)) wide
        { «end» := NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.LIMBS }
      let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU64 product.to_slice source
      ok (core.result.Result.Ok (Array.from_slice product copied))) = _
    simp only [indexCall, copiedCall, bind_tc_ok]
    rfl
  · unfold wordsValue
    rw [outValue]
    apply value_agree
    intro i hi
    exact List.getElem!_take_of_lt 160 i wide.val hi

end LimbProduct

open LimbProduct

/-- Every successful return of the actual emitted schoolbook product has its
exact little-endian natural-number meaning. Capacity remains a refusal branch. -/
theorem multiply_successful (a b out : Words)
    (called : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply a b =
      ok (.Ok out)) : wordsValue out = wordsValue a * wordsValue b := by
  obtain ⟨la, aCall, aMeaning⟩ := spec_imp_exists (length_spec a)
  obtain ⟨lb, bCall, bMeaning⟩ := spec_imp_exists (length_spec b)
  have aFull : wordsValue a = value a.val la.val :=
    value_of_zeroSuffix a la.val (by change la.val ≤ 160; exact aMeaning.1) aMeaning.2.1
  have bFull : wordsValue b = value b.val lb.val :=
    value_of_zeroSuffix b lb.val (by change lb.val ≤ 160; exact bMeaning.1) bMeaning.2.1
  unfold NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.multiply at called
  simp only [aCall, bCall, bind_tc_ok] at called
  by_cases aZero : la = 0#usize
  · simp only [if_pos aZero] at called
    have same : Array.repeat 160#usize 0#u64 = out := core.result.Result.Ok.inj (Result.ok.inj called)
    rw [← same, wordsValue_repeat_zero, aFull]
    have zero : la.val = 0 := by rw [aZero]; rfl
    rw [zero, value_zero, zero_mul]
  · simp only [if_neg aZero] at called
    by_cases bZero : lb = 0#usize
    · simp only [if_pos bZero] at called
      have same : Array.repeat 160#usize 0#u64 = out := core.result.Result.Ok.inj (Result.ok.inj called)
      rw [← same, wordsValue_repeat_zero, bFull]
      have zero : lb.val = 0 := by rw [bZero]; rfl
      rw [zero, value_zero, mul_zero]
    · simp only [if_neg bZero] at called
      have sumRoom : la.val + lb.val ≤ Usize.max := by
        have maxRoom : 320 ≤ Usize.max :=
          (show (320 : ℕ) ≤ 4294967295 by decide).trans Usize.cMax_bound_concrete.1
        have := aMeaning.1
        have := bMeaning.1
        omega
      obtain ⟨sum, sumCall, sumVal⟩ := spec_imp_exists
        (Usize.add_spec (x := la) (y := lb) sumRoom)
      have limitCall : (LIMBS + 1#usize) = ok 161#usize := by
        rw [LIMBS, CERTIFICATE_LIMBS]
        obtain ⟨limit, call, value⟩ := spec_imp_exists
          (Usize.add_spec (x := 160#usize) (y := 1#usize)
            (show (160#usize : Usize).val + (1#usize : Usize).val ≤ Usize.max from usize_room))
        have same : limit = 161#usize := by
          apply UScalar.eq_of_val_eq
          exact value
        simpa only [same] using call
      simp only [sumCall, limitCall, bind_tc_ok] at called
      by_cases oversized : sum > 161#usize
      · simp only [if_pos oversized] at called
        cases called
      · simp only [if_neg oversized] at called
        have size : la.val + lb.val ≤ 161 := by
          change ¬ 161 < sum.val at oversized
          omega
        obtain ⟨wide, wideCall, _, wideValue⟩ :=
          outer_returns a b la lb (Array.repeat 161#usize 0#u64) 0#usize
            aMeaning.1 bMeaning.1 size (by change 0 ≤ la.val; omega) bMeaning.2.1
            (zeroSuffix_repeat _ _)
            (by
              rw [wordsValue_repeat_zero]
              change 0 = value a.val 0 * wordsValue b
              rw [value_zero, zero_mul])
        simp only [wideCall, bind_tc_ok] at called
        have topRead : Array.index_usize wide LIMBS =
            ok (limb wide ⟨160, by decide⟩) := by
          rw [LIMBS, CERTIFICATE_LIMBS]
          exact limb_read wide 160#usize (by decide)
        simp only [topRead, bind_tc_ok] at called
        by_cases topZero : limb wide ⟨160, by decide⟩ = 0#u64
        · simp only [topZero, bne_self_eq_false, Bool.false_eq_true, reduceIte] at called
          change LimbProduct.copyLowReply wide = ok (.Ok out) at called
          obtain ⟨copied, copyCall, copyValue⟩ := LimbProduct.copy_low_returns wide
          have same : copied = out :=
            core.result.Result.Ok.inj (Result.ok.inj (copyCall.symm.trans called))
          have lowValue : wordsValue wide = value wide.val 160 := by
            change value wide.val (160 + 1) = value wide.val 160
            rw [value_array_succ wide ⟨160, by decide⟩, topZero,
              show (0#u64 : U64).val = 0 from rfl, zero_mul, add_zero]
          rw [same] at copyValue
          rw [copyValue, ← lowValue, wideValue, ← aFull]
        · simp only [bne_iff_ne, if_pos topZero] at called
          cases called

/-- info: 'Navier.Stokes3ViscosityProducerCapture.LimbProduct.value_set_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LimbProduct.value_set_balance

/-- info: 'Navier.Stokes3ViscosityProducerCapture.LimbProduct.array_set_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LimbProduct.array_set_balance

/-- info: 'Navier.Stokes3ViscosityProducerCapture.LimbProduct.zeroSuffix_set_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LimbProduct.zeroSuffix_set_below

/-- info: 'Navier.Stokes3ViscosityProducerCapture.LimbProduct.value_of_zeroSuffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LimbProduct.value_of_zeroSuffix

/-- info: 'Navier.Stokes3ViscosityProducerCapture.LimbProduct.inner_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LimbProduct.inner_returns

/-- info: 'Navier.Stokes3ViscosityProducerCapture.LimbProduct.outer_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LimbProduct.outer_returns

/-- info: 'Navier.Stokes3ViscosityProducerCapture.multiply_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiply_successful

end Navier.Stokes3ViscosityProducerCapture
