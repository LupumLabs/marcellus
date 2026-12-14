import Navier.Stokes3ViscosityProducerCapture.LimbProduct
import Navier.Stokes3ViscosityProducerCapture.LimbOrder

/-! Exact carry and borrow accounting for the emitted active-width operations. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic (LIMBS CERTIFICATE_LIMBS)

namespace Navier.Stokes3ViscosityProducerCapture
namespace LimbAddSubtract

open LimbProduct
set_option autoImplicit false

private theorem bool_word (b : Bool) :
    (core.convert.num.FromU64Bool.from b).val = b.toNat := by
  cases b <;> rfl

private theorem bool_bound (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

private theorem add_digit (x y : U64) :
    (core.num.U64.overflowing_add x y).1.val +
        (core.num.U64.overflowing_add x y).2.toNat * radix = x.val + y.val := by
  have meaning := core.num.U64.overflowing_add_eq x y
  split at meaning
  · rw [meaning.2]
    change (core.num.U64.overflowing_add x y).1.val + radix = x.val + y.val
    simpa only [UScalar.size, UScalarTy.numBits] using meaning.1
  · rw [meaning.2]
    change (core.num.U64.overflowing_add x y).1.val + 0 = x.val + y.val
    simpa only [add_zero] using meaning.1

private theorem sub_digit (x y : U64) :
    (core.num.U64.overflowing_sub x y).1.val + y.val =
      x.val + (core.num.U64.overflowing_sub x y).2.toNat * radix := by
  have meaning := core.num.U64.overflowing_sub_eq x y
  split at meaning
  · rw [meaning.2]
    simpa only [UScalar.size, UScalarTy.numBits, Bool.toNat_true, one_mul] using meaning.1
  · rw [meaning.2]
    change (core.num.U64.overflowing_sub x y).1.val + y.val = x.val + 0
    have := meaning.1
    omega

private theorem add_with_carry (x y : U64) (carry : Bool) :
    let first := core.num.U64.overflowing_add x y
    let second := core.num.U64.overflowing_add first.1 (core.convert.num.FromU64Bool.from carry)
    second.1.val + (if first.2 then true else second.2).toNat * radix =
      x.val + y.val + carry.toNat := by
  let first := core.num.U64.overflowing_add x y
  let second := core.num.U64.overflowing_add first.1 (core.convert.num.FromU64Bool.from carry)
  have one := add_digit x y
  have two := add_digit first.1 (core.convert.num.FromU64Bool.from carry)
  change first.1.val + first.2.toNat * radix = x.val + y.val at one
  change second.1.val + second.2.toNat * radix =
    first.1.val + (core.convert.num.FromU64Bool.from carry).val at two
  rw [bool_word] at two
  have xBound : x.val < radix := x.hmax
  have yBound : y.val < radix := y.hmax
  have cBound := bool_bound carry
  have distinct : ¬ (first.2 = true ∧ second.2 = true) := by
    rintro ⟨a, b⟩
    rw [a] at one
    rw [b] at two
    change first.1.val + radix = x.val + y.val at one
    change second.1.val + radix = first.1.val + carry.toNat at two
    omega
  have flags : (if first.2 then true else second.2).toNat = first.2.toNat + second.2.toNat := by
    cases a : first.2 <;> cases b : second.2 <;> simp_all
  change second.1.val + (if first.2 then true else second.2).toNat * radix = _
  rw [flags, Nat.add_mul]
  calc
    second.1.val + (first.2.toNat * radix + second.2.toNat * radix) =
        (second.1.val + second.2.toNat * radix) + first.2.toNat * radix := by ac_rfl
    _ = (first.1.val + carry.toNat) + first.2.toNat * radix := by rw [two]
    _ = (first.1.val + first.2.toNat * radix) + carry.toNat := by ac_rfl
    _ = x.val + y.val + carry.toNat := by rw [one]

private theorem sub_with_borrow (x y : U64) (borrow : Bool) :
    let first := core.num.U64.overflowing_sub x y
    let second := core.num.U64.overflowing_sub first.1 (core.convert.num.FromU64Bool.from borrow)
    second.1.val + y.val + borrow.toNat =
      x.val + (if first.2 then true else second.2).toNat * radix := by
  let first := core.num.U64.overflowing_sub x y
  let second := core.num.U64.overflowing_sub first.1 (core.convert.num.FromU64Bool.from borrow)
  have one := sub_digit x y
  have two := sub_digit first.1 (core.convert.num.FromU64Bool.from borrow)
  change first.1.val + y.val = x.val + first.2.toNat * radix at one
  change second.1.val + (core.convert.num.FromU64Bool.from borrow).val =
    first.1.val + second.2.toNat * radix at two
  rw [bool_word] at two
  have yBound : y.val < radix := y.hmax
  have outBound : second.1.val < radix := second.1.hmax
  have bBound := bool_bound borrow
  have distinct : ¬ (first.2 = true ∧ second.2 = true) := by
    rintro ⟨a, b⟩
    rw [a] at one
    rw [b] at two
    change first.1.val + y.val = x.val + radix at one
    change second.1.val + borrow.toNat = first.1.val + radix at two
    omega
  have flags : (if first.2 then true else second.2).toNat = first.2.toNat + second.2.toNat := by
    cases a : first.2 <;> cases b : second.2 <;> simp_all
  change second.1.val + y.val + borrow.toNat = _
  rw [flags, Nat.add_mul]
  calc
    second.1.val + y.val + borrow.toNat = (second.1.val + borrow.toNat) + y.val := by ac_rfl
    _ = (first.1.val + second.2.toNat * radix) + y.val := by rw [two]
    _ = (first.1.val + y.val) + second.2.toNat * radix := by ac_rfl
    _ = (x.val + first.2.toNat * radix) + second.2.toNat * radix := by rw [one]
    _ = x.val + (first.2.toNat * radix + second.2.toNat * radix) := by ac_rfl

private theorem max_returns (a b : Usize) :
    ∃ n : Usize, NavierStokes3ViscosityProducerCapture.core.cmp.Ord.max.default
      core.cmp.OrdUsize a b = ok n ∧ n.val = max a.val b.val := by
  let top := core.cmp.impls.OrdUsize.max a b
  exact ⟨top, NavierStokes3ViscosityProducerCapture.max_usize_eq a b,
    core.cmp.impls.OrdUsize.max_val a b⟩

private theorem usize_room : 161 ≤ Usize.max :=
  (show (161 : ℕ) ≤ 4294967295 by decide).trans Usize.cMax_bound_concrete.1

local notation "addBody" => NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.add_loop.body
local notation "addLoop" => NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.add_loop
local notation "subBody" => NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign_loop.body
local notation "subLoop" => NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign_loop

private theorem add_step (a b sum : Words) (n index : Usize) (carry : Bool)
    (bounded : n.val ≤ 160) (active : index.val < n.val)
    (suffix : ZeroSuffix sum index.val) :
    ∃ (next : Words) (nextCarry : Bool) (nextIndex : Usize),
      addBody a b n sum carry index = ok (.cont (next, nextCarry, nextIndex)) ∧
      nextIndex.val = index.val + 1 ∧ ZeroSuffix next nextIndex.val ∧
      wordsValue next + nextCarry.toNat * radix ^ (index.val + 1) =
        wordsValue sum + carry.toNat * radix ^ index.val +
          ((limb a ⟨index.val, by change index.val < 160; omega⟩).val +
            (limb b ⟨index.val, by change index.val < 160; omega⟩).val) * radix ^ index.val := by
  have inside : index.val < 160 := by omega
  let x := limb a ⟨index.val, inside⟩
  let y := limb b ⟨index.val, inside⟩
  let first := core.num.U64.overflowing_add x y
  let second := core.num.U64.overflowing_add first.1 (core.convert.num.FromU64Bool.from carry)
  let nextCarry := if first.2 then true else second.2
  have digitMeaning := add_with_carry x y carry
  change second.1.val + nextCarry.toNat * radix = x.val + y.val + carry.toNat at digitMeaning
  have updated : Array.update sum index second.1 = ok (sum.set index second.1) := by
    obtain ⟨next, call, same⟩ := spec_imp_exists
      (Array.update_spec sum index second.1 (by simpa using inside))
    simpa only [same] using call
  have carryCall : (if first.2 then ok true else ok second.2) = ok nextCarry := by
    cases h : first.2 <;> simp [nextCarry, h]
  obtain ⟨nextIndex, indexCall, indexVal⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize)
      (by change index.val + 1 ≤ Usize.max; have := usize_room; omega))
  change nextIndex.val = index.val + 1 at indexVal
  refine ⟨sum.set index second.1, nextCarry, nextIndex, ?_, indexVal, ?_, ?_⟩
  · have aRead := limb_read a index inside
    have bRead := limb_read b index inside
    dsimp only [first, second, x, y, core.num.U64.overflowing_add, UScalar.overflowing_add] at updated carryCall
    simp only [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.add_loop.body,
      if_pos (show index < n from active), aRead, bRead, lift, bind_tc_ok,
      core.num.U64.overflowing_add, UScalar.overflowing_add, uncurry_apply_pair]
    simp only [updated, indexCall, bind_tc_ok]
    exact congrArg (fun reply : Result Bool => Aeneas.Std.bind reply (fun flag =>
      ok (ControlFlow.cont (β := Words × Bool) (sum.set index second.1, flag, nextIndex)))) carryCall
  · rw [indexVal]
    exact zeroSuffix_set_below sum index second.1
      (zeroSuffix_mono sum suffix (Nat.le_succ _)) (by omega)
  · have empty : limb sum ⟨index.val, inside⟩ = 0#u64 := suffix _ le_rfl
    have written := array_set_balance sum index second.1 inside
    rw [empty, show (0#u64 : U64).val = 0 from rfl, zero_mul, add_zero] at written
    change wordsValue (sum.set index second.1) + nextCarry.toNat * radix ^ (index.val + 1) =
      wordsValue sum + carry.toNat * radix ^ index.val + (x.val + y.val) * radix ^ index.val
    rw [written, pow_succ]
    calc
      wordsValue sum + second.1.val * radix ^ index.val +
          nextCarry.toNat * (radix ^ index.val * radix) =
          wordsValue sum + (second.1.val + nextCarry.toNat * radix) * radix ^ index.val := by ring
      _ = wordsValue sum + (x.val + y.val + carry.toNat) * radix ^ index.val := by rw [digitMeaning]
      _ = wordsValue sum + carry.toNat * radix ^ index.val + (x.val + y.val) * radix ^ index.val := by ring

/-- The actual addition loop retains its final carry and all untouched high digits. -/
theorem add_loop_returns (a b sum : Words) (n index : Usize) (carry : Bool)
    (bounded : n.val ≤ 160) (inside : index.val ≤ n.val)
    (suffix : ZeroSuffix sum index.val) :
    ∃ (out : Words) (outCarry : Bool), addLoop a b n sum carry index = ok (out, outCarry) ∧
      ZeroSuffix out n.val ∧
      wordsValue out + outCarry.toNat * radix ^ n.val + value a.val index.val + value b.val index.val =
        wordsValue sum + carry.toNat * radix ^ index.val + value a.val n.val + value b.val n.val := by
  have byRank (rank : ℕ) : ∀ (sum : Words) (carry : Bool) (index : Usize),
      index.val ≤ n.val → ZeroSuffix sum index.val → n.val - index.val = rank →
      ∃ (out : Words) (outCarry : Bool), addLoop a b n sum carry index = ok (out, outCarry) ∧
        ZeroSuffix out n.val ∧
        wordsValue out + outCarry.toNat * radix ^ n.val + value a.val index.val + value b.val index.val =
          wordsValue sum + carry.toNat * radix ^ index.val + value a.val n.val + value b.val n.val := by
    induction rank using Nat.strong_induction_on with
    | h rank ih =>
      intro sum carry index inside suffix rankEq
      by_cases active : index.val < n.val
      · obtain ⟨next, nextCarry, nextIndex, stepCall, nextVal, nextSuffix, stepValue⟩ :=
          add_step a b sum n index carry bounded active suffix
        obtain ⟨out, outCarry, outCall, outSuffix, outValue⟩ :=
          ih (n.val - nextIndex.val) (by omega) next nextCarry nextIndex (by omega) nextSuffix rfl
        refine ⟨out, outCarry, ?_, outSuffix, ?_⟩
        · rw [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.add_loop,
            loop.eq_def]
          simp only [stepCall]
          exact outCall
        · rw [nextVal] at outValue
          rw [value_array_succ a ⟨index.val, by change index.val < 160; omega⟩,
            value_array_succ b ⟨index.val, by change index.val < 160; omega⟩] at outValue
          simp only [pow_succ] at stepValue outValue
          ring_nf at stepValue outValue ⊢
          omega
      · have atEnd : index.val = n.val := by omega
        refine ⟨sum, carry, ?_, ?_, ?_⟩
        · rw [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.add_loop,
            loop.eq_def]
          simp only [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.add_loop.body,
            if_neg (show ¬ index < n from active)]
        · rwa [atEnd] at suffix
        · rw [atEnd]
  exact byRank _ sum carry index inside suffix rfl

private theorem sub_step (a b : Words) (n index : Usize) (borrow : Bool)
    (bounded : n.val ≤ 160) (active : index.val < n.val) :
    ∃ (next : Words) (nextBorrow : Bool) (nextIndex : Usize),
      subBody b n a borrow index = ok (.cont (next, nextBorrow, nextIndex)) ∧
      nextIndex.val = index.val + 1 ∧
      (∀ j : Fin 160, n.val ≤ j.val → limb next j = limb a j) ∧
      wordsValue next + (limb b ⟨index.val, by change index.val < 160; omega⟩).val * radix ^ index.val +
          borrow.toNat * radix ^ index.val =
        wordsValue a + nextBorrow.toNat * radix ^ (index.val + 1) := by
  have inside : index.val < 160 := by omega
  let x := limb a ⟨index.val, inside⟩
  let y := limb b ⟨index.val, inside⟩
  let first := core.num.U64.overflowing_sub x y
  let second := core.num.U64.overflowing_sub first.1 (core.convert.num.FromU64Bool.from borrow)
  let nextBorrow := if first.2 then true else second.2
  have digitMeaning := sub_with_borrow x y borrow
  change second.1.val + y.val + borrow.toNat = x.val + nextBorrow.toNat * radix at digitMeaning
  have updated : Array.update a index second.1 = ok (a.set index second.1) := by
    obtain ⟨next, call, same⟩ := spec_imp_exists
      (Array.update_spec a index second.1 (by simpa using inside))
    simpa only [same] using call
  have borrowCall : (if first.2 then ok true else ok second.2) = ok nextBorrow := by
    cases h : first.2 <;> simp [nextBorrow, h]
  obtain ⟨nextIndex, indexCall, indexVal⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize)
      (by change index.val + 1 ≤ Usize.max; have := usize_room; omega))
  change nextIndex.val = index.val + 1 at indexVal
  refine ⟨a.set index second.1, nextBorrow, nextIndex, ?_, indexVal, ?_, ?_⟩
  · have aRead := limb_read a index inside
    have bRead := limb_read b index inside
    dsimp only [first, second, x, y, core.num.U64.overflowing_sub, UScalar.overflowing_sub] at updated borrowCall
    simp only [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign_loop.body,
      if_pos (show index < n from active), aRead, bRead, lift, bind_tc_ok,
      core.num.U64.overflowing_sub, UScalar.overflowing_sub, uncurry_apply_pair]
    simp only [updated, indexCall, bind_tc_ok]
    exact congrArg (fun reply : Result Bool => Aeneas.Std.bind reply (fun flag =>
      ok (ControlFlow.cont (β := Words) (a.set index second.1, flag, nextIndex)))) borrowCall
  · intro j after
    exact limb_set_ne a index second.1 j (by omega)
  · have written := array_set_balance a index second.1 inside
    change wordsValue (a.set index second.1) + x.val * radix ^ index.val =
      wordsValue a + second.1.val * radix ^ index.val at written
    change wordsValue (a.set index second.1) + y.val * radix ^ index.val + borrow.toNat * radix ^ index.val =
      wordsValue a + nextBorrow.toNat * radix ^ (index.val + 1)
    rw [pow_succ]
    have balanced :
        (wordsValue (a.set index second.1) + y.val * radix ^ index.val + borrow.toNat * radix ^ index.val) +
            x.val * radix ^ index.val =
          (wordsValue a + nextBorrow.toNat * (radix ^ index.val * radix)) + x.val * radix ^ index.val := by
      calc
        _ = (wordsValue (a.set index second.1) + x.val * radix ^ index.val) +
              (y.val + borrow.toNat) * radix ^ index.val := by ring
        _ = (wordsValue a + second.1.val * radix ^ index.val) +
              (y.val + borrow.toNat) * radix ^ index.val := by rw [written]
        _ = wordsValue a + (second.1.val + y.val + borrow.toNat) * radix ^ index.val := by ring
        _ = wordsValue a + (x.val + nextBorrow.toNat * radix) * radix ^ index.val := by rw [digitMeaning]
        _ = _ := by ring
    exact Nat.add_right_cancel balanced

/-- The discarded final borrow is retained in the theorem, at the actual loop width. -/
theorem subtract_loop_returns (a b : Words) (n index : Usize) (borrow : Bool)
    (bounded : n.val ≤ 160) (inside : index.val ≤ n.val) :
    ∃ (out : Words) (outBorrow : Bool), subLoop a b n borrow index = ok out ∧
      (∀ j : Fin 160, n.val ≤ j.val → limb out j = limb a j) ∧
      wordsValue out + value b.val n.val + borrow.toNat * radix ^ index.val =
        wordsValue a + value b.val index.val + outBorrow.toNat * radix ^ n.val := by
  have byRank (rank : ℕ) : ∀ (a : Words) (borrow : Bool) (index : Usize),
      index.val ≤ n.val → n.val - index.val = rank →
      ∃ (out : Words) (outBorrow : Bool), subLoop a b n borrow index = ok out ∧
        (∀ j : Fin 160, n.val ≤ j.val → limb out j = limb a j) ∧
        wordsValue out + value b.val n.val + borrow.toNat * radix ^ index.val =
          wordsValue a + value b.val index.val + outBorrow.toNat * radix ^ n.val := by
    induction rank using Nat.strong_induction_on with
    | h rank ih =>
      intro a borrow index inside rankEq
      by_cases active : index.val < n.val
      · obtain ⟨next, nextBorrow, nextIndex, stepCall, nextVal, nextUnchanged, stepValue⟩ :=
          sub_step a b n index borrow bounded active
        obtain ⟨out, outBorrow, outCall, outUnchanged, outValue⟩ :=
          ih (n.val - nextIndex.val) (by omega) next nextBorrow nextIndex (by omega) rfl
        refine ⟨out, outBorrow, ?_, ?_, ?_⟩
        · rw [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign_loop,
            loop.eq_def]
          simp only [stepCall]
          exact outCall
        · intro j after
          exact (outUnchanged j after).trans (nextUnchanged j after)
        · rw [nextVal, value_array_succ b ⟨index.val, by change index.val < 160; omega⟩] at outValue
          simp only [pow_succ] at stepValue outValue
          ring_nf at stepValue outValue ⊢
          omega
      · have atEnd : index.val = n.val := by omega
        refine ⟨a, borrow, ?_, ?_, ?_⟩
        · rw [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign_loop,
            loop.eq_def]
          simp only [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign_loop.body,
            if_neg (show ¬ index < n from active)]
        · intro _ _; rfl
        · rw [atEnd]
  exact byRank _ a borrow index inside rfl

end LimbAddSubtract

open LimbAddSubtract LimbProduct

/-- A successful emitted addition includes its last carry, rather than reducing modulo capacity. -/
theorem add_successful (a b out : Words)
    (called : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.add a b = ok (.Ok out)) :
    wordsValue out = wordsValue a + wordsValue b := by
  obtain ⟨la, aCall, aMeaning⟩ := spec_imp_exists (length_spec a)
  obtain ⟨lb, bCall, bMeaning⟩ := spec_imp_exists (length_spec b)
  obtain ⟨n, maxCall, nValue⟩ := max_returns la lb
  have bounded : n.val ≤ 160 := by rw [nValue]; exact max_le aMeaning.1 bMeaning.1
  have aSuffix : ZeroSuffix a n.val := zeroSuffix_mono a aMeaning.2.1 (by rw [nValue]; exact le_max_left _ _)
  have bSuffix : ZeroSuffix b n.val := zeroSuffix_mono b bMeaning.2.1 (by rw [nValue]; exact le_max_right _ _)
  have aFull : value a.val n.val = wordsValue a :=
    (value_of_zeroSuffix a n.val (by change n.val ≤ 160; exact bounded) aSuffix).symm
  have bFull : value b.val n.val = wordsValue b :=
    (value_of_zeroSuffix b n.val (by change n.val ≤ 160; exact bounded) bSuffix).symm
  obtain ⟨sum, carry, loopCall, sumSuffix, loopValue⟩ :=
    add_loop_returns a b (Array.repeat 160#usize 0#u64) n 0#usize false bounded
      (by change 0 ≤ n.val; omega) (zeroSuffix_repeat _ _)
  have sumValue : wordsValue sum + carry.toNat * radix ^ n.val = wordsValue a + wordsValue b := by
    simpa only [show (0#usize : Usize).val = 0 from rfl, Bool.toNat_false, zero_mul,
      value_zero, wordsValue_repeat_zero, add_zero, zero_add, aFull, bFull] using loopValue
  unfold NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.add at called
  simp only [aCall, bCall, maxCall, loopCall, bind_tc_ok, uncurry_apply_pair] at called
  cases carry with
  | false =>
    simp only [Bool.false_eq_true, reduceIte] at called
    have same : sum = out := core.result.Result.Ok.inj (Result.ok.inj called)
    simpa only [same, Bool.toNat_false, zero_mul, add_zero] using sumValue
  | true =>
    simp only [reduceIte] at called
    by_cases full : n = LIMBS
    · simp only [if_pos full] at called
      cases called
    · simp only [if_neg full] at called
      have inside : n.val < 160 := by
        have different : n.val ≠ 160 := by
          intro same
          apply full
          rw [LIMBS, CERTIFICATE_LIMBS]
          exact UScalar.eq_of_val_eq same
        omega
      have updateCall : Array.update sum n 1#u64 = ok (sum.set n 1#u64) := by
        obtain ⟨next, call, same⟩ := spec_imp_exists (Array.update_spec sum n 1#u64 (by simpa using inside))
        simpa only [same] using call
      simp only [updateCall, bind_tc_ok] at called
      have same : sum.set n 1#u64 = out := core.result.Result.Ok.inj (Result.ok.inj called)
      have empty : limb sum ⟨n.val, inside⟩ = 0#u64 := sumSuffix _ le_rfl
      have written := array_set_balance sum n 1#u64 inside
      rw [empty, show (0#u64 : U64).val = 0 from rfl, zero_mul, add_zero,
        show (1#u64 : U64).val = 1 from rfl, one_mul] at written
      rw [← same, written]
      simpa only [Bool.toNat_true, one_mul] using sumValue

/-- The total subtraction call retains the exact discarded borrow at its active width. -/
theorem subtract_assign_with_lengths_spec (a b : Words) (la lb : Usize)
    (aCall : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.length a = ok la)
    (bCall : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.length b = ok lb) :
    NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign a b
      ⦃ out => ZeroSuffix out (max la.val lb.val) ∧ ∃ borrow : Bool,
        wordsValue out + wordsValue b = wordsValue a + borrow.toNat * radix ^ (max la.val lb.val) ⦄ := by
  have aMeaning := length_successful a la aCall
  have bMeaning := length_successful b lb bCall
  obtain ⟨n, maxCall, nValue⟩ := max_returns la lb
  have bounded : n.val ≤ 160 := by rw [nValue]; exact max_le aMeaning.1 bMeaning.1
  have aSuffix : ZeroSuffix a n.val := zeroSuffix_mono a aMeaning.2.1 (by rw [nValue]; exact le_max_left _ _)
  have bSuffix : ZeroSuffix b n.val := zeroSuffix_mono b bMeaning.2.1 (by rw [nValue]; exact le_max_right _ _)
  have bFull : value b.val n.val = wordsValue b :=
    (value_of_zeroSuffix b n.val (by change n.val ≤ 160; exact bounded) bSuffix).symm
  obtain ⟨out, borrow, loopCall, unchanged, loopValue⟩ :=
    subtract_loop_returns a b n 0#usize false bounded (by change 0 ≤ n.val; omega)
  have sourceCall : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign a b = ok out := by
    simp only [NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign,
      aCall, bCall, maxCall, loopCall, bind_tc_ok]
  rw [sourceCall]
  simp only [spec_ok]
  rw [← nValue]
  refine ⟨?_, borrow, ?_⟩
  · intro j after
    exact (unchanged j after).trans (aSuffix j after)
  · simpa only [show (0#usize : Usize).val = 0 from rfl, Bool.toNat_false,
      zero_mul, value_zero, add_zero, bFull] using loopValue

theorem subtract_assign_wrap_spec (a b : Words) :
    NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign a b
      ⦃ out => ∃ la lb : Usize,
        NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.length a = ok la ∧
        NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.length b = ok lb ∧
        max la.val lb.val ≤ 160 ∧ ZeroSuffix out (max la.val lb.val) ∧ ∃ borrow : Bool,
          wordsValue out + wordsValue b = wordsValue a + borrow.toNat * radix ^ (max la.val lb.val) ⦄ := by
  obtain ⟨la, aCall, aMeaning⟩ := spec_imp_exists (length_spec a)
  obtain ⟨lb, bCall, bMeaning⟩ := spec_imp_exists (length_spec b)
  apply spec_mono (subtract_assign_with_lengths_spec a b la lb aCall bCall)
  intro out meaning
  exact ⟨la, lb, aCall, bCall, max_le aMeaning.1 bMeaning.1, meaning⟩

/-- Ordered subtraction is total and denotes the natural-number difference. -/
theorem subtract_assign_spec (a b : Words) (ordered : wordsValue b ≤ wordsValue a) :
    NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign a b
      ⦃ out => wordsValue out = wordsValue a - wordsValue b ⦄ := by
  obtain ⟨la, aCall, aMeaning⟩ := spec_imp_exists (length_spec a)
  obtain ⟨lb, bCall, bMeaning⟩ := spec_imp_exists (length_spec b)
  apply spec_mono (subtract_assign_with_lengths_spec a b la lb aCall bCall)
  rintro out ⟨suffix, borrow, balance⟩
  have bounded : max la.val lb.val ≤ 160 := max_le aMeaning.1 bMeaning.1
  have outputBound : wordsValue out < radix ^ (max la.val lb.val) := by
    rw [value_of_zeroSuffix out (max la.val lb.val) (by change max la.val lb.val ≤ 160; exact bounded) suffix]
    exact prefix_bound out.val (max la.val lb.val)
  cases borrow with
  | false =>
    simp only [Bool.toNat_false, zero_mul, add_zero] at balance
    omega
  | true =>
    simp only [Bool.toNat_true, one_mul] at balance
    omega

theorem subtract_assign_successful (a b out : Words) (ordered : wordsValue b ≤ wordsValue a)
    (called : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign a b = ok out) :
    wordsValue out = wordsValue a - wordsValue b := by
  simpa only [called, spec_ok] using subtract_assign_spec a b ordered

theorem subtract_assign_wrap_successful (a b out : Words)
    (called : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign a b = ok out) :
    ∃ la lb : Usize,
      NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.length a = ok la ∧
      NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.length b = ok lb ∧
      max la.val lb.val ≤ 160 ∧ ZeroSuffix out (max la.val lb.val) ∧ ∃ borrow : Bool,
        wordsValue out + wordsValue b = wordsValue a + borrow.toNat * radix ^ (max la.val lb.val) := by
  simpa only [called, spec_ok] using subtract_assign_wrap_spec a b

/-- Full-width wrap is available only after the actual active-width fact is established. -/
theorem subtract_assign_full_width_spec (a b : Words) (la lb : Usize)
    (aCall : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.length a = ok la)
    (bCall : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.length b = ok lb)
    (full : max la.val lb.val = 160) :
    NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign a b
      ⦃ out => ∃ borrow : Bool, wordsValue out + wordsValue b = wordsValue a + borrow.toNat * radix ^ 160 ⦄ := by
  apply spec_mono (subtract_assign_with_lengths_spec a b la lb aCall bCall)
  rintro out ⟨_, borrow, balance⟩
  exact ⟨borrow, by simpa only [full] using balance⟩

theorem subtract_assign_full_width_successful (a b out : Words) (la lb : Usize)
    (aCall : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.length a = ok la)
    (bCall : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.length b = ok lb)
    (full : max la.val lb.val = 160)
    (called : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign a b = ok out) :
    ∃ borrow : Bool, wordsValue out + wordsValue b = wordsValue a + borrow.toNat * radix ^ 160 := by
  simpa only [called, spec_ok] using subtract_assign_full_width_spec a b la lb aCall bCall full

/-- A genuine short underflow wraps at one active limb and leaves every higher limb zero. -/
theorem subtract_zero_one :
    let zero : Words := Array.repeat 160#usize 0#u64
    let one : Words := zero.set 0#usize 1#u64
    ∃ out : Words,
      NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.subtract_assign zero one = ok out ∧
      wordsValue out = radix - 1 ∧ ZeroSuffix out 1 := by
  intro zero one
  have zeroValue : wordsValue zero = 0 := wordsValue_repeat_zero _
  have oneSuffix : ZeroSuffix one 1 :=
    zeroSuffix_set_below zero 0#usize 1#u64 (zeroSuffix_repeat _ 1) (by decide)
  have oneFirst : limb one (0 : Fin 160) = 1#u64 := rfl
  have oneValue : wordsValue one = 1 := by
    have total := value_of_zeroSuffix one 1 (by decide) oneSuffix
    have splitValue := value_array_succ one (0 : Fin 160)
    have readValue : (limb one (0 : Fin 160)).val = 1 := congrArg (fun x : U64 => x.val) oneFirst
    apply total.trans
    calc
      value one.val 1 = value one.val 0 + (limb one (0 : Fin 160)).val * radix ^ 0 := splitValue
      _ = (limb one (0 : Fin 160)).val := by simp only [value_zero, pow_zero, mul_one, zero_add]
      _ = 1 := readValue
  obtain ⟨la, aCall, aMeaning⟩ := spec_imp_exists (length_spec zero)
  obtain ⟨lb, bCall, bMeaning⟩ := spec_imp_exists (length_spec one)
  have aZero : la = 0#usize := (length_zero_iff aMeaning).mpr zeroValue
  have bSmall : lb.val ≤ 1 := (length_le_one_iff bMeaning).mpr oneSuffix
  have bNonzero : lb ≠ 0#usize := by
    intro empty
    have bad := (length_zero_iff bMeaning).mp empty
    omega
  have bOne : lb = 1#usize := by
    apply UScalar.eq_of_val_eq
    change lb.val = 1
    have nonzero : lb.val ≠ 0 := by
      intro equal
      exact bNonzero (UScalar.eq_of_val_eq equal)
    omega
  have actualZero : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.length zero = ok 0#usize := by
    simpa only [aZero] using aCall
  have actualOne : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.length one = ok 1#usize := by
    simpa only [bOne] using bCall
  obtain ⟨out, call, suffix, borrow, balance⟩ := spec_imp_exists
    (subtract_assign_with_lengths_spec zero one 0#usize 1#usize actualZero actualOne)
  change ZeroSuffix out 1 at suffix
  change wordsValue out + wordsValue one = wordsValue zero + borrow.toNat * radix ^ 1 at balance
  rw [oneValue, zeroValue, zero_add, pow_one] at balance
  refine ⟨out, call, ?_, suffix⟩
  cases borrow with
  | false =>
    change wordsValue out + 1 = 0 at balance
    omega
  | true =>
    change wordsValue out + 1 = radix at balance
    omega

/-- info: 'Navier.Stokes3ViscosityProducerCapture.LimbAddSubtract.add_loop_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LimbAddSubtract.add_loop_returns

/-- info: 'Navier.Stokes3ViscosityProducerCapture.LimbAddSubtract.subtract_loop_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LimbAddSubtract.subtract_loop_returns

/-- info: 'Navier.Stokes3ViscosityProducerCapture.add_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_successful

/-- info: 'Navier.Stokes3ViscosityProducerCapture.subtract_assign_with_lengths_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subtract_assign_with_lengths_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.subtract_assign_wrap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subtract_assign_wrap_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.subtract_assign_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subtract_assign_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.subtract_assign_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subtract_assign_successful

/-- info: 'Navier.Stokes3ViscosityProducerCapture.subtract_assign_wrap_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subtract_assign_wrap_successful

/-- info: 'Navier.Stokes3ViscosityProducerCapture.subtract_assign_full_width_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subtract_assign_full_width_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.subtract_assign_full_width_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subtract_assign_full_width_successful

/-- info: 'Navier.Stokes3ViscosityProducerCapture.subtract_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subtract_zero_one

end Navier.Stokes3ViscosityProducerCapture
