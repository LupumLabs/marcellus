import Navier.UnitSignCapture.Word.Magnitude
import Navier.UnitSignCapture.Word.Product

/-! The kernel word: a sign and 35 limbs, its integer value, the canonical-zero invariant, and the
exact specification of every operation the kernel uses.

`wval w` is `-mag` or `mag` by the sign. `Canonical w` says zero is not negative; every
constant, conversion and operation returns canonical words (`canonical_*`). `word_add` and
`word_mul` return `some` with the exact value when it lies in `WordRange`, `|x| < 2^2240`, and
`none` exactly otherwise (`addW_outcome`, `mulW_outcome`); neither needs canonical inputs. The
order test `word_lt` and the negative test need canonical inputs; equality is equality of
fields, which for canonical words is equality of values (`canonical_eq_iff`).

The pure functions `addW`, `mulW`, `ltW`, `eqW`, `ofU64`, `ofI128` name the results of the
emitted calls, which never fail (`word_add_eq` and the like). -/

namespace Navier.UnitSignCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture

set_option autoImplicit false

/-- The integer a word denotes. -/
def wval (w : kernel.Word) : ℤ := if w.negative then -(mag w.limbs : ℤ) else (mag w.limbs : ℤ)

/-- Zero is never negative. -/
def Canonical (w : kernel.Word) : Prop := w.negative = true → mag w.limbs ≠ 0

/-- The range of a word, `|x| < 2^2240`. -/
def WordRange (x : ℤ) : Prop := |x| < 2 ^ 2240

theorem radix_pow : ((radix ^ 35 : ℕ) : ℤ) = 2 ^ 2240 := by
  rw [radix, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem abs_wval (w : kernel.Word) : |wval w| = mag w.limbs := by
  unfold wval
  split <;> simp

theorem word_range (w : kernel.Word) : WordRange (wval w) := by
  unfold WordRange
  rw [abs_wval, ← radix_pow]
  exact_mod_cast mag_lt w.limbs

theorem wordRange_iff_mag (x : ℤ) : WordRange x ↔ x.natAbs < radix ^ 35 := by
  unfold WordRange
  rw [← radix_pow, Int.abs_eq_natAbs]
  exact_mod_cast Iff.rfl

/-- The result of an exact operation: `none` outside the word range, otherwise a canonical word
holding the exact value. -/
def Outcome (x : ℤ) : Option kernel.Word → Prop
  | none => ¬ WordRange x
  | some w => Canonical w ∧ wval w = x

/-! Constants and conversions. -/

theorem mag_repeat : mag (Array.repeat 35#usize 0#u64) = 0 := value_repeat 35#usize 35

private theorem pair_get (x y : U64) (i : ℕ) :
    (((Array.repeat 35#usize 0#u64).set 0#usize x).set 1#usize y).val[i]! =
      if i = 0 then x else if i = 1 then y else 0#u64 := by
  rw [Array.set_val_eq, Array.set_val_eq, Array.repeat_val]
  by_cases inside : i < 35
  · rw [getElem!_pos _ i (by simp; omega)]
    by_cases one : i = 1
    · subst one
      simp
    · rw [List.getElem_set_ne (by simp; omega) (by simp; omega)]
      by_cases zero : i = 0
      · subst zero
        simp
      · rw [List.getElem_set_ne (by simp; omega) (by simp; omega)]
        simp only [List.getElem_replicate, if_neg zero, if_neg one]
  · rw [getElem!_neg _ i (by simp; omega)]
    rw [if_neg (by omega), if_neg (by omega)]
    rfl

theorem mag_pair (x y : U64) :
    mag (((Array.repeat 35#usize 0#u64).set 0#usize x).set 1#usize y) = x.val + y.val * radix := by
  unfold mag
  rw [value_of_zero_above _ (show 2 ≤ 35 by norm_num) (fun i h1 _ => by
    rw [pair_get, if_neg (by omega), if_neg (by omega)])]
  rw [value_succ, value_succ, value_zero, pair_get, pair_get]
  simp

private theorem single_get (x : U64) (i : ℕ) :
    ((Array.repeat 35#usize 0#u64).set 0#usize x).val[i]! = if i = 0 then x else 0#u64 := by
  rw [Array.set_val_eq, Array.repeat_val]
  by_cases inside : i < 35
  · rw [getElem!_pos _ i (by simp; omega)]
    by_cases zero : i = 0
    · subst zero
      simp
    · rw [List.getElem_set_ne (by simp; omega) (by simp; omega)]
      simp only [List.getElem_replicate, if_neg zero]
  · rw [getElem!_neg _ i (by simp; omega)]
    rw [if_neg (by omega)]
    rfl

theorem mag_single (x : U64) : mag ((Array.repeat 35#usize 0#u64).set 0#usize x) = x.val := by
  unfold mag
  rw [value_of_zero_above _ (show 1 ≤ 35 by norm_num) (fun i h1 _ => by
    rw [single_get, if_neg (by omega)])]
  rw [value_succ, value_zero, single_get]
  simp

theorem wval_ZERO : wval kernel.ZERO = 0 := by
  unfold kernel.ZERO wval
  simp [mag_repeat]

theorem canonical_ZERO : Canonical kernel.ZERO := by
  unfold kernel.ZERO Canonical
  simp

theorem one_limbs : kernel.ONE.limbs = (Array.repeat 35#usize 0#u64).set 0#usize 1#u64 := by
  unfold kernel.ONE
  apply Subtype.ext
  rfl

theorem two_limbs : kernel.TWO.limbs = (Array.repeat 35#usize 0#u64).set 0#usize 2#u64 := by
  unfold kernel.TWO
  apply Subtype.ext
  rfl

theorem wval_ONE : wval kernel.ONE = 1 := by
  have negative : kernel.ONE.negative = false := by unfold kernel.ONE; rfl
  unfold wval
  rw [negative, one_limbs, mag_single]
  rfl

theorem canonical_ONE : Canonical kernel.ONE := by
  have negative : kernel.ONE.negative = false := by unfold kernel.ONE; rfl
  intro h
  rw [negative] at h
  cases h

theorem wval_MINUS_ONE : wval kernel.MINUS_ONE = -1 := by
  unfold kernel.MINUS_ONE wval
  simp only [if_true]
  rw [one_limbs, mag_single]
  rfl

theorem canonical_MINUS_ONE : Canonical kernel.MINUS_ONE := by
  unfold kernel.MINUS_ONE Canonical
  intro _
  rw [one_limbs, mag_single]
  decide

theorem wval_TWO : wval kernel.TWO = 2 := by
  have negative : kernel.TWO.negative = false := by unfold kernel.TWO; rfl
  unfold wval
  rw [negative, two_limbs, mag_single]
  rfl

theorem canonical_TWO : Canonical kernel.TWO := by
  have negative : kernel.TWO.negative = false := by unfold kernel.TWO; rfl
  intro h
  rw [negative] at h
  cases h

/-- The word of a `u64`. -/
def ofU64 (v : U64) : kernel.Word := ⟨false, (Array.repeat 35#usize 0#u64).set 0#usize v⟩

theorem word_from_u64_eq (v : U64) : kernel.word_from_u64 v = ok (ofU64 v) := by
  unfold kernel.word_from_u64
  simp only [write_limb (Array.repeat 35#usize 0#u64) 0#usize v (by simp), bind_tc_ok]
  rfl

theorem wval_ofU64 (v : U64) : wval (ofU64 v) = v.val := by
  unfold wval ofU64
  simp [mag_single]

theorem canonical_ofU64 (v : U64) : Canonical (ofU64 v) := by
  intro h
  cases h

/-- `magnitude_of` returns `|v|`, `2^127` at `i128::MIN`. -/
theorem magnitude_of_spec (v : I128) :
    kernel.magnitude_of v ⦃ m => (m.val : ℤ) = |v.val| ⦄ := by
  unfold kernel.magnitude_of
  have bounds := v.hBounds
  simp only [IScalarTy.I128_numBits_eq] at bounds
  by_cases below : v < 0#i128
  · rw [if_pos below]
    have neg : v.val < 0 := by scalar_tac
    obtain ⟨i, iCall, iVal⟩ := spec_imp_exists
      (I128.sub_spec (x := (-1)#i128) (y := v) (by scalar_tac) (by scalar_tac))
    have iIs : i.val = -1 - v.val := by scalar_tac
    obtain ⟨i1, castCall, castVal⟩ := spec_imp_exists
      (IScalar.hcast_inBounds_spec (tgt_ty := .U128) i (by
        constructor
        · omega
        · rw [iIs]; norm_num [UScalar.max, U128.max, U128.numBits]; omega))
    have i1Is : (i1.val : ℤ) = -1 - v.val := by rw [castVal, iIs]
    simp only [iCall, castCall, bind_tc_ok]
    apply spec_mono (U128.add_spec (x := i1) (y := 1#u128) (by
      norm_num [UScalar.max, U128.max, U128.numBits] at i1Is ⊢; omega))
    intro m mVal
    rw [abs_of_neg neg]
    have : (m.val : ℤ) = i1.val + 1 := by rw [mVal]; push_cast; rfl
    omega
  · rw [if_neg below]
    have nonneg : 0 ≤ v.val := by scalar_tac
    obtain ⟨m, castCall, castVal⟩ := spec_imp_exists
      (IScalar.hcast_inBounds_spec (tgt_ty := .U128) v (by
        constructor
        · exact nonneg
        · norm_num [UScalar.max, U128.max, U128.numBits]; omega))
    simp only [lift] at castCall
    rw [castCall, spec_ok, abs_of_nonneg nonneg, castVal]

/-- `word_from_i128` returns the canonical word of the value, `i128::MIN` included. -/
theorem word_from_i128_spec (v : I128) :
    kernel.word_from_i128 v ⦃ w => Canonical w ∧ wval w = v.val ⦄ := by
  unfold kernel.word_from_i128
  apply spec_bind (magnitude_of_spec v)
  intro magnitude magnitudeVal
  have bounds := v.hBounds
  simp only [IScalarTy.I128_numBits_eq] at bounds
  have small : magnitude.val ≤ 2 ^ 127 := by
    have := abs_le.mpr (show -2 ^ 127 ≤ v.val ∧ v.val ≤ 2 ^ 127 by constructor <;> omega)
    rw [← magnitudeVal] at this
    exact_mod_cast this
  let low := UScalar.cast .U64 magnitude
  have lowVal : low.val = magnitude.val % radix := UScalar.cast_val_eq .U64 magnitude
  obtain ⟨shifted, shiftCall, shiftVal, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec magnitude 64#i32 (by decide) (by decide))
  have shiftIs : shifted.val = magnitude.val / radix := by
    change shifted.val = magnitude.val >>> 64 at shiftVal
    simpa only [Nat.shiftRight_eq_div_pow] using shiftVal
  let high := UScalar.cast .U64 shifted
  have highVal : high.val = magnitude.val / radix := by
    rw [UScalar.cast_val_eq, shiftIs]
    apply Nat.mod_eq_of_lt
    apply (Nat.div_lt_iff_lt_mul (by norm_num [radix])).2
    norm_num [radix] at small ⊢
    omega
  have magIs : mag (((Array.repeat 35#usize 0#u64).set 0#usize low).set 1#usize high) =
      magnitude.val := by
    rw [mag_pair, lowVal, highVal, Nat.mul_comm, Nat.mod_add_div]
  simp only [lift, bind_tc_ok]
  rw [write_limb (Array.repeat 35#usize 0#u64) 0#usize low (by simp), bind_tc_ok, shiftCall,
    bind_tc_ok, write_limb ((Array.repeat 35#usize 0#u64).set 0#usize low) 1#usize high
    (by simp), bind_tc_ok, spec_ok]
  refine ⟨fun h => ?_, ?_⟩
  · have neg : v.val < 0 := by
      have : v < 0#i128 := of_decide_eq_true h
      scalar_tac
    rw [magIs]
    have pos : (0 : ℤ) < magnitude.val := by
      rw [magnitudeVal]
      exact abs_pos.mpr (ne_of_lt neg)
    omega
  · unfold wval
    simp only
    rw [magIs, magnitudeVal]
    by_cases below : v < 0#i128
    · have neg : v.val < 0 := by scalar_tac
      simp [below, abs_of_neg neg]
    · have nonneg : 0 ≤ v.val := by scalar_tac
      simp [below, abs_of_nonneg nonneg]

/-- The word of an `i128`. -/
def ofI128 (v : I128) : kernel.Word :=
  match kernel.word_from_i128 v with
  | ok w => w
  | _ => kernel.ZERO

theorem word_from_i128_eq (v : I128) : kernel.word_from_i128 v = ok (ofI128 v) := by
  obtain ⟨w, call, _⟩ := spec_imp_exists (word_from_i128_spec v)
  simp only [ofI128, call]

theorem wval_ofI128 (v : I128) : wval (ofI128 v) = v.val := by
  obtain ⟨w, call, _, value⟩ := spec_imp_exists (word_from_i128_spec v)
  simp only [ofI128, call]
  exact value

theorem canonical_ofI128 (v : I128) : Canonical (ofI128 v) := by
  obtain ⟨w, call, canonical, _⟩ := spec_imp_exists (word_from_i128_spec v)
  simp only [ofI128, call]
  exact canonical

/-! Signs and the exact operations. -/

theorem wval_of_negative {w : kernel.Word} (h : w.negative = true) :
    wval w = -(mag w.limbs : ℤ) := by
  simp [wval, h]

theorem wval_of_not_negative {w : kernel.Word} (h : w.negative = false) :
    wval w = (mag w.limbs : ℤ) := by
  simp [wval, h]

/-- `signed` keeps the limbs and clears the sign of a zero magnitude. -/
theorem signed_spec (negative : Bool) (limbs : Limbs) :
    kernel.signed negative limbs ⦃ w => w.limbs = limbs ∧ Canonical w ∧
      wval w = if negative then -(mag limbs : ℤ) else (mag limbs : ℤ) ⦄ := by
  unfold kernel.signed
  match negative with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [spec_ok]
    refine ⟨rfl, fun h => absurd h (by simp), ?_⟩
    exact wval_of_not_negative (w := ⟨false, limbs⟩) rfl
  | true =>
    simp only [↓reduceIte]
    apply spec_bind (length_spec limbs)
    intro n meaning
    rw [spec_ok]
    by_cases zero : n = 0#usize
    · have hn : (n != 0#usize) = false := by rw [zero]; rfl
      have magZero : mag limbs = 0 := (length_zero_iff meaning).mp (by rw [zero]; rfl)
      refine ⟨rfl, fun h => absurd h (by rw [hn]; simp), ?_⟩
      rw [wval_of_not_negative (w := ⟨n != 0#usize, limbs⟩) hn]
      show ((mag limbs : ℕ) : ℤ) = -((mag limbs : ℕ) : ℤ)
      rw [magZero]
      rfl
    · have hn : (n != 0#usize) = true := bne_iff_ne.mpr zero
      have nonzero : n.val ≠ 0 := fun z => zero (UScalar.eq_of_val_eq z)
      refine ⟨rfl, fun _ z => nonzero ((length_zero_iff meaning).mpr z), ?_⟩
      rw [wval_of_negative (w := ⟨n != 0#usize, limbs⟩) hn]

/-- `word_add` is exact in range and refuses exactly outside it, for any inputs. -/
theorem word_add_spec (a b : kernel.Word) :
    kernel.word_add a b ⦃ o => Outcome (wval a + wval b) o ⦄ := by
  unfold kernel.word_add
  have ra := mag_lt a.limbs
  have rb := mag_lt b.limbs
  by_cases same : a.negative = b.negative
  · rw [if_pos same]
    apply spec_bind (magnitude_add_spec a.limbs b.limbs)
    intro o post
    cases o with
    | none =>
      simp only [spec_ok, Outcome]
      rw [wordRange_iff_mag]
      cases hneg : a.negative <;> rw [hneg] at same
      · rw [wval_of_not_negative hneg, wval_of_not_negative same.symm]
        omega
      · rw [wval_of_negative hneg, wval_of_negative same.symm]
        omega
    | some sum =>
      simp only
      apply spec_bind (signed_spec a.negative sum)
      intro w ⟨_, canonical, value⟩
      simp only [spec_ok, Outcome]
      refine ⟨canonical, ?_⟩
      rw [value, post]
      cases hneg : a.negative <;> rw [hneg] at same
      · rw [wval_of_not_negative hneg, wval_of_not_negative same.symm, if_neg (by simp)]
        push_cast
        ring
      · rw [wval_of_negative hneg, wval_of_negative same.symm, if_pos rfl]
        push_cast
        ring
  · rw [if_neg same]
    apply spec_bind (magnitude_less_spec a.limbs b.limbs)
    intro less lessIs
    rw [lessIs]
    by_cases smaller : mag a.limbs < mag b.limbs
    · simp only [smaller, decide_true, ↓reduceIte]
      apply spec_bind (magnitude_sub_spec b.limbs a.limbs smaller.le)
      intro d dVal
      apply spec_bind (signed_spec b.negative d)
      intro w ⟨_, canonical, value⟩
      simp only [spec_ok, Outcome]
      refine ⟨canonical, ?_⟩
      rw [value]
      cases hneg : a.negative <;> rw [hneg] at same
      · have hb : b.negative = true := by cases h : b.negative <;> simp_all
        rw [wval_of_not_negative hneg, wval_of_negative hb, hb]
        simp only [if_true]
        push_cast [← dVal]
        ring
      · have hb : b.negative = false := by cases h : b.negative <;> simp_all
        rw [wval_of_negative hneg, wval_of_not_negative hb, hb]
        simp only [Bool.false_eq_true, if_false]
        push_cast [← dVal]
        ring
    · simp only [smaller, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply spec_bind (magnitude_sub_spec a.limbs b.limbs (by omega))
      intro d dVal
      apply spec_bind (signed_spec a.negative d)
      intro w ⟨_, canonical, value⟩
      simp only [spec_ok, Outcome]
      refine ⟨canonical, ?_⟩
      rw [value]
      cases hneg : a.negative <;> rw [hneg] at same
      · have hb : b.negative = true := by cases h : b.negative <;> simp_all
        rw [wval_of_not_negative hneg, wval_of_negative hb]
        simp only [Bool.false_eq_true, if_false]
        push_cast [← dVal]
        ring
      · have hb : b.negative = false := by cases h : b.negative <;> simp_all
        rw [wval_of_negative hneg, wval_of_not_negative hb]
        simp only [if_true]
        push_cast [← dVal]
        ring

/-- `word_mul` is exact in range and refuses exactly outside it, for any inputs. -/
theorem word_mul_spec (a b : kernel.Word) :
    kernel.word_mul a b ⦃ o => Outcome (wval a * wval b) o ⦄ := by
  unfold kernel.word_mul
  have absProduct : |wval a * wval b| = ((mag a.limbs * mag b.limbs : ℕ) : ℤ) := by
    rw [abs_mul, abs_wval, abs_wval]
    push_cast
    rfl
  apply spec_bind (magnitude_mul_spec a.limbs b.limbs)
  intro o post
  cases o with
  | none =>
    simp only [spec_ok, Outcome, WordRange]
    rw [absProduct, ← radix_pow, not_lt]
    exact_mod_cast post
  | some product =>
    simp only
    apply spec_bind (signed_spec (a.negative != b.negative) product)
    intro w ⟨_, canonical, value⟩
    simp only [spec_ok, Outcome]
    refine ⟨canonical, ?_⟩
    rw [value, post]
    unfold wval
    cases a.negative <;> cases b.negative <;> simp

/-- The result of `word_add`. -/
def addW (a b : kernel.Word) : Option kernel.Word :=
  match kernel.word_add a b with
  | ok o => o
  | _ => none

/-- The result of `word_mul`. -/
def mulW (a b : kernel.Word) : Option kernel.Word :=
  match kernel.word_mul a b with
  | ok o => o
  | _ => none

theorem word_add_eq (a b : kernel.Word) : kernel.word_add a b = ok (addW a b) := by
  obtain ⟨o, call, _⟩ := spec_imp_exists (word_add_spec a b)
  simp only [addW, call]

theorem word_mul_eq (a b : kernel.Word) : kernel.word_mul a b = ok (mulW a b) := by
  obtain ⟨o, call, _⟩ := spec_imp_exists (word_mul_spec a b)
  simp only [mulW, call]

theorem addW_outcome (a b : kernel.Word) : Outcome (wval a + wval b) (addW a b) := by
  obtain ⟨o, call, post⟩ := spec_imp_exists (word_add_spec a b)
  simp only [addW, call]
  exact post

theorem mulW_outcome (a b : kernel.Word) : Outcome (wval a * wval b) (mulW a b) := by
  obtain ⟨o, call, post⟩ := spec_imp_exists (word_mul_spec a b)
  simp only [mulW, call]
  exact post

theorem add_some {x y z : kernel.Word} (called : addW x y = some z) :
    wval z = wval x + wval y := by
  have := addW_outcome x y
  rw [called] at this
  exact this.2

theorem mul_some {x y z : kernel.Word} (called : mulW x y = some z) :
    wval z = wval x * wval y := by
  have := mulW_outcome x y
  rw [called] at this
  exact this.2

theorem add_canonical {x y z : kernel.Word} (called : addW x y = some z) : Canonical z := by
  have := addW_outcome x y
  rw [called] at this
  exact this.1

theorem mul_canonical {x y z : kernel.Word} (called : mulW x y = some z) : Canonical z := by
  have := mulW_outcome x y
  rw [called] at this
  exact this.1

theorem add_none {x y : kernel.Word} (called : addW x y = none) :
    ¬ WordRange (wval x + wval y) := by
  have := addW_outcome x y
  rw [called] at this
  exact this

theorem mul_none {x y : kernel.Word} (called : mulW x y = none) :
    ¬ WordRange (wval x * wval y) := by
  have := mulW_outcome x y
  rw [called] at this
  exact this

theorem add_fits {x y z : kernel.Word} (called : addW x y = some z) :
    WordRange (wval x + wval y) := by
  rw [← add_some called]
  exact word_range z

theorem mul_fits {x y z : kernel.Word} (called : mulW x y = some z) :
    WordRange (wval x * wval y) := by
  rw [← mul_some called]
  exact word_range z

/-! Sign tests and comparisons. -/

theorem wval_eq_zero_iff (w : kernel.Word) : wval w = 0 ↔ mag w.limbs = 0 := by
  unfold wval
  split <;> omega

theorem word_is_zero_eq (w : kernel.Word) : kernel.word_is_zero w = ok (decide (wval w = 0)) := by
  unfold kernel.word_is_zero
  obtain ⟨n, call, meaning⟩ := spec_imp_exists (length_spec w.limbs)
  rw [call, bind_tc_ok]
  congr 1
  apply decide_eq_decide.mpr
  rw [wval_eq_zero_iff, ← length_zero_iff meaning]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact UScalar.eq_of_val_eq h

theorem word_is_positive_eq (w : kernel.Word) :
    kernel.word_is_positive w = ok (decide (0 < wval w)) := by
  unfold kernel.word_is_positive
  cases hneg : w.negative with
  | true =>
    simp only [↓reduceIte]
    congr 1
    rw [wval_of_negative hneg]
    simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, word_is_zero_eq, bind_tc_ok]
    congr 1
    rw [wval_of_not_negative hneg]
    by_cases zero : mag w.limbs = 0
    · simp [zero]
    · simp [zero, Nat.pos_of_ne_zero zero]

theorem word_is_negative_eq (w : kernel.Word) : kernel.word_is_negative w = ok w.negative := rfl

theorem negative_iff {w : kernel.Word} (canonical : Canonical w) :
    w.negative = true ↔ wval w < 0 := by
  constructor
  · intro h
    rw [wval_of_negative h]
    have := canonical h
    omega
  · intro h
    cases hneg : w.negative
    · rw [wval_of_not_negative hneg] at h
      omega
    · rfl

theorem nonneg_of_not_negative {w : kernel.Word} (h : w.negative = false) : 0 ≤ wval w := by
  rw [wval_of_not_negative h]
  positivity

/-- Canonical words are equal exactly when their values are. -/
theorem canonical_eq_iff {a b : kernel.Word} (ca : Canonical a) (cb : Canonical b) :
    a = b ↔ wval a = wval b := by
  constructor
  · intro h; rw [h]
  · intro h
    have magEq : mag a.limbs = mag b.limbs := by
      have := congrArg abs h
      rw [abs_wval, abs_wval] at this
      exact_mod_cast this
    have limbsEq := mag_injective magEq
    have signEq : a.negative = b.negative := by
      by_cases zero : mag a.limbs = 0
      · have za : a.negative = false := by
          cases hn : a.negative
          · rfl
          · exact absurd zero (ca hn)
        have zb : b.negative = false := by
          cases hn : b.negative
          · rfl
          · exact absurd (magEq ▸ zero) (cb hn)
        rw [za, zb]
      · have va := negative_iff ca
        have vb := negative_iff cb
        rw [h] at va
        cases hna : a.negative <;> cases hnb : b.negative
        · rfl
        · rw [hna] at va
          rw [hnb] at vb
          exact absurd (va.mpr (vb.mp rfl)) (by simp)
        · rw [hna] at va
          rw [hnb] at vb
          exact absurd (vb.mpr (va.mp rfl)) (by simp)
        · rfl
    cases a
    cases b
    simp only at limbsEq signEq
    rw [limbsEq, signEq]

/-- The result of `word_eq`. -/
def eqW (a b : kernel.Word) : Bool :=
  match kernel.word_eq a b with
  | ok r => r
  | _ => false

theorem word_eq_spec (a b : kernel.Word) : kernel.word_eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold kernel.word_eq
  by_cases same : a.negative = b.negative
  · rw [if_pos same]
    apply spec_mono (magnitude_eq_spec a.limbs b.limbs)
    intro r post
    rw [post]
    constructor
    · intro h
      cases a
      cases b
      simp only at h same
      rw [h, same]
    · intro h
      rw [h]
  · rw [if_neg same]
    simp only [spec_ok]
    constructor
    · intro h; cases h
    · intro h; rw [h] at same; exact absurd rfl same

theorem word_eq_eq (a b : kernel.Word) : kernel.word_eq a b = ok (eqW a b) := by
  obtain ⟨r, call, _⟩ := spec_imp_exists (word_eq_spec a b)
  simp only [eqW, call]

theorem eqW_iff (a b : kernel.Word) : eqW a b = true ↔ a = b := by
  obtain ⟨r, call, post⟩ := spec_imp_exists (word_eq_spec a b)
  simp only [eqW, call]
  exact post

theorem eq_of_eqW {a b : kernel.Word} (h : eqW a b = true) : wval a = wval b := by
  rw [(eqW_iff a b).mp h]

theorem eqW_of_val {a b : kernel.Word} (ca : Canonical a) (cb : Canonical b)
    (h : wval a = wval b) : eqW a b = true :=
  (eqW_iff a b).mpr ((canonical_eq_iff ca cb).mpr h)

/-- The result of `word_lt`. -/
def ltW (a b : kernel.Word) : Bool :=
  match kernel.word_lt a b with
  | ok r => r
  | _ => false

theorem word_lt_spec (a b : kernel.Word) (ca : Canonical a) (cb : Canonical b) :
    kernel.word_lt a b ⦃ r => r = decide (wval a < wval b) ⦄ := by
  unfold kernel.word_lt
  by_cases differ : a.negative != b.negative
  · rw [if_pos differ]
    simp only [spec_ok]
    cases hna : a.negative <;> cases hnb : b.negative <;> simp_all
    · rw [wval_of_not_negative hna, wval_of_negative hnb]
      have := cb hnb
      omega
    · rw [wval_of_negative hna, wval_of_not_negative hnb]
      have := ca hna
      omega
  · rw [if_neg differ]
    cases hna : a.negative with
    | true =>
      have hnb : b.negative = true := by cases h : b.negative <;> simp_all
      simp only [↓reduceIte]
      apply spec_mono (magnitude_less_spec b.limbs a.limbs)
      intro r post
      rw [post, wval_of_negative hna, wval_of_negative hnb]
      apply decide_eq_decide.mpr
      omega
    | false =>
      have hnb : b.negative = false := by cases h : b.negative <;> simp_all
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply spec_mono (magnitude_less_spec a.limbs b.limbs)
      intro r post
      rw [post, wval_of_not_negative hna, wval_of_not_negative hnb]
      apply decide_eq_decide.mpr
      omega

theorem word_lt_ok (a b : kernel.Word) : ∃ r, kernel.word_lt a b = ok r := by
  unfold kernel.word_lt
  by_cases differ : a.negative != b.negative
  · exact ⟨_, if_pos differ⟩
  · rw [if_neg differ]
    cases hna : a.negative
    · obtain ⟨r, call, _⟩ := spec_imp_exists (magnitude_less_spec a.limbs b.limbs)
      exact ⟨r, by simp only [Bool.false_eq_true, ↓reduceIte, call]⟩
    · obtain ⟨r, call, _⟩ := spec_imp_exists (magnitude_less_spec b.limbs a.limbs)
      exact ⟨r, by simp only [↓reduceIte, call]⟩

theorem word_lt_eq (a b : kernel.Word) : kernel.word_lt a b = ok (ltW a b) := by
  obtain ⟨r, call⟩ := word_lt_ok a b
  simp only [ltW, call]

theorem ltW_iff {a b : kernel.Word} (ca : Canonical a) (cb : Canonical b) :
    ltW a b = true ↔ wval a < wval b := by
  obtain ⟨r, call, post⟩ := spec_imp_exists (word_lt_spec a b ca cb)
  have : ltW a b = r := by
    have := word_lt_eq a b
    rw [call] at this
    exact (Result.ok.inj this).symm
  rw [this, post]
  simp

end Navier.UnitSignCapture

/-- info: 'Navier.UnitSignCapture.magnitude_less_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.magnitude_less_spec

/-- info: 'Navier.UnitSignCapture.magnitude_eq_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.magnitude_eq_spec

/-- info: 'Navier.UnitSignCapture.magnitude_add_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.magnitude_add_spec

/-- info: 'Navier.UnitSignCapture.magnitude_sub_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.magnitude_sub_spec

/-- info: 'Navier.UnitSignCapture.magnitude_mul_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.magnitude_mul_spec

/-- info: 'Navier.UnitSignCapture.word_from_i128_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.word_from_i128_spec

/-- info: 'Navier.UnitSignCapture.word_from_u64_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.word_from_u64_eq

/-- info: 'Navier.UnitSignCapture.signed_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.signed_spec

/-- info: 'Navier.UnitSignCapture.word_add_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.word_add_spec

/-- info: 'Navier.UnitSignCapture.word_mul_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.word_mul_spec

/-- info: 'Navier.UnitSignCapture.word_is_zero_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.word_is_zero_eq

/-- info: 'Navier.UnitSignCapture.word_is_positive_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.word_is_positive_eq

/-- info: 'Navier.UnitSignCapture.negative_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.negative_iff

/-- info: 'Navier.UnitSignCapture.canonical_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.canonical_eq_iff

/-- info: 'Navier.UnitSignCapture.word_eq_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.word_eq_spec

/-- info: 'Navier.UnitSignCapture.word_lt_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.word_lt_spec
