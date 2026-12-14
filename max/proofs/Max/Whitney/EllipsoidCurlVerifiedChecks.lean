import Max.Whitney.EllipsoidCurlArithmetic
import Max.Whitney.EllipsoidCurlReceiptSoundness

/-! Proof-bearing successful evaluations of the extracted bounded rational checks. -/

namespace Max.EllipsoidCurlVerifiedChecks

open Aeneas Aeneas.Std Result ControlFlow
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open EllipsoidCurlWordReplay EllipsoidCurlArithmetic

set_option autoImplicit false

/-- The Euclidean loop uses the same extracted body at each step. The
decreasing absolute remainder supplies a kernel-reducible recursion. -/
private def gcdSteps : Nat → I128 → I128 → Result I128
  | 0, _, _ => .div
  | fuel + 1, a, b => do
    let flow ← gcd_loop.body a b
    match flow with
    | .done result => ok result
    | .cont (a', b') => gcdSteps fuel a' b'

private theorem gcdSteps_eq (fuel : Nat) (a b : I128) (bound : b.val.natAbs < fuel) :
    gcdSteps fuel a b = gcd_loop a b := by
  induction fuel generalizing a b with
  | zero => omega
  | succ n ih =>
    change _ = loop _ (a, b)
    rw [loop.eq_1]
    by_cases zero : b = 0#i128
    · simp [gcdSteps, gcd_loop.body, zero]
    · have nonzero : b.val ≠ 0 := fun h => zero (IScalar.eq_of_val_eq h)
      obtain ⟨r, run, val⟩ := WP.spec_imp_exists (I128.rem_spec a nonzero)
      have step : gcd_loop.body a b = ok (.cont (b, r)) := by
        simp [gcd_loop.body, zero, run]
      have decr : r.val.natAbs < b.val.natAbs := by
        rw [val, Int.natAbs_tmod]
        exact Nat.mod_lt _ (Int.natAbs_pos.mpr nonzero)
      simp only [gcdSteps, step, bind_tc_ok]
      exact ih b r (by omega)

theorem gcd_replay (a b : I128) :
    MaxEllipsoidCurlSource.ellipsoid_curl.kernel.gcd a b = gcdSteps (b.val.natAbs + 1) a b :=
  (gcdSteps_eq _ _ _ (by omega)).symm

/-- Expose the fixed I128 minimum in the captured division overflow guard. -/
private def div128 (x y : I128) : Result I128 :=
  if y.val != 0 then
    if ¬ (x.val = -(2^127 : Int) && y.val = -1) then ok ⟨BitVec.sdiv x.bv y.bv⟩
    else .fail .integerOverflow
  else .fail .divisionByZero

theorem div_replay (x y : I128) : x / y = div128 x y := by
  change IScalar.div x y = _
  simp only [IScalar.div, div128, IScalar.min]
  rfl

private theorem bind_success {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ok a => exact ⟨a, rfl, run⟩
  | fail e => simp at run
  | div => simp at run

theorem same_word_sound {x y : Rational} (run : x.same y = ok true) : x = y := by
  by_cases hn : x.numerator = y.numerator
  · have hd : x.denominator = y.denominator := by simpa [Rational.same, hn] using run
    cases x
    cases y
    simp_all
  · simp [Rational.same, hn] at run

theorem same_sound {x y : Rational} (run : x.same y = ok true) : value x = value y :=
  congrArg value (same_word_sound run)

theorem at_most_sound {x y : Rational} (hx : Valid x) (hy : Valid y)
    (run : x.at_most y = ok (some true)) : value x ≤ value y := by
  unfold Rational.at_most at run
  obtain ⟨o, cmp, final⟩ := bind_success run
  cases o with
  | none => cases final
  | some ord =>
    have h := compare_sound hx hy cmp
    cases ord with
    | lt => exact le_of_lt h
    | eq => exact le_of_eq h
    | gt => cases final

theorem upper_matches_sound {x e f : Rational} (hx : Valid x) (he : Valid e)
    (run : x.upper_matches e f = ok (some true)) : value x - value e = value f := by
  unfold Rational.upper_matches at run
  obtain ⟨o, hsub, rest⟩ := bind_success run
  cases o with
  | none => cases rest
  | some difference =>
    obtain ⟨b, eq, final⟩ := bind_success rest
    cases final
    exact (sub_sound hx he hsub).2.symm.trans (same_sound eq)

private theorem less_sound {x y : Rational} (hx : Valid x) (hy : Valid y)
    (run : strict_less x y = ok (some true)) : value x < value y := by
  unfold strict_less at run
  obtain ⟨o, cmp, final⟩ := bind_success run
  cases o with
  | none => cases final
  | some ord =>
    have h := compare_sound hx hy cmp
    cases ord with
    | lt => exact h
    | eq => cases final
    | gt => cases final

theorem strict_point_sound {x t : Rational} (ht : Valid t)
    (run : x.strict_point t = ok (some true)) : value t < value x ^ 2 := by
  unfold Rational.strict_point at run
  obtain ⟨_ | sq, hsq, final⟩ := bind_success run
  · cases final
  obtain ⟨hs, val⟩ := mul_sound hsq
  simpa only [pow_two, ← val] using less_sound ht hs final

private theorem zero_value {x : Rational} (h : x.numerator = 0#i128) : value x = 0 := by
  simp [value, h]

theorem strict_support_sound {s v t : Rational} (hv : Valid v) (ht : Valid t)
    (run : s.strict_support v t = ok (some true)) :
    let gap := value s ^ 2 - value v - value t
    0 < gap ∧ 4 * value v * value t < gap ^ 2 := by
  unfold Rational.strict_support at run
  obtain ⟨_ | square, hs, tail⟩ := bind_success run
  · cases tail
  obtain ⟨_ | remainder, hr, tail⟩ := bind_success tail
  · cases tail
  obtain ⟨_ | gap, hg, tail⟩ := bind_success tail
  · cases tail
  obtain ⟨vs, squareValue⟩ := mul_sound hs
  obtain ⟨vr, remainderValue⟩ := sub_sound vs hv hr
  obtain ⟨vg, gapValue⟩ := sub_sound vr ht hg
  rw [remainderValue, squareValue, ← pow_two] at gapValue
  change 0 < _ ∧ _ < _
  rw [← gapValue]
  by_cases gz : gap.numerator = 0#i128
  · simp [Rational.is_zero, gz] at tail
  by_cases gn : gap.numerator < 0#i128
  · simp [Rational.is_zero, Rational.is_negative, gz, gn] at tail
  have posNum : 0 < gap.numerator.val := by
    have hne : gap.numerator.val ≠ 0 := fun h => gz (IScalar.eq_of_val_eq h)
    have hle : 0 ≤ gap.numerator.val := le_of_not_gt gn
    omega
  have posGap : 0 < value gap := div_pos (by exact_mod_cast posNum)
    (by exact_mod_cast (show 0 < gap.denominator.val from vg))
  refine ⟨posGap, ?_⟩
  by_cases vz : v.numerator = 0#i128
  · simpa only [zero_value vz, mul_zero, zero_mul] using pow_pos posGap 2
  by_cases tz : t.numerator = 0#i128
  · simpa only [zero_value tz, mul_zero] using pow_pos posGap 2
  simp only [Rational.is_zero, Rational.is_negative, gz, gn, vz, tz, decide_false,
    Bool.false_eq_true, bind_tc_ok, if_false] at tail
  obtain ⟨_ | gapSq, hgs, tail⟩ := bind_success tail
  · cases tail
  obtain ⟨_ | prod, hp, tail⟩ := bind_success tail
  · cases tail
  obtain ⟨_ | limit, hl, final⟩ := bind_success tail
  · cases final
  obtain ⟨vgs, gsVal⟩ := mul_sound hgs
  obtain ⟨_, pVal⟩ := mul_sound hp
  obtain ⟨vl, lVal⟩ := mul_sound hl
  have less := less_sound vl vgs final
  have four : value ⟨4#i128, 1#i128⟩ = 4 := by decide +kernel
  rw [lVal, four, pVal, gsVal, ← pow_two, ← mul_assoc] at less
  exact less

/-- Exact rational interpretation of one successful Rust word. -/
structure Exact (q : ℚ) where
  word : Rational
  valid : Valid word
  exact : value word = q

namespace Exact

variable {a b c : ℚ}

def zero : Exact 0 := ⟨⟨0#i128, 1#i128⟩, by unfold Valid; decide +kernel, by decide +kernel⟩
def one : Exact 1 := ⟨⟨1#i128, 1#i128⟩, by unfold Valid; decide +kernel, by decide +kernel⟩

/-- Change the rational index after an algebraic identification. -/
def reindex {a b : ℚ} (x : Exact a) (h : a = b) : Exact b :=
  ⟨x.word, x.valid, x.exact.trans h⟩

private def arithmetic {a : ℚ} {op : Result (Option Rational)} (run : { v // v = op })
    (sound : ∀ out, op = ok (some out) → Valid out ∧ value out = a) : Option (Exact a) :=
  match h : run.val with
  | .ok (some out) =>
    let spec := sound out (run.property.symm.trans h)
    some ⟨out, spec.1, spec.2⟩
  | _ => none

-- Return the reducible execution together with its equality to the captured function.
local macro "captured_run " unfoldBody:tactic : tactic =>
  `(tactic| (refine' ⟨_, Eq.symm ?_⟩; swap; $unfoldBody; rfl))

def addRun (x y : Rational) : { v // v = x.add y } := by
  captured_run simp only [Rational.add, Rational.align, finish, Rational.reduce, gcd_replay, reduce_words, div_replay]

def add (x : Exact a) (y : Exact b) : Option (Exact (a + b)) :=
  arithmetic (addRun x.word y.word) fun _ run => by
    simpa only [x.exact, y.exact] using add_sound x.valid y.valid run

def subRun (x y : Rational) : { v // v = x.sub y } := by
  captured_run simp only [Rational.sub, Rational.align, finish, Rational.reduce, gcd_replay, reduce_words, div_replay]

def sub (x : Exact a) (y : Exact b) : Option (Exact (a - b)) :=
  arithmetic (subRun x.word y.word) fun _ run => by
    simpa only [x.exact, y.exact] using sub_sound x.valid y.valid run

def mulRun (x y : Rational) : { v // v = x.mul y } := by
  captured_run simp only [Rational.mul, finish, Rational.reduce, gcd_replay, reduce_words, div_replay]

def mul (x : Exact a) (y : Exact b) : Option (Exact (a * b)) :=
  arithmetic (mulRun x.word y.word) fun _ run => by
    simpa only [x.exact, y.exact] using mul_sound run

theorem from_word_sound {n : I64} {d : U64} {out : Rational} (hd : 0 < d.val)
    (run : Rational.from_word n d = ok out) : Valid out ∧ value out = (n.val : ℚ) / d.val := by
  have pos : d ≠ 0#u64 := fun h => by simp [h] at hd
  simp [Rational.from_word, massert, pos, lift] at run
  have den : (UScalar.hcast .I128 d).val = (d.val : Int) := by
    apply (UScalar.hcast_inBounds_spec .I128 d ?_ : _)
    have small : d.val < 2^64 := d.bv.isLt
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  obtain ⟨valid, exact⟩ := reduce_sound (by simpa [Valid, den] using hd) run
  exact ⟨valid, by simpa [value, den, IScalar.val_mod_pow_greater_numBits .I128 n (by decide)] using exact⟩

private def fromWord (n : I64) (d : U64) (hd : 0 < d.val) : Option (Exact ((n.val : ℚ) / d.val)) :=
  let run : {v // v = Rational.from_word n d} := by
    captured_run simp only [Rational.from_word, Rational.reduce, gcd_replay, reduce_words, div_replay]
  match h : run.val with
  | .ok out => let spec := from_word_sound hd (run.property.symm.trans h); some ⟨out, spec.1, spec.2⟩
  | _ => none

/-- Both wire components pass their Rust bounds before the captured constructor runs. -/
def decode (raw : Int × Int) : Option (Exact ((raw.1 : ℚ) / (raw.2 : ℚ))) :=
  if hn : IScalar.cMin .I64 ≤ raw.1 ∧ raw.1 ≤ IScalar.cMax .I64 then
    if hd : 0 < raw.2 ∧ raw.2 ≤ (UScalar.cMax .U64 : Int) then
      let n := I64.ofInt raw.1 hn
      let d := U64.ofNat raw.2.toNat (by omega)
      (fromWord n d (by simp [d]; omega)).map fun x => x.reindex (by simp [n, d]; rw [← Int.cast_natCast, Int.toNat_of_nonneg hd.1.le])
    else none
  else none

/-- A squared budget has a u32 numerator and a positive u32 denominator. -/
def decodeBudget (raw : Int × Int) : Option (Exact ((raw.1 : ℚ) / (raw.2 : ℚ))) :=
  if 0 ≤ raw.1 ∧ raw.1 ≤ (UScalar.cMax .U32 : Int) ∧ raw.2 ≤ (UScalar.cMax .U32 : Int)
  then decode raw else none

/-- Evaluate a finite row in increasing index order. -/
def sum : {n : Nat} → {f : Fin n → ℚ} →
    (∀ i, Option (Exact (f i))) → Option (Exact (∑ i, f i))
  | 0, _, _ => some (zero.reindex (by simp))
  | n + 1, f, term => do
    let before ← sum (f := fun i => f i.castSucc) (fun i => term i.castSucc)
    let last ← term (Fin.last n)
    return (← before.add last).reindex (Fin.sum_univ_castSucc f).symm

private def atMostRun (x y : Rational) : {v // v = x.at_most y} := by
  captured_run simp only [Rational.at_most, Rational.compare, Rational.align, gcd_replay, div_replay]

private def upperRun (x e f : Rational) : {v // v = x.upper_matches e f} := by
  captured_run simp only [Rational.upper_matches, Rational.sub, Rational.align, finish, Rational.reduce,
    gcd_replay, reduce_words, div_replay]

private def accept {p : Prop} {op : Result (Option Bool)} (run : {v // v = op})
    (sound : op = ok (some true) → p) : Option (PLift p) :=
  match h : run.val with
  | .ok (some true) => some ⟨sound (run.property.symm.trans h)⟩
  | _ => none

def same (x : Exact a) (y : Exact b) : Option (PLift (a = b)) :=
  match h : x.word.same y.word with
  | .ok true => some ⟨x.exact.symm.trans ((same_sound h).trans y.exact)⟩
  | _ => none

theorem word_eq_of_same (x : Exact a) (y : Exact b) (accepted : (x.same y).isSome) :
    x.word = y.word := by
  unfold same at accepted
  split at accepted
  · exact same_word_sound ‹x.word.same y.word = ok true›
  · cases accepted

theorem eq_of_word {x y : Exact a} (words : x.word = y.word) : x = y := by
  cases x
  cases y
  cases words
  rfl

def atMost (x : Exact a) (y : Exact b) : Option (PLift (a ≤ b)) :=
  accept (atMostRun x.word y.word) fun h => by
    simpa only [x.exact, y.exact] using at_most_sound x.valid y.valid h

def atMostResult (x : Exact a) (y : Exact b) : Result (Option Bool) :=
  (atMostRun x.word y.word).val

theorem atMostResult_eq (x : Exact a) (y : Exact b) :
    x.atMostResult y = x.word.at_most y.word :=
  (atMostRun x.word y.word).property

def upperMatches (x : Exact a) (e : Exact b) (f : Exact c) : Option (PLift (a - b = c)) :=
  accept (upperRun x.word e.word f.word) fun h => by
    simpa only [x.exact, e.exact, f.exact] using upper_matches_sound x.valid e.valid h

private theorem mul_replay (x y : Rational) : x.mul y = (mulRun x y).val := (mulRun x y).property.symm
private theorem sub_replay (x y : Rational) : x.sub y = (subRun x y).val := (subRun x y).property.symm

private def pointRun (x y : Rational) : {v // v = x.strict_point y} := by
  captured_run simp only [Rational.strict_point, mul_replay, strict_less, Rational.compare, Rational.align,
    gcd_replay, div_replay]

/-- Retain rejection, checked refusal, and interpreter failure as distinct results. -/
def strictPointResult (x : Exact a) (y : Exact b) : Result (Option Bool) :=
  (pointRun x.word y.word).val

theorem strictPointResult_eq (x : Exact a) (y : Exact b) :
    x.strictPointResult y = x.word.strict_point y.word :=
  (pointRun x.word y.word).property

def strictPoint (x : Exact a) (y : Exact b) : Option (PLift (b < a ^ 2)) :=
  accept (pointRun x.word y.word) fun h => by
    simpa only [x.exact, y.exact] using strict_point_sound y.valid h

private def supportRun (s v t : Rational) : {r // r = s.strict_support v t} := by
  captured_run simp only [Rational.strict_support, mul_replay, sub_replay, strict_less, Rational.compare,
    Rational.align, gcd_replay, div_replay]

def strictSupport (s : Exact a) (v : Exact b) (t : Exact c) :
    Option (PLift (0 < a ^ 2 - b - c ∧ 4 * b * c < (a ^ 2 - b - c) ^ 2)) :=
  accept (supportRun s.word v.word t.word) fun h => by
    simpa only [s.exact, v.exact, t.exact] using strict_support_sound v.valid t.valid h

end Exact

/-- Combine the successful per-index checks into a proof over the whole finite row. -/
def checkAll : {n : ℕ} → {p : Fin n → Prop} →
    (∀ i, Option (PLift (p i))) → Option (PLift (∀ i, p i))
  | 0, _, _ => some ⟨fun i => i.elim0⟩
  | n + 1, p, check => do
    let before ← checkAll (p := fun i => p i.castSucc) (fun i => check i.castSucc)
    let last ← check (Fin.last n)
    return ⟨Fin.lastCases last.down before.down⟩

open EllipsoidCurlReceiptSoundness

def checkColumns {n : ℕ} {p : Homogeneous n → Prop}
    (f : ∀ i, Option (PLift (p i))) : Option (PLift (∀ i, p i)) := do
  let all ← checkAll (p := fun i => p ((columnIndex n).symm i)) (fun i => f _)
  return ⟨fun i => by simpa only [Equiv.symm_apply_apply] using all.down (columnIndex n i)⟩

/-- Nonintegral operands force both denominator alignment and reduction. -/
theorem fractional_sum_execution : (do
    let a ← Exact.decode (-11, 10)
    let b ← Exact.decode (3, 5)
    let q ← a.add b
    let expected ← Exact.decode (-2, 4)
    q.same expected).isSome = true := by decide +kernel

private def supportAccepts (center variance threshold : Int × Int) : Bool :=
  (do
    let s ← Exact.decode center
    let v ← Exact.decode variance
    let t ← Exact.decode threshold
    s.strictSupport v t).isSome

/-- The captured strict support predicate accepts a negative signed center
with margin, rejects tangency, and handles zero variance. -/
theorem strict_support_execution :
    supportAccepts (-2, 1) (1, 4) (1, 4) = true ∧
    supportAccepts (2, 1) (1, 1) (1, 1) = false ∧
    supportAccepts (2, 1) (0, 1) (3, 1) = true := by decide +kernel

/-- Both wire profiles reject out-of-range components before normalization. -/
theorem wire_profile_execution :
    (do let q ← Exact.decode (-(2^63), 2^63); q.same (← Exact.decode (-1, 1))).isSome ∧
    (Exact.decode (1, 2^64 - 1)).isSome ∧
    (Exact.decode (2^63, 1)).isNone ∧ (Exact.decode (-(2^63) - 1, 1)).isNone ∧
    (Exact.decode (0, 2^64)).isNone ∧ (Exact.decode (1, 0)).isNone ∧
    ((Exact.decodeBudget (2^32 - 1, 2^32 - 1)).bind (fun q => q.same Exact.one)).isSome ∧
    (Exact.decodeBudget (-1, 1)).isNone ∧ (Exact.decodeBudget (2^32, 1)).isNone ∧
    (Exact.decodeBudget (0, 0)).isNone ∧ (Exact.decodeBudget (1, 2^32)).isNone := by decide +kernel

end Max.EllipsoidCurlVerifiedChecks

/-- info: 'Max.EllipsoidCurlVerifiedChecks.same_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlVerifiedChecks.same_sound

/-- info: 'Max.EllipsoidCurlVerifiedChecks.at_most_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlVerifiedChecks.at_most_sound

/-- info: 'Max.EllipsoidCurlVerifiedChecks.upper_matches_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlVerifiedChecks.upper_matches_sound

/-- info: 'Max.EllipsoidCurlVerifiedChecks.strict_point_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlVerifiedChecks.strict_point_sound

/-- info: 'Max.EllipsoidCurlVerifiedChecks.strict_support_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlVerifiedChecks.strict_support_sound

/-- info: 'Max.EllipsoidCurlVerifiedChecks.fractional_sum_execution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlVerifiedChecks.fractional_sum_execution

/-- info: 'Max.EllipsoidCurlVerifiedChecks.strict_support_execution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlVerifiedChecks.strict_support_execution

/-- info: 'Max.EllipsoidCurlVerifiedChecks.wire_profile_execution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlVerifiedChecks.wire_profile_execution

/-- info: 'Max.EllipsoidCurlVerifiedChecks.Exact.from_word_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlVerifiedChecks.Exact.from_word_sound
