import Navier.Stokes3DyadicProductCapture.RoundLow
import Navier.Stokes3DyadicProductCapture.IntervalProduct
import Navier.Stokes3DyadicAddMath.ScalarAdapter

open Aeneas Aeneas.Std Result WP
open Navier.Stokes3DyadicAddMath

namespace NavierStokes3DyadicProductCapture

open NavierStokes3DyadicShiftCapture (NormalizedWord value)
open cartesian.stokes3.certificate
open cartesian.stokes3.certificate.dyadic

set_option maxRecDepth 2048

private abbrev Normal (x : dyadic.Dyadic) := NormalizedWord x.mantissa x.exponent

private theorem zero128 : (0#i128).val = 0 := by decide

private theorem zero_test (x : dyadic.Dyadic) :
    x.is_zero = ok (decide (x.mantissa.val = 0)) := by
  have test : x.mantissa = 0#i128 ↔ x.mantissa.val = 0 := by
    constructor
    · intro h
      exact (IScalar.val_eq_of_eq h).trans zero128
    · intro h
      exact IScalar.eq_of_val_eq (h.trans zero128.symm)
  simp only [dyadic.Dyadic.is_zero, test]

private theorem abs_call (x : I128) :
    ∃ y, core.num.I128.unsigned_abs x = ok y ∧ y.val = x.val.natAbs := by
  refine ⟨⟨BitVec.ofNat 128 x.val.natAbs⟩, rfl, ?_⟩
  change (BitVec.ofNat 128 x.val.natAbs).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have hx := x.hBounds
  change -2 ^ 127 ≤ x.val ∧ x.val < 2 ^ 127 at hx
  omega

private theorem word_drop (m : I128) (drop : I64) (normal : NormalMantissa m.val)
    (lo : 0 ≤ drop.val) :
    ∃ f sticky, (if drop >= 127#i64 then do
      let a ← if m < 0#i128 then ok (-1)#i128 else ok 0#i128
      ok (a, true)
    else do
      let a ← m >>> drop
      let b ← a <<< drop
      ok (a, b != m)) = ok (f, sticky) ∧
      f.val = alignedFloor m.val drop.toNat ∧ sticky = alignedSticky m.val drop.toNat := by
  by_cases large : 127 ≤ drop.val
  · have test : drop ≥ 127#i64 := (IScalar.le_equiv _ _).mpr large
    have spec := large_drop_words m drop large
    let f := if m < 0#i128 then (-1)#i128 else 0#i128
    refine ⟨f, true, ?_, spec.1, spec.2.symm⟩
    rw [if_pos test]
    by_cases h : m < 0#i128 <;> simp [f, h]
  · have test : ¬ drop ≥ 127#i64 := fun h => large ((IScalar.le_equiv _ _).mp h)
    obtain ⟨f, back, fCall, backCall, fv, sticky⟩ :=
      small_drop_words m drop normal lo (lt_of_not_ge large)
    refine ⟨f, back != m, ?_, fv, ?_⟩
    · simp only [if_neg test, fCall, backCall, bind_tc_ok]
    · apply Bool.eq_iff_iff.mpr
      simpa only [bne_iff_ne] using sticky

private theorem lifted_call (m : I128) (amount : I64) (big small eb es : ℤ)
    (word : m.val = big) (lv : amount.val = liftAmount eb es)
    (normalBig : NormalMantissa big) (normalSmall : NormalMantissa small) (order : es ≤ eb) :
    ∃ out, (m <<< amount) = ok out ∧ out.val = big <<< (liftAmount eb es).toNat := by
  obtain ⟨lo, hi, _⟩ := shift_amounts eb es order
  have lo₁ : 0 ≤ amount.val := by rwa [lv]
  have hi₁ : amount.val < 128 := by rw [lv]; omega
  obtain ⟨out, called, v, _⟩ := spec_imp_exists (I128.ShiftLeft_IScalar_spec m amount lo₁ hi₁)
  have size : I128.size = (2 : Nat)^128 := by rw [I128.size_eq]; decide
  have hv : IScalar.toNat amount = (liftAmount eb es).toNat := congrArg Int.toNat lv
  rw [size, word, hv] at v
  have fit := (aligned_sum_fit big small eb es normalBig normalSmall order).1
  rw [Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds 127 _ fit.1 fit.2] at v
  exact ⟨out, called, v⟩

private theorem sum_call (lift floor : I128) (big small eb es : ℤ)
    (lv : lift.val = big <<< (liftAmount eb es).toNat)
    (fv : floor.val = alignedFloor small (dropAmount eb es).toNat)
    (bigNorm : NormalMantissa big) (smallNorm : NormalMantissa small) (order : es ≤ eb) :
    ∃ sum, lift + floor = ok sum ∧ sum.val = roundedInput big small eb es := by
  have e : lift.val + floor.val = roundedInput big small eb es := by rw [lv, fv, roundedInput]
  obtain ⟨_, lo, hi⟩ := aligned_sum_fit big small eb es bigNorm smallNorm order
  have min : I128.min ≤ lift.val + floor.val := by
    rw [I128.min_eq, e]
    exact lo.le
  have max : lift.val + floor.val ≤ I128.max := by
    rw [I128.max_eq, e]
    norm_num at hi
    omega
  obtain ⟨sum, called, sv⟩ := spec_imp_exists (I128.add_spec min max)
  exact ⟨sum, called, sv.trans e⟩

private abbrev afterAlign (s : I128) (t : I64) (sticky : Bool) (d : Direction) :
    Result (core.result.Result dyadic.Dyadic CertificateRefusal) := do
  if s >= 0#i128 then
    let m ← core.num.I128.unsigned_abs s
    dyadic.Dyadic.round (s < 0#i128) (0#u128, m) t sticky d
  else if sticky then
    let m ← core.num.I128.unsigned_abs s
    let n ← m - 1#u128
    dyadic.Dyadic.round true (0#u128, n) t true d
  else
    let m ← core.num.I128.unsigned_abs s
    dyadic.Dyadic.round (s < 0#i128) (0#u128, m) t false d

private def wordExpected (sum target : ℤ) (sticky : Bool) (d : Direction) :
    Option (ℤ × ℤ) :=
  roundWords target (roundMagnitude sum sticky) (decide (sum < 0)) (upward d) sticky

private theorem sign_to_round (sum : I128) (t : I64) (sticky : Bool) (d : Direction)
    (cap : roundMagnitude sum.val sticky < 2 ^ 127)
    (stickyLo : sticky = true → 2 ^ 124 ≤ roundMagnitude sum.val sticky)
    (tLo : -(2 ^ 31) ≤ t.val) (tHi : t.val < 2 ^ 31) :
    ∃ out, afterAlign sum t sticky d = ok out ∧ wordMeaning (wordExpected sum.val t.val sticky d) out := by
  obtain ⟨mag, mc, mv⟩ := abs_call sum
  have wordLt : sum < 0#i128 ↔ sum.val < 0 := IScalar.lt_equiv _ _
  by_cases neg : sum.val < 0
  · have test : ¬sum ≥ 0#i128 := fun h => neg.not_ge ((IScalar.le_equiv _ _).mp h)
    cases sticky
    · have eq : mag.val = roundMagnitude sum.val false := by rw [mv, roundMagnitude]; simp
      obtain ⟨out, called, meaning⟩ :=
        round_low_returns true false mag t d (eq ▸ cap) (fun h => (Bool.false_ne_true h).elim) tLo tHi
      refine ⟨out, ?_, ?_⟩
      · simpa only [afterAlign, if_neg test, Bool.false_eq_true, if_false, mc, bind_tc_ok,
          wordLt, neg, decide_true] using called
      · simpa only [wordExpected, eq, neg, decide_true] using meaning
    · have m1 : (1#u128).val ≤ mag.val := by
        rw [mv]
        change 1 ≤ sum.val.natAbs
        omega
      obtain ⟨n, nc, nv, _⟩ := spec_imp_exists (U128.sub_spec m1)
      have eq : n.val = roundMagnitude sum.val true := by
        rw [nv, mv, roundMagnitude, if_pos ⟨neg, rfl⟩]
        rfl
      obtain ⟨out, called, meaning⟩ :=
        round_low_returns true true n t d (eq ▸ cap) (fun _ => eq ▸ stickyLo rfl) tLo tHi
      refine ⟨out, ?_, ?_⟩
      · simpa only [afterAlign, if_neg test, if_true, mc, nc, bind_tc_ok] using called
      · simpa only [wordExpected, eq, neg, decide_true] using meaning
  · have test : sum ≥ 0#i128 := (IScalar.le_equiv _ _).mpr (le_of_not_gt neg)
    have eq : mag.val = roundMagnitude sum.val sticky := by rw [mv, roundMagnitude]; simp [neg]
    obtain ⟨out, called, meaning⟩ :=
      round_low_returns false sticky mag t d (eq ▸ cap) (fun h => eq ▸ stickyLo h) tLo tHi
    refine ⟨out, ?_, ?_⟩
    · simpa only [afterAlign, if_pos test, mc, bind_tc_ok, wordLt, neg, decide_false] using called
    · simpa only [wordExpected, eq, neg, decide_false] using meaning

private abbrev alignedCall (m n : I128) (eb es : I32) (d : Direction) :
    Result (core.result.Result dyadic.Dyadic CertificateRefusal) := do
  let big ← lift (core.convert.num.FromI64I32.from eb)
  let small ← lift (core.convert.num.FromI64I32.from es)
  let offset ← big - ALIGN
  let t ← core.cmp.Ord.max.default core.cmp.OrdI64 small offset
  let up ← big - t
  let lifted ← m <<< up
  let drop ← t - small
  let (floor, sticky) ← if drop >= 127#i64 then do
      let w ← if n < 0#i128 then ok (-1)#i128 else ok 0#i128
      ok (w, true)
    else do
      let floor ← n >>> drop
      let restored ← floor <<< drop
      ok (floor, restored != n)
  let sum ← lifted + floor
  afterAlign sum t sticky d

private def expectedAligned (m n eb es : ℤ) (d : Direction) : Option (ℤ × ℤ) :=
  wordExpected (roundedInput m n eb es) (target eb es) (stickyInput n eb es) d

private theorem max_i64_call (x y : I64) :
    core.cmp.Ord.max.default core.cmp.OrdI64 x y = ok (core.cmp.impls.OrdI64.max x y) := by
  unfold core.cmp.Ord.max.default Aeneas.Std.core.cmp.Ord.max.default
    Aeneas.Std.core.cmp.Ord.max_body
  simp only [core.cmp.impls.PartialOrdI64.lt, liftFun2, bind_tc_ok, decide_eq_true_eq,
    core.cmp.impls.OrdI64.max, IScalar.lt_equiv]
  split <;> rfl

private theorem aligned_returns (m n : I128) (eb es : I32) (d : Direction)
    (mNormal : NormalMantissa m.val) (nNormal : NormalMantissa n.val) (order : es.val ≤ eb.val) :
    ∃ out, alignedCall m n eb es d = ok out ∧
      wordMeaning (expectedAligned m.val n.val eb.val es.val d) out := by
  obtain ⟨offset, upWord, drop, offCall, liftCall, dropCall, tv, liftV, dropV⟩ :=
    alignment_i64_words eb es order
  obtain ⟨tLo, tHi, dropLo, _, _, _⟩ :=
    alignment_exponent_bounds eb.val es.val order es.hmin eb.hmax
  obtain ⟨floor, sticky, floorCall, floorV, stickyV⟩ :=
    word_drop n drop nNormal (dropV ▸ dropLo)
  have dropNat : IScalar.toNat drop = (dropAmount eb.val es.val).toNat := congrArg Int.toNat dropV
  have floorV' : floor.val = alignedFloor n.val (dropAmount eb.val es.val).toNat :=
    floorV.trans (congrArg (alignedFloor n.val) dropNat)
  have stickyV' : sticky = stickyInput n.val eb.val es.val :=
    stickyV.trans (congrArg (alignedSticky n.val) dropNat)
  obtain ⟨lifted, pCall, pVal⟩ :=
    lifted_call m upWord m.val n.val eb.val es.val rfl liftV mNormal nNormal order
  obtain ⟨sum, sCall, sVal⟩ := sum_call lifted floor m.val n.val eb.val es.val pVal floorV' mNormal nNormal order
  obtain ⟨cap, stickyLo, _⟩ := add_round_input m.val n.val eb.val es.val mNormal nNormal order
  have cap' : roundMagnitude sum.val sticky < 2 ^ 127 := by rwa [sVal, stickyV']
  have stickyLo' : sticky = true → 2 ^ 124 ≤ roundMagnitude sum.val sticky := by rwa [sVal, stickyV']
  let t := core.cmp.impls.OrdI64.max (core.convert.num.FromI64I32.from es) offset
  have tv' : t.val = target eb.val es.val := tv
  obtain ⟨out, call, meaning⟩ :=
    sign_to_round sum t sticky d cap' stickyLo' (tv' ▸ tLo) (tv' ▸ tHi)
  refine ⟨out, ?_, ?_⟩
  · have align : ALIGN = 6#i64 := ALIGN.eq_def
    unfold alignedCall
    simp only [align, lift, bind_tc_ok, offCall, max_i64_call, liftCall, pCall, dropCall, floorCall]
    conv_lhs => whnf
    rw [sCall]
    exact call
  · simpa only [expectedAligned, sVal, tv', stickyV'] using meaning

private theorem zero_test_true (x : dyadic.Dyadic) (xz : x.mantissa.val = 0) :
    x.is_zero = ok true :=
  (zero_test x).trans (congrArg ok (decide_eq_true xz))

private theorem zero_test_false (x : dyadic.Dyadic) (xz : x.mantissa.val ≠ 0) :
    x.is_zero = ok false :=
  (zero_test x).trans (congrArg ok (decide_eq_false xz))

private theorem add_zero_left (x y : dyadic.Dyadic) (d : Direction)
    (xz : x.mantissa.val = 0) : x.add y d = ok (.Ok y) := by
  rw [dyadic.Dyadic.add, zero_test_true x xz]
  conv_lhs => whnf

private theorem add_zero_right (x y : dyadic.Dyadic) (d : Direction)
    (xz : x.mantissa.val ≠ 0) (yz : y.mantissa.val = 0) :
    x.add y d = ok (.Ok x) := by
  rw [dyadic.Dyadic.add, zero_test_false x xz, zero_test_true y yz]
  conv_lhs => whnf

private theorem add_ordered (x y : dyadic.Dyadic) (d : Direction)
    (xz : x.mantissa.val ≠ 0) (yz : y.mantissa.val ≠ 0)
    (h : y.exponent ≤ x.exponent) :
    x.add y d = alignedCall x.mantissa y.mantissa x.exponent y.exponent d := by
  rw [dyadic.Dyadic.add, zero_test_false x xz, zero_test_false y yz]
  conv_lhs => whnf
  rw [if_pos h]
  conv_lhs => whnf
  rfl

private theorem add_reordered (x y : dyadic.Dyadic) (d : Direction)
    (xz : x.mantissa.val ≠ 0) (yz : y.mantissa.val ≠ 0)
    (h : ¬ y.exponent ≤ x.exponent) :
    x.add y d = alignedCall y.mantissa x.mantissa y.exponent x.exponent d := by
  rw [dyadic.Dyadic.add, zero_test_false x xz, zero_test_false y yz]
  conv_lhs => whnf
  rw [if_neg h]
  conv_lhs => whnf
  rfl

def addExpected (x y : dyadic.Dyadic) (d : Direction) : Option (ℤ × ℤ) :=
  if x.mantissa.val = 0 then some (y.mantissa.val, y.exponent.val)
  else if y.mantissa.val = 0 then some (x.mantissa.val, x.exponent.val)
  else if y.exponent.val ≤ x.exponent.val then
    expectedAligned x.mantissa.val y.mantissa.val x.exponent.val y.exponent.val d
  else expectedAligned y.mantissa.val x.mantissa.val y.exponent.val x.exponent.val d

/-- Exact return words and the Capacity branch of the emitted scalar addition. -/
theorem add_dyadic_returns (x y : dyadic.Dyadic) (d : Direction)
    (xNorm : Normal x) (yNorm : Normal y) :
    ∃ out, dyadic.Dyadic.add x y d = ok out ∧ wordMeaning (addExpected x y d) out := by
  by_cases xz : x.mantissa.val = 0
  · refine ⟨.Ok y, ?_, ?_⟩
    · exact add_zero_left x y d xz
    · rw [addExpected, if_pos xz, wordMeaning]
      exact ⟨y, rfl, rfl, rfl⟩
  by_cases yz : y.mantissa.val = 0
  · refine ⟨.Ok x, ?_, ?_⟩
    · exact add_zero_right x y d xz yz
    · rw [addExpected, if_neg xz, if_pos yz, wordMeaning]
      exact ⟨x, rfl, rfl, rfl⟩
  have xn : NormalMantissa x.mantissa.val := by simpa only [Normal, NormalizedWord, if_neg xz, NormalMantissa] using xNorm
  have yn : NormalMantissa y.mantissa.val := by simpa only [Normal, NormalizedWord, if_neg yz, NormalMantissa] using yNorm
  by_cases h : y.exponent.val ≤ x.exponent.val
  · have hWord : x.exponent ≥ y.exponent := (IScalar.le_equiv _ _).2 h
    obtain ⟨out, called, meaning⟩ := aligned_returns x.mantissa y.mantissa x.exponent y.exponent d xn yn h
    refine ⟨out, ?_, ?_⟩
    · exact (add_ordered x y d xz yz hWord).trans called
    · simpa only [addExpected, if_neg xz, if_neg yz, if_pos h] using meaning
  · have no : ¬ x.exponent ≥ y.exponent := fun g => h ((IScalar.le_equiv _ _).1 g)
    obtain ⟨out, called, meaning⟩ :=
      aligned_returns y.mantissa x.mantissa y.exponent x.exponent d yn xn (le_of_lt (lt_of_not_ge h))
    refine ⟨out, ?_, ?_⟩
    · exact (add_reordered x y d xz yz no).trans called
    · simpa only [addExpected, if_neg xz, if_neg yz, if_neg h] using meaning

private theorem expected_outward (x y : dyadic.Dyadic) (d : Direction) (m e : ℤ)
    (xNorm : Normal x) (yNorm : Normal y)
    (expected : addExpected x y d = some (m, e)) :
    (if m = 0 then e = 0 else NormalMantissa m) ∧
      directed (upward d) (value x + value y) (dyadicValue m e) := by
  by_cases xz : x.mantissa.val = 0
  · rw [addExpected, if_pos xz] at expected
    cases expected
    refine ⟨yNorm, ?_⟩
    have vz : value x = 0 := by simp [value, xz]
    rw [vz, zero_add]
    change directed (upward d) (value y) (value y)
    cases d <;> simp [directed, upward]
  by_cases yz : y.mantissa.val = 0
  · rw [addExpected, if_neg xz, if_pos yz] at expected
    cases expected
    refine ⟨xNorm, ?_⟩
    have vz : value y = 0 := by simp [value, yz]
    rw [vz, add_zero]
    change directed (upward d) (value x) (value x)
    cases d <;> simp [directed, upward]
  have xn : NormalMantissa x.mantissa.val := by simpa only [Normal, NormalizedWord, if_neg xz, NormalMantissa] using xNorm
  have yn : NormalMantissa y.mantissa.val := by simpa only [Normal, NormalizedWord, if_neg yz, NormalMantissa] using yNorm
  have helper (a b : dyadic.Dyadic) (an : NormalMantissa a.mantissa.val) (bn : NormalMantissa b.mantissa.val)
      (ordered : b.exponent.val ≤ a.exponent.val)
      (words : expectedAligned a.mantissa.val b.mantissa.val a.exponent.val b.exponent.val d = some (m, e)) :
      (if m = 0 then e = 0 else NormalMantissa m) ∧
        directed (upward d) (value a + value b) (dyadicValue m e) := by
    have bound := aligned_round_spec a.mantissa.val b.mantissa.val a.exponent.val b.exponent.val
      (upward d) an bn ordered b.exponent.hmin a.exponent.hmax
    dsimp only at bound
    unfold expectedAligned wordExpected at words
    rw [words] at bound
    exact ⟨bound.1, bound.2.2.2⟩
  by_cases order : y.exponent.val ≤ x.exponent.val
  · rw [addExpected, if_neg xz, if_neg yz, if_pos order] at expected
    exact helper x y xn yn order expected
  · rw [addExpected, if_neg xz, if_neg yz, if_neg order] at expected
    rw [add_comm]
    exact helper y x yn xn (le_of_lt (lt_of_not_ge order)) expected

/-- Every successful emitted addition is outward and preserves normalization. -/
theorem add_dyadic_outward {x y out : dyadic.Dyadic} {d : Direction}
    (xNorm : Normal x) (yNorm : Normal y) (actual : dyadic.Dyadic.add x y d = ok (.Ok out)) :
    Normal out ∧ directed (upward d) (value x + value y) (value out) := by
  obtain ⟨result, called, meaning⟩ := add_dyadic_returns x y d xNorm yNorm
  rw [actual] at called
  cases called
  rcases w : addExpected x y d with _ | ⟨m, e⟩
  · rw [w, wordMeaning] at meaning
    cases meaning
  · rw [w, wordMeaning] at meaning
    obtain ⟨word, same, mv, ev⟩ := meaning
    cases same
    obtain ⟨norm, bound⟩ := expected_outward x y d m e xNorm yNorm w
    rw [← mv, ← ev] at norm bound
    exact ⟨norm, bound⟩

private def addedWords (x y : Enclosure) : Option ((ℤ × ℤ) × (ℤ × ℤ)) := do
  let low ← addExpected x.lo y.lo .Down
  let high ← addExpected x.hi y.hi .Up
  pure (low, high)

/-- The actual endpoint sum uses the lower call before the upper call. -/
theorem sum_enclosure_returns (x y : Enclosure) (xn : NormalizedEndpoints x) (yn : NormalizedEndpoints y) :
    ∃ result, capture_roots.sum_enclosure x y = ok result ∧
      match addedWords x y with
      | none => result = .Err .Capacity
      | some (l, h) => ∃ out, result = .Ok out ∧
          (out.lo.mantissa.val, out.lo.exponent.val) = l ∧
          (out.hi.mantissa.val, out.hi.exponent.val) = h := by
  obtain ⟨l, lc, lm⟩ := add_dyadic_returns x.lo y.lo .Down xn.1 yn.1
  cases low : addExpected x.lo y.lo .Down with
  | none =>
    rw [low, wordMeaning] at lm
    refine ⟨.Err .Capacity, ?_, ?_⟩
    · simp [capture_roots.sum_enclosure, Enclosure.sum, lc, lm,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · simp [addedWords, low]
  | some lw =>
    rcases lw with ⟨ml, el⟩
    rw [low, wordMeaning] at lm
    obtain ⟨lo, same, mv, ev⟩ := lm
    rw [same] at lc
    obtain ⟨h, hc, hm⟩ := add_dyadic_returns x.hi y.hi .Up xn.2 yn.2
    cases high : addExpected x.hi y.hi .Up with
    | none =>
      rw [high, wordMeaning] at hm
      refine ⟨.Err .Capacity, ?_, ?_⟩
      · simp [capture_roots.sum_enclosure, Enclosure.sum, lc, hc, hm,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · simp [addedWords, low, high]
    | some hw =>
      rcases hw with ⟨mh, eh⟩
      rw [high, wordMeaning] at hm
      obtain ⟨hi, same, hv, he⟩ := hm
      rw [same] at hc
      refine ⟨.Ok ⟨lo, hi⟩, ?_, ?_⟩
      · simp [capture_roots.sum_enclosure, Enclosure.sum, lc, hc, core.result.Result.Insts.CoreOpsTry.branch]
      · simp [addedWords, low, high, mv, ev, hv, he]

/-- An admitted interval sum encloses all represented rational sums. -/
theorem sum_enclosure_outward {x y out : Enclosure} {r s : ℚ}
    (xn : NormalizedEndpoints x) (yn : NormalizedEndpoints y) (xr : Contains x r) (ys : Contains y s)
    (actual : capture_roots.sum_enclosure x y = ok (.Ok out)) :
    NormalizedEndpoints out ∧ Contains out (r + s) := by
  obtain ⟨l, lc, _⟩ := add_dyadic_returns x.lo y.lo .Down xn.1 yn.1
  cases l with
  | Err err =>
    simp [capture_roots.sum_enclosure, Enclosure.sum, lc, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | Ok lo =>
    obtain ⟨h, hc, _⟩ := add_dyadic_returns x.hi y.hi .Up xn.2 yn.2
    cases h with
    | Err err =>
      simp [capture_roots.sum_enclosure, Enclosure.sum, lc, hc, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
    | Ok hi =>
      simp [capture_roots.sum_enclosure, Enclosure.sum, lc, hc,
        core.result.Result.Insts.CoreOpsTry.branch] at actual
      subst out
      obtain ⟨loNorm, loLe⟩ := add_dyadic_outward xn.1 yn.1 lc
      obtain ⟨hiNorm, hiLe⟩ := add_dyadic_outward xn.2 yn.2 hc
      exact ⟨⟨loNorm, hiNorm⟩, loLe.trans (add_le_add xr.1 ys.1), (add_le_add xr.2 ys.2).trans hiLe⟩

/-- info: 'NavierStokes3DyadicProductCapture.add_dyadic_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_dyadic_returns

/-- info: 'NavierStokes3DyadicProductCapture.add_dyadic_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_dyadic_outward

/-- info: 'NavierStokes3DyadicProductCapture.sum_enclosure_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_enclosure_returns

/-- info: 'NavierStokes3DyadicProductCapture.sum_enclosure_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_enclosure_outward

end NavierStokes3DyadicProductCapture
