import Navier.Stokes3FrameInitCapture.FixedEnclosure

/-! Raw signs, unnormalized values and the actual denominator-capacity boundary. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate
open Navier.Stokes3ViscosityProducerCapture
open Navier.Stokes3FrameInitCapture.FixedEnclosure

namespace Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev RawDyadic := FixedEnclosure.Dyadic

private def conversionFits (magnitude : U128) (exponent : I32) : Prop :=
  if 0 ≤ exponent.val then magnitude.val * 2 ^ exponent.val.natAbs < radix ^ 160
  else 2 ^ exponent.val.natAbs < radix ^ 160

private theorem from_dyadic_returns (negative : Bool) (magnitude : U128) (exponent : I32)
    (fits : conversionFits magnitude exponent) :
    ∃ out, arithmetic.CertificateRational.from_dyadic negative magnitude exponent = ok (.Ok out) := by
  obtain ⟨shift, shiftCall, shiftValue⟩ := spec_imp_exists (Scalar.unsigned_abs32_spec exponent)
  obtain ⟨a, aCall, aValue, _⟩ := spec_imp_exists (from_u128_spec magnitude)
  obtain ⟨one, oneCall, oneValue, _⟩ := spec_imp_exists (from_u128_spec 1#u128)
  change wordsValue one = 1 at oneValue
  unfold conversionFits at fits
  by_cases sign : 0 ≤ exponent.val
  · rw [if_pos sign] at fits
    have shiftedFits : wordsValue a * 2 ^ shift.val < radix ^ 160 := by
      simpa only [aValue, shiftValue] using fits
    obtain ⟨num, numCall, _⟩ := shift_left_fits a shift shiftedFits
    obtain ⟨out, outCall, _⟩ := spec_imp_exists (reduce_spec negative num one (by rw [oneValue]; decide))
    refine ⟨out, ?_⟩
    have branch : exponent >= 0#i32 := by scalar_tac
    unfold arithmetic.CertificateRational.from_dyadic
    simp only [shiftCall, bind_tc_ok, if_pos branch, aCall, numCall,
      core.result.Result.Insts.CoreOpsTry.branch, oneCall, outCall]
  · rw [if_neg sign] at fits
    have shiftedFits : wordsValue one * 2 ^ shift.val < radix ^ 160 := by
      simpa only [oneValue, one_mul, shiftValue] using fits
    obtain ⟨den, denCall, denValue⟩ := shift_left_fits one shift shiftedFits
    have positive : 0 < wordsValue den := by rw [denValue, oneValue]; positivity
    obtain ⟨out, outCall, _⟩ := spec_imp_exists (reduce_spec negative a den positive)
    refine ⟨out, ?_⟩
    have branch : ¬exponent >= 0#i32 := by scalar_tac
    unfold arithmetic.CertificateRational.from_dyadic
    simp only [shiftCall, bind_tc_ok, if_neg branch, aCall, oneCall, denCall,
      core.result.Result.Insts.CoreOpsTry.branch, outCall]

private theorem to_rational_returns (x : RawDyadic)
    (fits : conversionFits ⟨BitVec.ofNat 128 x.mantissa.val.natAbs⟩ x.exponent) :
    ∃ out, dyadic.Dyadic.to_rational x = ok (.Ok out) ∧ Valid out ∧
      rationalValue out = dyadicValue x := by
  obtain ⟨magnitude, magnitudeCall, magnitudeValue⟩ := spec_imp_exists (unsigned_abs_spec x.mantissa)
  have same : magnitude = ⟨BitVec.ofNat 128 x.mantissa.val.natAbs⟩ := by
    unfold core.num.I128.unsigned_abs at magnitudeCall
    exact (Result.ok.inj magnitudeCall).symm
  obtain ⟨out, fromCall⟩ := from_dyadic_returns (x.mantissa < 0#i128)
    magnitude x.exponent (same ▸ fits)
  have called : dyadic.Dyadic.to_rational x = ok (.Ok out) := by
    unfold dyadic.Dyadic.to_rational dyadic.Dyadic.is_negative
    simp only [bind_tc_ok, magnitudeCall, fromCall, core.result.Result.Insts.CoreOpsTry.branch]
  exact ⟨out, called, to_rational_successful x out called⟩

private theorem small_exponent_fits (mantissa : I128) (exponent : I32)
    (small : exponent.val.natAbs ≤ 128) :
    conversionFits ⟨BitVec.ofNat 128 mantissa.val.natAbs⟩ exponent := by
  have magnitudeBound : (⟨BitVec.ofNat 128 mantissa.val.natAbs⟩ : U128).val < 2 ^ 128 :=
    UScalar.hmax _
  have powerBound : (2 : Nat) ^ exponent.val.natAbs ≤ 2 ^ 128 :=
    Nat.pow_le_pow_right (by decide) small
  have capacity : (2 : Nat) ^ 256 < 2 ^ (64 * 160) := by
    apply Nat.pow_lt_pow_right (by decide)
    decide
  have productBound : (⟨BitVec.ofNat 128 mantissa.val.natAbs⟩ : U128).val *
      2 ^ exponent.val.natAbs < 2 ^ 256 := by
    calc
      _ < 2 ^ 128 * 2 ^ exponent.val.natAbs :=
        Nat.mul_lt_mul_of_pos_right magnitudeBound (Nat.two_pow_pos _)
      _ ≤ 2 ^ 128 * 2 ^ 128 := Nat.mul_le_mul_left _ powerBound
      _ = 2 ^ 256 := (pow_add 2 128 128).symm
  unfold conversionFits
  split_ifs
  · rw [LimbShift.radix_power]
    exact productBound.trans capacity
  · rw [LimbShift.radix_power]
    have larger : (2 : Nat) ^ 128 < 2 ^ (64 * 160) := by
      apply Nat.pow_lt_pow_right (by decide)
      decide
    exact powerBound.trans_lt larger

def negativeWord : RawDyadic := ⟨(-3)#i128, (-3)#i32⟩
def noncanonicalWord : RawDyadic := ⟨(-6)#i128, (-4)#i32⟩
def minimumWord : RawDyadic := ⟨Aeneas.Std.core.num.I128.MIN, (-127)#i32⟩
def reversed : Enclosure := ⟨⟨1#i128, 0#i32⟩, ⟨(-1)#i128, 0#i32⟩⟩

/-- A nonzero positive exponent exercises the source numerator-shift branch. -/
theorem positive_source : ∃ out,
    dyadic.Dyadic.to_rational ⟨3#i128, 2#i32⟩ = ok (.Ok out) ∧ Valid out ∧
      rationalValue out = 12 := by
  obtain ⟨out, called, valid, value⟩ := to_rational_returns ⟨3#i128, 2#i32⟩
    (small_exponent_fits _ _ (by decide))
  refine ⟨out, called, valid, ?_⟩
  norm_num [dyadicValue] at value ⊢
  exact value

theorem negative_source : ∃ out,
    dyadic.Dyadic.to_rational negativeWord = ok (.Ok out) ∧ Valid out ∧
      rationalValue out = -3 / 8 := by
  obtain ⟨out, called, valid, value⟩ := to_rational_returns negativeWord
    (small_exponent_fits _ _ (by decide))
  refine ⟨out, called, valid, ?_⟩
  norm_num [dyadicValue, negativeWord] at value ⊢
  exact value

theorem noncanonical_source : ∃ out,
    dyadic.Dyadic.to_rational noncanonicalWord = ok (.Ok out) ∧ Valid out ∧
      rationalValue out = -3 / 8 := by
  obtain ⟨out, called, valid, value⟩ := to_rational_returns noncanonicalWord
    (small_exponent_fits _ _ (by decide))
  refine ⟨out, called, valid, ?_⟩
  norm_num [dyadicValue, noncanonicalWord] at value ⊢
  exact value

theorem signed_minimum_source : ∃ out,
    dyadic.Dyadic.to_rational minimumWord = ok (.Ok out) ∧ Valid out ∧
      rationalValue out = -1 := by
  obtain ⟨out, called, valid, value⟩ := to_rational_returns minimumWord
    (small_exponent_fits _ _ (by decide))
  refine ⟨out, called, valid, ?_⟩
  norm_num [dyadicValue, minimumWord, Aeneas.Std.core.num.I128.MIN, I128.rMin, I128.min_eq] at value ⊢
  exact value

theorem noncanonical_enclosure (out : PhaseNormalization.Words)
    (called : observation.row.fixed_enclosure ⟨noncanonicalWord, negativeWord⟩ = ok (.Ok out)) :
    PhaseNormalization.Contains out (-3 / 8) := by
  apply fixed_enclosure_encloses _ _ _ called
  norm_num [rawContains, dyadicValue, noncanonicalWord, negativeWord]

theorem reversed_has_no_member (value : ℝ) : ¬rawContains reversed value := by
  intro member
  norm_num [rawContains, dyadicValue, reversed] at member
  linarith [member.1, member.2]

private theorem shift_refuses (a : Navier.Stokes3ViscosityProducerCapture.Words) (nonzero : wordsValue a ≠ 0)
    (shift : U32) (large : 10240 ≤ shift.val) (small : shift.val + 10240 < 2 ^ 32) :
    arithmetic.shift_left a shift = ok (.Err ()) := by
  obtain ⟨zero, zeroCall, zeroValue⟩ := spec_imp_exists (is_zero_spec a)
  have zeroFalse : zero = false := by simpa only [nonzero, decide_false] using zeroValue
  obtain ⟨count, countCall, countBound, _, countPositive, _⟩ := spec_imp_exists (bits_positive_spec a nonzero)
  obtain ⟨total, totalCall, totalValue⟩ := spec_imp_exists
    (U32.add_spec (x := count) (y := shift) (by scalar_tac))
  have overflow : total > 10240#u32 := by scalar_tac
  have cast : UScalar.cast .U32 160#usize = 160#u32 := by scalar_tac
  have cap : (UScalar.cast .U32 160#usize) * 64#u32 = ok 10240#u32 := by rw [cast]; rfl
  unfold arithmetic.shift_left
  simp only [zeroCall, zeroFalse, Bool.false_eq_true, reduceIte, countCall, bind_tc_ok,
    totalCall, arithmetic.LIMBS, arithmetic.CERTIFICATE_LIMBS, lift, cap, if_pos overflow]

private theorem negative_exponent_refuses (x : RawDyadic) (negative : x.exponent.val < 0)
    (large : 10240 ≤ x.exponent.val.natAbs) :
    dyadic.Dyadic.to_rational x = ok (.Err CertificateRefusal.Capacity) := by
  obtain ⟨magnitude, magnitudeCall, _⟩ := spec_imp_exists (unsigned_abs_spec x.mantissa)
  obtain ⟨shift, shiftCall, shiftValue⟩ := spec_imp_exists (Scalar.unsigned_abs32_spec x.exponent)
  obtain ⟨numerator, numeratorCall, _⟩ := spec_imp_exists (from_u128_spec magnitude)
  obtain ⟨one, oneCall, oneValue, _⟩ := spec_imp_exists (from_u128_spec 1#u128)
  change wordsValue one = 1 at oneValue
  have shiftLarge : 10240 ≤ shift.val := by rw [shiftValue]; exact large
  have shiftSmall : shift.val + 10240 < 2 ^ 32 := by
    have lower := x.exponent.hmin
    have upper := x.exponent.hmax
    rw [shiftValue]
    have absolute : (x.exponent.val.natAbs : Int) = -x.exponent.val := by
      rw [Int.natCast_natAbs, abs_of_neg negative]
    scalar_tac
  have refused := shift_refuses one (by rw [oneValue]; decide) shift shiftLarge shiftSmall
  have sign : ¬x.exponent >= 0#i32 := by scalar_tac
  have fromCall : arithmetic.CertificateRational.from_dyadic (x.mantissa < 0#i128)
      magnitude x.exponent = ok (.Err ()) := by
    unfold arithmetic.CertificateRational.from_dyadic
    simp only [shiftCall, bind_tc_ok, if_neg sign, numeratorCall, oneCall, refused,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  unfold dyadic.Dyadic.to_rational dyadic.Dyadic.is_negative
  simp only [bind_tc_ok, magnitudeCall, fromCall, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    CertificateRefusal.Insts.CoreConvertFromCapacity.from]

theorem zero_at_capacity_refuses :
    dyadic.Dyadic.to_rational ⟨0#i128, (-10240)#i32⟩ = ok (.Err CertificateRefusal.Capacity) :=
  negative_exponent_refuses _ (by decide) (by decide)

theorem zero_minimum_exponent_refuses :
    dyadic.Dyadic.to_rational ⟨0#i128, Aeneas.Std.core.num.I32.MIN⟩ =
      ok (.Err CertificateRefusal.Capacity) :=
  negative_exponent_refuses _ (by decide) (by decide)

theorem lower_refusal_first (upper : RawDyadic) :
    observation.row.fixed_enclosure ⟨⟨0#i128, (-10240)#i32⟩, upper⟩ =
      ok (.Err CertificateRefusal.Capacity) := by
  unfold observation.row.fixed_enclosure dyadic.Enclosure.lower
  simp only [bind_tc_ok, zero_at_capacity_refuses, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  rfl

private theorem zero_nonnegative_returns (exponent : I32) (nonnegative : 0 ≤ exponent.val) :
    ∃ out, dyadic.Dyadic.to_rational ⟨0#i128, exponent⟩ = ok (.Ok out) ∧
      Valid out ∧ rationalValue out = 0 := by
  have fits : conversionFits ⟨BitVec.ofNat 128 (0#i128).val.natAbs⟩ exponent := by
    unfold conversionFits
    rw [if_pos nonnegative]
    have zeroValue : (⟨BitVec.ofNat 128 (0#i128).val.natAbs⟩ : U128).val = 0 := rfl
    rw [zeroValue, zero_mul]
    positivity
  obtain ⟨out, called, valid, value⟩ := to_rational_returns ⟨0#i128, exponent⟩ fits
  refine ⟨out, called, valid, ?_⟩
  simpa only [dyadicValue, show (0#i128).val = 0 from rfl, Int.cast_zero, zero_mul] using value

private theorem zero_negative_returns (exponent : I32) (negative : exponent.val < 0)
    (small : exponent.val.natAbs < 10240) :
    ∃ out, dyadic.Dyadic.to_rational ⟨0#i128, exponent⟩ = ok (.Ok out) ∧
      Valid out ∧ rationalValue out = 0 := by
  have fits : conversionFits ⟨BitVec.ofNat 128 (0#i128).val.natAbs⟩ exponent := by
    unfold conversionFits
    rw [if_neg (by omega), LimbShift.radix_power]
    apply Nat.pow_lt_pow_right (by decide)
    exact small
  obtain ⟨out, called, valid, value⟩ := to_rational_returns ⟨0#i128, exponent⟩ fits
  refine ⟨out, called, valid, ?_⟩
  simpa only [dyadicValue, show (0#i128).val = 0 from rfl, Int.cast_zero, zero_mul] using value

/-- Zero can bypass a huge numerator shift, but not a huge denominator construction. -/
theorem zero_maximum_exponent_returns : ∃ out,
    dyadic.Dyadic.to_rational ⟨0#i128, Aeneas.Std.core.num.I32.MAX⟩ = ok (.Ok out) ∧
      Valid out ∧ rationalValue out = 0 :=
  zero_nonnegative_returns _ (by decide)

theorem zero_last_denominator_returns : ∃ out,
    dyadic.Dyadic.to_rational ⟨0#i128, (-10239)#i32⟩ = ok (.Ok out) ∧
      Valid out ∧ rationalValue out = 0 :=
  zero_negative_returns _ (by decide) (by decide)


private abbrev LimbWords := Navier.Stokes3ViscosityProducerCapture.Words

private theorem prefix_injective (xs ys : List U64) (n : Nat)
    (same : value xs n = value ys n) : ∀ i < n, xs[i]! = ys[i]! := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
      have xBound := prefix_bound xs n
      have yBound := prefix_bound ys n
      have positive : 0 < radix ^ n := pow_pos (by decide) _
      rw [value_succ, value_succ] at same
      have last : xs[n]!.val = ys[n]!.val := by
        by_contra different
        rcases lt_or_gt_of_ne different with less | greater <;> nlinarith
      have earlier : value xs n = value ys n := by nlinarith
      intro i hi
      by_cases atEnd : i = n
      · subst i
        exact UScalar.eq_of_val_eq last
      · exact ih earlier i (by omega)

private theorem words_injective (a b : LimbWords) (same : wordsValue a = wordsValue b) : a = b := by
  apply Subtype.ext
  apply List.ext_getElem (by rw [a.length_eq, b.length_eq])
  intro i ai bi
  have atIndex := prefix_injective a.val b.val 160 same i (by rw [a.length_eq] at ai; exact ai)
  simpa only [getElem!_pos a.val i ai, getElem!_pos b.val i bi] using atIndex

private theorem array_ne_same (a b : LimbWords) (same : a = b) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 a b = ok false := by
  obtain ⟨equal, equalCall, meaning⟩ := spec_imp_exists
    (register_eq_spec (⟨a⟩ : reference.Register 160#usize) ⟨b⟩)
  have equalTrue : equal = true := meaning.mpr (by cases same; rfl)
  change core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b = ok equal at equalCall
  unfold core.array.equality.PartialEqArray.ne
  rw [equalCall, bind_tc_ok, equalTrue]
  rfl

private def copyProduct (wide : Array U64 161#usize) :
    Result (core.result.Result LimbWords arithmetic.Capacity) := do
  let product := Array.repeat 160#usize 0#u64
  let (s, back) ← lift (Array.to_slice_mut product)
  let source ← core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U64)) wide { «end» := arithmetic.LIMBS }
  let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s source
  ok (.Ok (back copied))

private theorem copy_product_returns (wide : Array U64 161#usize) :
    ∃ out, copyProduct wide = ok (.Ok out) := by
  let range : core.ops.range.RangeTo Usize := { «end» := arithmetic.LIMBS }
  obtain ⟨s, rangeCall, _, sliceLength⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec range wide.to_slice
      (by simp only [range, arithmetic.LIMBS, arithmetic.CERTIFICATE_LIMBS, Array.length_to_slice]; decide))
  have indexCall : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) wide range = ok s := by
    simpa only [Array.index_SliceIndexRangeToUsizeSlice] using rangeCall
  simp only [range, arithmetic.LIMBS, arithmetic.CERTIFICATE_LIMBS, Slice.length] at sliceLength
  change s.val.length = 160 at sliceLength
  let product := Array.repeat 160#usize 0#u64
  have sameLength : product.to_slice.length = s.length := by
    change product.val.length = s.val.length
    rw [product.length_eq, sliceLength]
    rfl
  obtain ⟨copied, copyCall, same⟩ := spec_imp_exists
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 product.to_slice s sameLength)
  have copiedCall : core.slice.Slice.copy_from_slice core.marker.CopyU64 product.to_slice s = ok s := by
    simpa only [same] using copyCall
  refine ⟨Array.from_slice product s, ?_⟩
  dsimp only [range] at indexCall
  simp only [copyProduct, lift, Array.to_slice_mut, bind_tc_ok]
  change (do
    let source ← core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) wide { «end» := arithmetic.LIMBS }
    let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU64 product.to_slice source
    ok (core.result.Result.Ok (Array.from_slice product copied))) = _
  simp only [indexCall, copiedCall, bind_tc_ok]

private theorem small_length (a : LimbWords) (n : Usize) (meaning : LengthMeaning a n)
    (small : wordsValue a < radix ^ 2) : n.val ≤ 2 := by
  have suffix := suffix_of_capacity a 2 small
  by_contra large
  let j : Fin 160 := ⟨n.val - 1, by have := meaning.1; omega⟩
  exact meaning.2.2 j (by dsimp [j]; omega) (suffix j (by dsimp [j]; omega))

private theorem multiply_small_returns (a b : LimbWords)
    (aSmall : wordsValue a < radix ^ 2) (bSmall : wordsValue b < radix ^ 2) :
    ∃ out, arithmetic.multiply a b = ok (.Ok out) := by
  obtain ⟨la, aCall, aMeaning⟩ := spec_imp_exists (length_spec a)
  obtain ⟨lb, bCall, bMeaning⟩ := spec_imp_exists (length_spec b)
  have laSmall := small_length a la aMeaning aSmall
  have lbSmall := small_length b lb bMeaning bSmall
  unfold arithmetic.multiply
  rw [aCall, bind_tc_ok, bCall, bind_tc_ok]
  by_cases aZero : la = 0#usize
  · simp only [if_pos aZero]
    exact ⟨_, rfl⟩
  · simp only [if_neg aZero]
    by_cases bZero : lb = 0#usize
    · simp only [if_pos bZero]
      exact ⟨_, rfl⟩
    · simp only [if_neg bZero]
      have room : 161 ≤ Usize.max :=
        (show (161 : Nat) ≤ 4294967295 by decide).trans Usize.cMax_bound_concrete.1
      obtain ⟨sum, sumCall, sumValue⟩ := spec_imp_exists
        (Usize.add_spec (x := la) (y := lb) (by scalar_tac))
      have limitCall : arithmetic.LIMBS + 1#usize = ok 161#usize := by
        rw [arithmetic.LIMBS, arithmetic.CERTIFICATE_LIMBS]
        obtain ⟨limit, limitCall, limitValue⟩ := spec_imp_exists
          (Usize.add_spec (x := 160#usize) (y := 1#usize) (by scalar_tac))
        have same : limit = 161#usize := UScalar.eq_of_val_eq limitValue
        exact same ▸ limitCall
      have notOversized : ¬sum > 161#usize := by scalar_tac
      obtain ⟨wide, wideCall, wideSuffix, _⟩ :=
        LimbProduct.outer_returns a b la lb (Array.repeat 161#usize 0#u64) 0#usize
          aMeaning.1 bMeaning.1 (by omega) (by change 0 ≤ la.val; omega) bMeaning.2.1
          (LimbProduct.zeroSuffix_repeat _ _)
          (by rw [LimbProduct.wordsValue_repeat_zero]; change 0 = value a.val 0 * wordsValue b; rw [value_zero, zero_mul])
      have topZero : limb wide ⟨160, by decide⟩ = 0#u64 := wideSuffix _ (by change la.val + lb.val ≤ 160; omega)
      have topRead : Array.index_usize wide arithmetic.LIMBS = ok (limb wide ⟨160, by decide⟩) := by
        rw [arithmetic.LIMBS, arithmetic.CERTIFICATE_LIMBS]
        exact limb_read wide 160#usize (by decide)
      rw [sumCall, bind_tc_ok, limitCall, bind_tc_ok, if_neg notOversized, wideCall, bind_tc_ok,
        topRead, bind_tc_ok, topZero]
      simp only [bne_self_eq_false, Bool.false_eq_true, reduceIte]
      change ∃ out, copyProduct wide = ok (.Ok out)
      exact copy_product_returns wide


private abbrev QScale : Nat := 2 ^ 48

private theorem integer_source_returns (mantissa : I128) (small : mantissa.val.natAbs ≤ 2) :
    ∃ input, dyadic.Dyadic.to_rational ⟨mantissa, 0#i32⟩ = ok (.Ok input) ∧
      Valid input ∧ denominator input = 1 ∧ rationalValue input = (mantissa.val : ℚ) := by
  obtain ⟨magnitude, magnitudeCall, magnitudeValue⟩ := spec_imp_exists (unsigned_abs_spec mantissa)
  obtain ⟨a, aCall, aValue, _⟩ := spec_imp_exists (from_u128_spec magnitude)
  obtain ⟨one, oneCall, oneValue, _⟩ := spec_imp_exists (from_u128_spec 1#u128)
  change wordsValue one = 1 at oneValue
  have capacity : 2 < radix ^ 160 := by
    have powers : radix ^ 1 ≤ radix ^ 160 := Nat.pow_le_pow_right (by decide) (by decide)
    exact (by decide : 2 < radix).trans_le (by simpa only [pow_one] using powers)
  have fits : wordsValue a * 2 ^ (0#u32 : U32).val < radix ^ 160 := by
    change wordsValue a * 1 < radix ^ 160
    rw [mul_one, aValue, magnitudeValue]
    exact small.trans_lt capacity
  obtain ⟨shifted, shiftedCall, _⟩ := shift_left_fits a 0#u32 fits
  obtain ⟨input, inputCall, valid, denDivides, _, _⟩ := spec_imp_exists
    (reduce_spec (mantissa < 0#i128) shifted one (by rw [oneValue]; decide))
  have shiftCall : core.num.I32.unsigned_abs 0#i32 = ok 0#u32 := rfl
  have fromCall : arithmetic.CertificateRational.from_dyadic (mantissa < 0#i128)
      magnitude 0#i32 = ok (.Ok input) := by
    unfold arithmetic.CertificateRational.from_dyadic
    simp only [shiftCall, bind_tc_ok, show (0#i32 : I32) >= 0#i32 from by decide,
      reduceIte, aCall, shiftedCall, core.result.Result.Insts.CoreOpsTry.branch, oneCall, inputCall]
  have called : dyadic.Dyadic.to_rational ⟨mantissa, 0#i32⟩ = ok (.Ok input) := by
    unfold dyadic.Dyadic.to_rational dyadic.Dyadic.is_negative
    simp only [bind_tc_ok, magnitudeCall, fromCall, core.result.Result.Insts.CoreOpsTry.branch]
  have denOne : denominator input = 1 := Nat.dvd_one.mp (by simpa only [oneValue] using denDivides)
  refine ⟨input, called, valid, denOne, ?_⟩
  have value := (to_rational_successful _ input called).2
  simpa only [dyadicValue, show (0#i32).val = 0 from rfl, zpow_zero, mul_one] using value

private theorem integer_ceiling_returns (magnitude : Rational) (clear : magnitude.negative = false)
    (denOne : denominator magnitude = 1) (small : numerator magnitude ≤ 2) :
    ∃ up, arithmetic.CertificateRational.dyadic_ceiling magnitude observation.row.kernel.FRACTION =
      ok (.Ok up) ∧ Valid up ∧ up.negative = false ∧ denominator up ∣ QScale ∧
      rationalValue up = (numerator magnitude : ℚ) := by
  have scaledSmall : numerator magnitude * QScale < radix ^ 2 :=
    (Nat.mul_le_mul_right QScale small).trans_lt (by decide)
  have scaledFits : wordsValue magnitude.numerator.limbs * 2 ^ (48#u32 : U32).val < radix ^ 160 := by
    change numerator magnitude * QScale < radix ^ 160
    exact scaledSmall.trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  obtain ⟨scaled, scaledCall, scaledValue⟩ := shift_left_fits magnitude.numerator.limbs 48#u32 scaledFits
  change wordsValue scaled = numerator magnitude * QScale at scaledValue
  have positive : 0 < wordsValue magnitude.denominator.limbs := by change 0 < denominator magnitude; rw [denOne]; decide
  obtain ⟨quotient, quotientCall, quotientMeaning⟩ := spec_imp_exists (divide_spec scaled magnitude.denominator.limbs positive)
  have quotientValue : wordsValue quotient = numerator magnitude * QScale := by
    simpa only [scaledValue, show wordsValue magnitude.denominator.limbs = 1 from denOne, Nat.div_one] using quotientMeaning
  obtain ⟨product, productCall⟩ := multiply_small_returns quotient magnitude.denominator.limbs
    (by rw [quotientValue]; exact scaledSmall) (by change denominator magnitude < radix ^ 2; rw [denOne]; decide)
  have productValue := multiply_successful quotient magnitude.denominator.limbs product productCall
  have same : product = scaled := words_injective product scaled (by rw [productValue, quotientValue, show wordsValue magnitude.denominator.limbs = 1 from denOne, mul_one, scaledValue])
  have sameCall := array_ne_same product scaled same
  obtain ⟨one, oneCall, oneValue, _⟩ := spec_imp_exists (from_u128_spec 1#u128)
  change wordsValue one = 1 at oneValue
  have denFits : wordsValue one * 2 ^ (48#u32 : U32).val < radix ^ 160 := by
    rw [oneValue, one_mul]
    have smallPower : (2 : Nat) ^ 48 < 2 ^ (64 * 160) := by apply Nat.pow_lt_pow_right (by decide); decide
    simpa only [LimbShift.radix_power, show (48#u32).val = 48 from rfl] using smallPower
  obtain ⟨den, denCall, denValue⟩ := shift_left_fits one 48#u32 denFits
  have denExact : wordsValue den = QScale := by simpa only [oneValue, one_mul, show (48#u32).val = 48 from rfl] using denValue
  obtain ⟨up, upCall, valid, denDivides, value, cleared⟩ := spec_imp_exists
    (reduce_spec false quotient den (by rw [denExact]; exact Nat.two_pow_pos _))
  have ceilingCall : arithmetic.CertificateRational.ceiling_quotient magnitude.numerator.limbs
      magnitude.denominator.limbs 48#u32 = ok (.Ok up) := by
    unfold arithmetic.CertificateRational.ceiling_quotient
    simp only [scaledCall, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      quotientCall, productCall, sameCall, Bool.false_eq_true, reduceIte, oneCall, denCall, upCall]
  refine ⟨up, ?_, valid, cleared rfl, by simpa only [denExact] using denDivides, ?_⟩
  · unfold arithmetic.CertificateRational.dyadic_ceiling
    simp only [clear, Bool.false_eq_true, reduceIte, rational_num, rational_den, bind_tc_ok,
      observation.row.kernel.FRACTION, ceilingCall, core.result.Result.Insts.CoreOpsTry.branch]
  · rw [value, quotientValue, denExact]
    simp only [RationalMath.signedFraction, Bool.false_eq_true, reduceIte, one_mul, Nat.cast_mul]
    have nonzero : (QScale : ℚ) ≠ 0 := by norm_num [QScale]
    field_simp


private theorem fixture_option_returns (ty : IScalarTy) (number : Int)
    (fit : IScalar.inBounds ty number) :
    ∃ out, IScalar.tryMkOpt ty number = some out ∧ out.val = number := by
  have meaning := IScalar.tryMkOpt_eq ty number
  cases selected : IScalar.tryMkOpt ty number with
  | none => rw [selected] at meaning; exact (meaning fit).elim
  | some out => rw [selected] at meaning; exact ⟨out, rfl, meaning.1⟩

private theorem cast_small_units (packed : U128) (small : packed.val ≤ 2 * QScale) :
    ∃ units, I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from packed = ok (.Ok units) ∧
      units.val = (Int.ofNat packed.val) := by
  have fit : IScalar.inBounds .I128 (Int.ofNat packed.val) := by
    change -(2 : Int)^127 ≤ (Int.ofNat packed.val) ∧ (Int.ofNat packed.val) < (2 : Int)^127
    have bound : Int.ofNat packed.val ≤ Int.ofNat (2 * QScale) := Int.ofNat_le.mpr small
    exact ⟨(by decide : -(2 : Int)^127 ≤ 0).trans (Int.natCast_nonneg _), bound.trans_lt (by decide)⟩
  obtain ⟨units, selected, unitsValue⟩ := fixture_option_returns .I128 (Int.ofNat packed.val) fit
  refine ⟨units, ?_, unitsValue⟩
  unfold I128.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  rw [selected]

private theorem pair_bounded (a b : I128) (aBound : |a.val| ≤ (2 : Int)^56)
    (bBound : |b.val| ≤ (2 : Int)^56) :
    ∀ i : Fin 2, |(PhaseNormalization.endpoint (Array.make 2#usize [a, b]) i).val| ≤ (2 : Int)^56 := by
  intro i
  fin_cases i
  · simpa only [PhaseNormalization.endpoint, Array.make, List.getElem_cons_zero] using aBound
  · simpa only [PhaseNormalization.endpoint, Array.make, List.getElem_cons_succ, List.getElem_cons_zero] using bBound

private theorem integer_fixed_returns (input : Rational) (valid : Valid input)
    (denOne : denominator input = 1) (small : |rationalValue input| ≤ 2) :
    ∃ out : PhaseNormalization.Words, observation.row.fixed input = ok (.Ok out) ∧
      ∀ i : Fin 2, |(PhaseNormalization.endpoint out i).val| ≤ (2 : Int)^56 := by
  obtain ⟨magnitude, magnitudeCall, magnitudeValid, magnitudeNum, magnitudeDen, clear, magnitudeValue⟩ :=
    spec_imp_exists (rational_absolute_value input valid)
  have magnitudeDenOne : denominator magnitude = 1 := magnitudeDen.trans denOne
  have magnitudeAsNum : rationalValue magnitude = (numerator magnitude : ℚ) := by
    simp only [rationalValue, clear, Bool.false_eq_true, reduceIte, one_mul,
      magnitudeDenOne, Nat.cast_one, div_one]
  have magnitudeSmall : numerator magnitude ≤ 2 := by
    have bound : (numerator magnitude : ℚ) ≤ 2 := by rw [← magnitudeAsNum, magnitudeValue]; exact small
    exact_mod_cast bound
  obtain ⟨up, upCall, upValid, upClear, grid, upValue⟩ :=
    integer_ceiling_returns magnitude clear magnitudeDenOne magnitudeSmall
  have denBound : denominator up ≤ QScale := Nat.le_of_dvd (Nat.two_pow_pos _) grid
  have upFraction : (numerator up : ℚ) / denominator up = (numerator magnitude : ℚ) := by
    simpa only [rationalValue, upClear, Bool.false_eq_true, reduceIte, one_mul] using upValue
  have upNum : numerator up = numerator magnitude * denominator up := by
    have positive : (0 : ℚ) < denominator up := by exact_mod_cast upValid
    exact_mod_cast (div_eq_iff positive.ne').mp upFraction
  have numBound : numerator up ≤ 2 * QScale := by rw [upNum]; nlinarith
  have upFits : NarrowParts.Fits up := ⟨suffix_of_capacity _ 2 (numBound.trans_lt (by decide)),
    suffix_of_capacity _ 2 (denBound.trans_lt (by decide))⟩
  obtain ⟨parts, partsCall, partsMeaning⟩ := spec_imp_exists (NarrowParts.narrow_parts_spec up)
  cases parts with
  | none => exact (partsMeaning upFits).elim
  | some parts =>
      rcases parts with ⟨negative, n, d⟩
      have dPositive := NarrowParts.narrow_parts_denominator_pos up negative n d upValid partsCall
      let scale : U128 := 281474976710656#u128
      have scaleValue : scale.val = QScale := rfl
      have scaleCall : (1#u128 <<< observation.row.kernel.FRACTION) = ok scale := by
        rw [observation.row.kernel.FRACTION]
        rfl
      obtain ⟨quotient, quotientCall, quotientValue⟩ := UScalar.div_spec scale dPositive.ne'
      have productValue : n.val * quotient.val = QScale * numerator magnitude := by
        rw [quotientValue, scaleValue]
        have exactGrid := FixedMath.scaled_numerator up n d negative 48 upClear upValid grid partsCall
        rw [upValue] at exactGrid
        exact_mod_cast exactGrid
      have productSmall : n.val * quotient.val ≤ 2 * QScale := by rw [productValue]; nlinarith
      obtain ⟨packed, packedCall, packedMeaning⟩ := spec_imp_exists
        (UScalar.mul_spec (x := n) (y := quotient) (by scalar_tac))
      have checkedCall : U128.checked_mul n quotient = some packed := by
        change UScalar.mul n quotient = ok packed at packedCall
        unfold U128.checked_mul core.num.checked_mul_UScalar
        rw [packedCall]
        rfl
      have packedSmall : packed.val ≤ 2 * QScale := by rw [packedMeaning]; exact productSmall
      obtain ⟨units, castCall, unitsValue⟩ := cast_small_units packed packedSmall
      have unitsNonnegative : 0 ≤ units.val := by rw [unitsValue]; exact Int.natCast_nonneg _
      have unitsSmall : units.val ≤ 2 * (QScale : Int) := by
        rw [unitsValue]
        have bound : Int.ofNat packed.val ≤ Int.ofNat (2 * QScale) := Int.ofNat_le.mpr packedSmall
        exact bound
      obtain ⟨equal, equalCall, _⟩ := spec_imp_exists (rational_eq_spec up magnitude)
      obtain ⟨below, belowCall, belowLower, belowUpper⟩ :
          ∃ below : I128, (if equal then ok units else units - 1#i128) = ok below ∧
            -1 ≤ below.val ∧ below.val ≤ 2 * (QScale : Int) := by
        cases equal with
        | true => exact ⟨units, rfl, by omega, unitsSmall⟩
        | false =>
            obtain ⟨below, belowCall, belowValue⟩ := spec_imp_exists
              (I128.sub_spec (x := units) (y := 1#i128) (by scalar_tac) (by scalar_tac))
            exact ⟨below, belowCall, by scalar_tac, by scalar_tac⟩
      have unitsAbs : |units.val| ≤ (2 : Int)^56 := by
        rw [abs_of_nonneg unitsNonnegative]
        exact unitsSmall.trans (by decide)
      have belowAbs : |below.val| ≤ (2 : Int)^56 :=
        abs_le.mpr ⟨(by decide : -(2 : Int)^56 ≤ -1).trans belowLower, belowUpper.trans (by decide)⟩
      cases sign : input.negative with
      | false =>
          refine ⟨Array.make 2#usize [below, units], ?_, pair_bounded _ _ belowAbs unitsAbs⟩
          unfold observation.row.fixed
          simp only [magnitudeCall, upCall, core.result.Result.Insts.CoreOpsTry.branch,
            bind_tc_ok, partsCall, core.option.Option.ok_or]
          dsimp! only
          rw [scaleCall, bind_tc_ok, quotientCall, bind_tc_ok]
          simp only [lift, checkedCall, core.option.Option.and_then,
            observation.row.fixed.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionI128.call_once,
            castCall, core.result.Result.ok, bind_tc_ok, equalCall, belowCall,
            arithmetic.CertificateRational.is_negative, sign, Bool.false_eq_true, reduceIte]
      | true =>
          obtain ⟨low, lowCall, lowValue⟩ := spec_imp_exists
            (HNeg.hNeg.step units (by rw [IScalar.min_IScalarTy_I128_eq, I128.min_eq]; omega))
          obtain ⟨high, highCall, highValue⟩ := spec_imp_exists
            (HNeg.hNeg.step below (by rw [IScalar.min_IScalarTy_I128_eq, I128.min_eq]; omega))
          have lowAbs : |low.val| ≤ (2 : Int)^56 := by rw [lowValue, abs_neg]; exact unitsAbs
          have highAbs : |high.val| ≤ (2 : Int)^56 := by rw [highValue, abs_neg]; exact belowAbs
          refine ⟨Array.make 2#usize [low, high], ?_, pair_bounded _ _ lowAbs highAbs⟩
          unfold observation.row.fixed
          simp only [magnitudeCall, upCall, core.result.Result.Insts.CoreOpsTry.branch,
            bind_tc_ok, partsCall, core.option.Option.ok_or]
          dsimp! only
          rw [scaleCall, bind_tc_ok, quotientCall, bind_tc_ok]
          simp only [lift, checkedCall, core.option.Option.and_then,
            observation.row.fixed.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionI128.call_once,
            castCall, core.result.Result.ok, bind_tc_ok, equalCall, belowCall,
            arithmetic.CertificateRational.is_negative, sign, reduceIte, lowCall, highCall]


private theorem singleton_integer_returns (mantissa : I128) (small : mantissa.val.natAbs ≤ 2) :
    ∃ out : PhaseNormalization.Words,
      observation.row.fixed_enclosure ⟨⟨mantissa, 0#i32⟩, ⟨mantissa, 0#i32⟩⟩ = ok (.Ok out) ∧
      PhaseNormalization.Contains out (mantissa.val : ℝ) ∧
      ∀ i : Fin 2, |(PhaseNormalization.endpoint out i).val| ≤ (2 : Int)^56 := by
  obtain ⟨input, inputCall, valid, denOne, value⟩ := integer_source_returns mantissa small
  have smallInt : |mantissa.val| ≤ 2 := by
    have bound : (mantissa.val.natAbs : Int) ≤ 2 := by exact_mod_cast small
    simpa only [Int.natCast_natAbs] using bound
  have smallRat : |rationalValue input| ≤ 2 := by rw [value]; exact_mod_cast smallInt
  obtain ⟨fixed, fixedCall, fixedBound⟩ := integer_fixed_returns input valid denOne smallRat
  let lo := PhaseNormalization.endpoint fixed 0
  let hi := PhaseNormalization.endpoint fixed 1
  have loCall : Array.index_usize fixed 0#usize = ok lo := by
    obtain ⟨actual, called, same⟩ := spec_imp_exists
      (Array.index_usize_spec fixed 0#usize (by simp only [Array.length, fixed.length_eq]; decide))
    have actualSame : actual = lo := same
    exact actualSame ▸ called
  have hiCall : Array.index_usize fixed 1#usize = ok hi := by
    obtain ⟨actual, called, same⟩ := spec_imp_exists
      (Array.index_usize_spec fixed 1#usize (by simp only [Array.length, fixed.length_eq]; decide))
    have actualSame : actual = hi := same
    exact actualSame ▸ called
  let out := Array.make 2#usize [lo, hi]
  have called : observation.row.fixed_enclosure ⟨⟨mantissa, 0#i32⟩, ⟨mantissa, 0#i32⟩⟩ = ok (.Ok out) := by
    unfold observation.row.fixed_enclosure dyadic.Enclosure.lower dyadic.Enclosure.upper
    simp only [bind_tc_ok, inputCall, core.result.Result.Insts.CoreOpsTry.branch,
      fixedCall, loCall, hiCall]
    rfl
  refine ⟨out, called, ?_, pair_bounded lo hi (fixedBound 0) (fixedBound 1)⟩
  apply fixed_enclosure_encloses _ _ _ called
  simp only [rawContains, dyadicValue, show (0#i32).val = 0 from rfl, zpow_zero, mul_one,
    Rat.cast_intCast, le_refl, and_self]

def oneAmplitude : Enclosure := ⟨⟨1#i128, 0#i32⟩, ⟨1#i128, 0#i32⟩⟩
def negativeAmplitude : Enclosure := ⟨⟨(-1)#i128, 0#i32⟩, ⟨(-1)#i128, 0#i32⟩⟩
def twoAmplitude : Enclosure := ⟨⟨2#i128, 0#i32⟩, ⟨2#i128, 0#i32⟩⟩

theorem one_fixed_returns : ∃ out : PhaseNormalization.Words,
    observation.row.fixed_enclosure oneAmplitude = ok (.Ok out) ∧
      PhaseNormalization.Contains out 1 ∧
      ∀ i : Fin 2, |(PhaseNormalization.endpoint out i).val| ≤ (2 : Int)^56 := by
  simpa only [oneAmplitude, show (1#i128).val = 1 from rfl, Int.cast_one] using
    singleton_integer_returns 1#i128 (by decide)

theorem negative_fixed_returns : ∃ out : PhaseNormalization.Words,
    observation.row.fixed_enclosure negativeAmplitude = ok (.Ok out) ∧
      PhaseNormalization.Contains out (-1) ∧
      ∀ i : Fin 2, |(PhaseNormalization.endpoint out i).val| ≤ (2 : Int)^56 := by
  simpa only [negativeAmplitude, show ((-1)#i128).val = -1 from rfl, Int.cast_neg, Int.cast_one] using
    singleton_integer_returns (-1)#i128 (by decide)

theorem two_fixed_returns : ∃ out : PhaseNormalization.Words,
    observation.row.fixed_enclosure twoAmplitude = ok (.Ok out) ∧
      PhaseNormalization.Contains out 2 ∧
      ∀ i : Fin 2, |(PhaseNormalization.endpoint out i).val| ≤ (2 : Int)^56 := by
  simpa only [twoAmplitude, show (2#i128).val = 2 from rfl, Int.cast_ofNat] using
    singleton_integer_returns 2#i128 (by decide)

end Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.negative_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.negative_source

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.noncanonical_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.noncanonical_source

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.signed_minimum_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.signed_minimum_source

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.noncanonical_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.noncanonical_enclosure

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.reversed_has_no_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.reversed_has_no_member

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.zero_at_capacity_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.zero_at_capacity_refuses

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.zero_minimum_exponent_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.zero_minimum_exponent_refuses

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.lower_refusal_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.lower_refusal_first

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.zero_maximum_exponent_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.zero_maximum_exponent_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.zero_last_denominator_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.zero_last_denominator_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.positive_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.positive_source

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.one_fixed_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.one_fixed_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.negative_fixed_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.negative_fixed_returns

/-- info: 'Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.two_fixed_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FixedEnclosureRegressions.two_fixed_returns
