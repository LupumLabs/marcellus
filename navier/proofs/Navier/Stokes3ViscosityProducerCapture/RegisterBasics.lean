import Navier.Stokes3ViscosityProducerCapture.LimbOrder

/-! Meanings of the emitted register and rational wrappers used by the viscosity producer. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

theorem register_value_zero_iff {N : Usize} (words : Array U64 N) :
    wordsValue words = 0 ↔ ∀ i : Fin N.val, limb words i = 0#u64 := by
  rw [wordsValue, prefix_zero_iff]
  constructor
  · intro zero i
    have same : limb words i = words.val[i.val]! := by
      simp only [limb, getElem!_pos words.val i.val (by rw [words.length_eq]; exact i.isLt)]
    exact same.trans (zero i.val i.isLt)
  · intro zero i inside
    have inside' : i < words.val.length := by simpa only [words.length_eq] using inside
    have same : words.val[i]! = limb words ⟨i, inside⟩ := by
      simp only [limb, getElem!_pos words.val i inside']
    exact same.trans (zero ⟨i, inside⟩)

/-- The actual forward scan covers every limb, including an empty register. -/
theorem register_is_zero_spec {N : Usize} (r : reference.Register N) :
    reference.Register.is_zero r ⦃ b => b = decide (wordsValue r.limbs = 0) ⦄ := by
  unfold reference.Register.is_zero reference.Register.is_zero_loop
  apply loop.spec_decr_nat
    (measure := fun index : Usize => N.val - index.val)
    (inv := fun index => index.val ≤ N.val ∧
      ∀ j : Fin N.val, j.val < index.val → limb r.limbs j = 0#u64)
    (post := fun b => b = decide (wordsValue r.limbs = 0))
    (body := fun index => reference.Register.is_zero_loop.body r index)
    (x := 0#usize)
  · intro index invariant
    obtain ⟨bounded, priorZero⟩ := invariant
    unfold reference.Register.is_zero_loop.body
    by_cases active : index < N
    · have inside : index.val < N.val := by scalar_tac
      have read := limb_read r.limbs index inside
      simp only [if_pos active, read, bind_tc_ok, bne_iff_ne]
      split
      · rename_i nonzeroLimb
        have nonzero : wordsValue r.limbs ≠ 0 := by
          intro allZero
          exact nonzeroLimb ((register_value_zero_iff r.limbs).mp allZero ⟨index.val, inside⟩)
        simp only [spec_ok]
        exact (decide_eq_false_iff_not.mpr nonzero).symm
      · rename_i notNonzero
        have zero : limb r.limbs ⟨index.val, inside⟩ = 0#u64 := not_not.mp notNonzero
        obtain ⟨next, call, increment⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by
            have capacity := N.hBounds
            scalar_tac))
        simp only [call, bind_tc_ok, spec_ok]
        refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
        intro k before
        by_cases same : k.val = index.val
        · have sameIndex : k = ⟨index.val, inside⟩ := Fin.ext same
          simpa only [sameIndex] using zero
        · have different : k.val ≠ index.val := same
          exact priorZero k (by scalar_tac)
    · have finished : index.val = N.val := by scalar_tac
      have allZero : wordsValue r.limbs = 0 :=
        (register_value_zero_iff r.limbs).mpr (fun j => priorZero j (by scalar_tac))
      simp only [if_neg active, spec_ok, allZero, decide_true]
  · refine ⟨by scalar_tac, ?_⟩
    intro j before
    change j.val < 0 at before
    omega

theorem register_is_zero_successful {N : Usize} (r : reference.Register N) (out : Bool)
    (called : reference.Register.is_zero r = ok out) :
    out = decide (wordsValue r.limbs = 0) := by
  obtain ⟨out', call, meaning⟩ := spec_imp_exists (register_is_zero_spec r)
  rw [called] at call
  simpa only [Result.ok.inj call] using meaning

theorem nonzero_new_spec {N : Usize} (r : reference.Register N) :
    reference.NonZeroRegister.new r
      ⦃ out => out = (if wordsValue r.limbs = 0 then none else some r) ⦄ := by
  obtain ⟨out, call, meaning⟩ := spec_imp_exists (register_is_zero_spec r)
  unfold reference.NonZeroRegister.new
  simp only [call, bind_tc_ok, meaning, decide_eq_true_eq]
  split <;> simp [spec_ok, *]

theorem nonzero_new_some {N : Usize} (r out : reference.Register N)
    (called : reference.NonZeroRegister.new r = ok (some out)) :
    out = r ∧ 0 < wordsValue r.limbs := by
  obtain ⟨result, call, meaning⟩ := spec_imp_exists (nonzero_new_spec r)
  rw [called] at call
  have resultSame := Result.ok.inj call
  rw [← resultSame] at meaning
  split at meaning
  · contradiction
  · exact ⟨Option.some.inj meaning, Nat.pos_of_ne_zero (by assumption)⟩

theorem register_clone_spec {N : Usize} (r : reference.Register N) :
    reference.Register.Insts.CoreCloneClone.clone r ⦃ out => out = r ⦄ := by
  obtain ⟨words, call, meaning⟩ := spec_imp_exists
    (core.array.CloneArray.clone_spec core.clone.CloneU64 r.limbs (by intros; rfl))
  unfold reference.Register.Insts.CoreCloneClone.clone
  simp only [call, bind_tc_ok, spec_ok]
  rw [← meaning]

theorem nonzero_clone_spec {N : Usize} (r : reference.NonZeroRegister N) :
    reference.NonZeroRegister.Insts.CoreCloneClone.clone r ⦃ out => out = r ⦄ := by
  unfold reference.NonZeroRegister.Insts.CoreCloneClone.clone
  apply spec_bind (register_clone_spec r)
  intro out same
  simpa only [spec_ok] using same

theorem rational_clone_spec (r : Rational) :
    CertificateRational.Insts.CoreCloneClone.clone r ⦃ out => out = r ⦄ := by
  obtain ⟨num, numCall, numSame⟩ := spec_imp_exists (register_clone_spec r.numerator)
  obtain ⟨den, denCall, denSame⟩ := spec_imp_exists (nonzero_clone_spec r.denominator)
  unfold CertificateRational.Insts.CoreCloneClone.clone
  simp only [lift, core.clone.impls.CloneBool.clone, bind_tc_ok, numCall, denCall, spec_ok]
  rw [numSame, denSame]

theorem rational_is_negative_spec (r : Rational) :
    CertificateRational.is_negative r ⦃ out => out = r.negative ⦄ := by
  simp only [CertificateRational.is_negative, spec_ok]

theorem rational_is_zero_spec (r : Rational) :
    CertificateRational.is_zero r ⦃ out => out = decide (numerator r = 0) ⦄ :=
  register_is_zero_spec r.numerator

theorem rational_num (r : Rational) : CertificateRational.num r = ok r.numerator.limbs := rfl

theorem rational_den (r : Rational) : CertificateRational.den r = ok r.denominator.limbs := rfl

theorem rational_absolute_spec (r : Rational) :
    CertificateRational.absolute r ⦃ out => out = { r with negative := false } ⦄ := by
  obtain ⟨out, call, same⟩ := spec_imp_exists (rational_clone_spec r)
  unfold CertificateRational.absolute
  simp only [call, bind_tc_ok, same, spec_ok]

theorem rational_absolute_value (r : Rational) (valid : Valid r) :
    CertificateRational.absolute r
      ⦃ out => Valid out ∧ numerator out = numerator r ∧ denominator out = denominator r ∧
        out.negative = false ∧ rationalValue out = |rationalValue r| ⦄ := by
  apply spec_mono (rational_absolute_spec r)
  intro out same
  subst out
  refine ⟨valid, rfl, rfl, rfl, ?_⟩
  have nonnegative : 0 ≤ (numerator r : ℚ) / (denominator r : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have cleared : rationalValue { r with negative := false } =
      (numerator r : ℚ) / (denominator r : ℚ) := by
    simp [rationalValue, numerator, denominator]
  rw [cleared]
  cases sign : r.negative
  · simp [rationalValue, sign, abs_of_nonneg nonnegative]
  · simp only [rationalValue, sign, reduceIte, neg_one_mul]
    rw [neg_div, abs_neg, abs_of_nonneg nonnegative]

/-- The concrete array equality compares the actual unsigned limbs. -/
theorem register_eq_spec {N : Usize} (r s : reference.Register N) :
    reference.Register.Insts.CoreCmpPartialEqRegister.eq r s ⦃ out => out ↔ r = s ⦄ := by
  have arraySpec := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64
    r.limbs.to_slice s.limbs.to_slice
    (by intro x y; simp [core.cmp.impls.PartialEqU64.ne])
  apply spec_mono arraySpec
  intro out meaning
  rw [Slice.eq_iff] at meaning
  exact meaning.trans (by
    constructor
    · intro same
      have limbsSame : r.limbs = s.limbs := Subtype.ext same
      cases r
      cases s
      cases limbsSame
      rfl
    · intro same
      rw [same])

theorem nonzero_eq_spec {N : Usize} (r s : reference.NonZeroRegister N) :
    reference.NonZeroRegister.Insts.CoreCmpPartialEqNonZeroRegister.eq r s
      ⦃ out => out ↔ r = s ⦄ :=
  register_eq_spec r s

/-- This is structural equality, without a canonical-form or denominator premise. -/
theorem rational_eq_spec (r s : Rational) :
    CertificateRational.Insts.CoreCmpPartialEqCertificateRational.eq r s
      ⦃ out => out ↔ r = s ⦄ := by
  unfold CertificateRational.Insts.CoreCmpPartialEqCertificateRational.eq
  by_cases signs : r.negative = s.negative
  · simp only [if_pos signs]
    apply spec_bind (register_eq_spec r.numerator s.numerator)
    intro sameNum numMeaning
    cases sameNum
    · simp only [Bool.false_eq_true, reduceIte, spec_ok]
      constructor
      · intro impossible
        contradiction
      · intro same
        have sameNumerator := congrArg CertificateRational.numerator same
        have impossible := numMeaning.mpr sameNumerator
        contradiction
    · simp only [reduceIte]
      apply spec_mono (nonzero_eq_spec r.denominator s.denominator)
      intro out denMeaning
      constructor
      · intro holds
        have nums := numMeaning.mp rfl
        have dens := denMeaning.mp holds
        cases r
        cases s
        cases signs
        cases nums
        cases dens
        rfl
      · intro same
        exact denMeaning.mpr (congrArg CertificateRational.denominator same)
  · simp only [if_neg signs, spec_ok]
    constructor
    · intro impossible
      contradiction
    · intro same
      exact False.elim (signs (congrArg CertificateRational.negative same))

theorem rational_eq_true (r s : Rational)
    (called : CertificateRational.Insts.CoreCmpPartialEqCertificateRational.eq r s = ok true) :
    r = s := by
  obtain ⟨out, call, meaning⟩ := spec_imp_exists (rational_eq_spec r s)
  rw [called] at call
  have outTrue : out = true := (Result.ok.inj call).symm
  exact meaning.mp outTrue

theorem rational_eq_true_value (r s : Rational)
    (called : CertificateRational.Insts.CoreCmpPartialEqCertificateRational.eq r s = ok true) :
    rationalValue r = rationalValue s :=
  congrArg rationalValue (rational_eq_true r s called)

namespace RegisterControls

theorem empty_is_zero (r : reference.Register 0#usize) :
    reference.Register.is_zero r = ok true := by
  obtain ⟨out, call, meaning⟩ := spec_imp_exists (register_is_zero_spec r)
  have zero : wordsValue r.limbs = 0 := rfl
  simpa only [zero, decide_true, meaning] using call

theorem empty_has_no_nonzero (r : reference.Register 0#usize) :
    reference.NonZeroRegister.new r = ok none := by
  unfold reference.NonZeroRegister.new
  simp only [empty_is_zero r, bind_tc_ok, reduceIte]

def singleFive : reference.Register 1#usize := { limbs := ⟨[5#u64], by decide⟩ }

theorem single_five_nonzero :
    reference.NonZeroRegister.new singleFive = ok (some singleFive) ∧
      wordsValue singleFive.limbs = 5 := by
  have exactValue : wordsValue singleFive.limbs = 5 := rfl
  obtain ⟨out, call, meaning⟩ := spec_imp_exists (nonzero_new_spec singleFive)
  have same : out = some singleFive := by simpa only [exactValue, Nat.reduceEqDiff, if_false] using meaning
  exact ⟨by simpa only [same] using call, exactValue⟩

/-- Equal numerical zeros need not pass the actual structural comparison. -/
theorem zero_sign_is_not_normalization (r : Rational) (zero : numerator r = 0) :
    rationalValue { r with negative := true } = rationalValue { r with negative := false } ∧
      CertificateRational.Insts.CoreCmpPartialEqCertificateRational.eq
        { r with negative := true } { r with negative := false } = ok false := by
  constructor
  · have numTrue : numerator { r with negative := true } = 0 := zero
    have numFalse : numerator { r with negative := false } = 0 := zero
    simp only [rationalValue, numTrue, numFalse, Nat.cast_zero, mul_zero, zero_div]
  · rfl

end RegisterControls

/-- info: 'Navier.Stokes3ViscosityProducerCapture.register_value_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms register_value_zero_iff

/-- info: 'Navier.Stokes3ViscosityProducerCapture.register_is_zero_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms register_is_zero_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.register_is_zero_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms register_is_zero_successful

/-- info: 'Navier.Stokes3ViscosityProducerCapture.nonzero_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonzero_new_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.nonzero_new_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonzero_new_some

/-- info: 'Navier.Stokes3ViscosityProducerCapture.register_clone_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms register_clone_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.nonzero_clone_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonzero_clone_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.rational_clone_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_clone_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.rational_is_negative_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_is_negative_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.rational_is_zero_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_is_zero_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.rational_num' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_num

/-- info: 'Navier.Stokes3ViscosityProducerCapture.rational_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_den

/-- info: 'Navier.Stokes3ViscosityProducerCapture.rational_absolute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_absolute_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.rational_absolute_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_absolute_value

/-- info: 'Navier.Stokes3ViscosityProducerCapture.register_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms register_eq_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.nonzero_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonzero_eq_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.rational_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_eq_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.rational_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_eq_true

/-- info: 'Navier.Stokes3ViscosityProducerCapture.rational_eq_true_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rational_eq_true_value

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RegisterControls.empty_is_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RegisterControls.empty_is_zero

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RegisterControls.empty_has_no_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RegisterControls.empty_has_no_nonzero

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RegisterControls.single_five_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RegisterControls.single_five_nonzero

/-- info: 'Navier.Stokes3ViscosityProducerCapture.RegisterControls.zero_sign_is_not_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RegisterControls.zero_sign_is_not_normalization

end Navier.Stokes3ViscosityProducerCapture
