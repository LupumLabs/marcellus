import Navier.Stokes3ViscosityProducerCapture.LimbBasics

/-! Source contact for the two-limb rational conversion. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture.NarrowParts

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

private theorem length_le_two_iff {words : Words} {n : Usize} (meaning : LengthMeaning words n) :
    n.val ≤ 2 ↔ ZeroSuffix words 2 := by
  obtain ⟨bounded, suffix, last⟩ := meaning
  constructor
  · intro small j after
    exact suffix j (small.trans after)
  · intro zero
    by_contra! large
    let j : Fin 160 := ⟨n.val - 1, by omega⟩
    exact last j (by dsimp [j]; omega) (zero j (by dsimp [j]; omega))

private theorem value_of_zero_suffix (words : Words) (start finish : ℕ) (ordered : start ≤ finish)
    (bounded : finish ≤ 160) (suffix : ZeroSuffix words start) :
    value words.val finish = value words.val start := by
  induction finish with
  | zero =>
      have same : start = 0 := by omega
      rw [same]
  | succ finish ih =>
      by_cases same : start = finish + 1
      · rw [same]
      · let j : Fin 160 := ⟨finish, by omega⟩
        have zero := suffix j (show start ≤ finish by omega)
        have split := value_array_succ words j
        change value words.val (finish + 1) = value words.val finish +
          (limb words j).val * radix ^ finish at split
        rw [zero] at split
        simp [split, ih (by omega) (by omega)]

private theorem two_words (lo hi : U64) :
    ∃ shifted, (core.convert.num.FromU128U64.from hi <<< 64#i32) = ok shifted ∧
      ((core.convert.num.FromU128U64.from lo) ||| shifted).val = lo.val + hi.val * radix := by
  obtain ⟨shifted, called, exactValue, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec (core.convert.num.FromU128U64.from hi) 64#i32 (by decide) (by decide))
  have low : lo.val < 2 ^ 64 := lo.hBounds
  have high : hi.val < 2 ^ 64 := hi.hBounds
  have shiftedFits : hi.val * radix < 2 ^ 128 := by
    have bound := Nat.mul_lt_mul_of_pos_right high (by decide : 0 < radix)
    simpa only [radix, ← pow_add] using bound
  have shiftedExact : shifted.val = hi.val * radix := by
    have value : shifted.val = (hi.val * radix) % 2 ^ 128 := by
      simpa [core.convert.num.FromU128U64.from_val_eq, Nat.shiftLeft_eq, U128.size, U128.numBits, radix]
        using exactValue
    exact value.trans (Nat.mod_eq_of_lt shiftedFits)
  refine ⟨shifted, called, ?_⟩
  simp only [UScalar.val_or, core.convert.num.FromU128U64.from_val_eq, shiftedExact]
  simpa only [radix, Nat.mul_comm, Nat.add_comm, Nat.or_comm] using
    (Nat.two_pow_add_eq_or_of_lt low hi.val).symm

/-- The actual helper returns `none` precisely on a nonzero high word. Its
successful value is the full register magnitude. -/
theorem narrow_spec (words : Words) :
    CertificateRational.narrow_parts.narrow words ⦃ result =>
      match result with
      | none => ¬ ZeroSuffix words 2
      | some packed => ZeroSuffix words 2 ∧ packed.val = wordsValue words ⦄ := by
  obtain ⟨n, called, meaning⟩ := spec_imp_exists (length_spec words)
  have check : n ≤ 2#usize ↔ ZeroSuffix words 2 := (UScalar.le_equiv _ _).trans (length_le_two_iff meaning)
  rw [CertificateRational.narrow_parts.narrow, called, bind_tc_ok]
  by_cases small : n ≤ 2#usize
  · have zero := check.mp small
    let lo : Fin 160 := 0
    let hi : Fin 160 := 1
    have readLo : Array.index_usize words 0#usize = ok (limb words lo) := limb_read words _ (by decide)
    have readHi : Array.index_usize words 1#usize = ok (limb words hi) := limb_read words _ (by decide)
    obtain ⟨shifted, shiftCall, packedValue⟩ := two_words (limb words lo) (limb words hi)
    simp only [if_pos small, readLo, readHi, lift, bind_tc_ok, shiftCall, spec_ok]
    refine ⟨zero, packedValue.trans ?_⟩
    have total := value_of_zero_suffix words 2 160 (by decide) le_rfl zero
    have first := value_array_succ words lo
    have second := value_array_succ words hi
    change value words.val 1 = value words.val 0 + (limb words lo).val * radix ^ 0 at first
    change value words.val 2 = value words.val 1 + (limb words hi).val * radix ^ 1 at second
    rw [show wordsValue words = value words.val 160 from rfl, total, second, first]
    simp [value_zero]
  · simp only [if_neg small, spec_ok]
    exact fun zero => small (check.mpr zero)

abbrev Fits (r : CertificateRational) : Prop :=
  ZeroSuffix r.numerator.limbs 2 ∧ ZeroSuffix r.denominator.limbs 2

/-- Both stored magnitudes are checked in order, and the emitted sign is preserved. -/
theorem narrow_parts_spec (r : CertificateRational) : r.narrow_parts ⦃ result =>
    match result with
    | none => ¬ Fits r
    | some (negative, numerator, denominator) =>
      Fits r ∧ negative = r.negative ∧ numerator.val = wordsValue r.numerator.limbs ∧
        denominator.val = wordsValue r.denominator.limbs ⦄ := by
  obtain ⟨numerator, called, numeratorMeaning⟩ := spec_imp_exists (narrow_spec r.numerator.limbs)
  unfold CertificateRational.narrow_parts
  simp only [CertificateRational.num, reference.Register.impl.limbs, bind_tc_ok, called]
  cases numerator with
  | none =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
      exact fun fit => numeratorMeaning fit.1
  | some numerator =>
      obtain ⟨denominator, called, denominatorMeaning⟩ := spec_imp_exists (narrow_spec r.denominator.limbs)
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
        CertificateRational.den, reference.NonZeroRegister.register, reference.Register.impl.limbs, called]
      cases denominator with
      | none =>
          simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
          exact fun fit => denominatorMeaning fit.2
      | some denominator =>
          simp only [spec_ok]
          exact ⟨⟨numeratorMeaning.1, denominatorMeaning.1⟩, trivial, numeratorMeaning.2, denominatorMeaning.2⟩

/-- The emitted call has a successful payload exactly when both high tails vanish. -/
theorem narrow_parts_some_iff (r : CertificateRational) :
    (∃ negative n d, r.narrow_parts = ok (some (negative, n, d))) ↔ Fits r := by
  obtain ⟨result, called, meaning⟩ := spec_imp_exists (narrow_parts_spec r)
  rw [called]
  cases result with
  | none => simp [meaning]
  | some parts =>
      obtain ⟨negative, n, d⟩ := parts
      exact ⟨fun _ => meaning.1, fun _ => ⟨negative, n, d, rfl⟩⟩

/-- A successful return has a positive denominator if the stored register has
that invariant. The emitted wrapper is a transparent alias. -/
theorem narrow_parts_denominator_pos (r : CertificateRational) (negative : Bool) (n d : U128)
    (positive : 0 < wordsValue r.denominator.limbs) (called : r.narrow_parts = ok (some (negative, n, d))) :
    0 < d.val := by
  have meaning := narrow_parts_spec r
  rw [called, spec_ok] at meaning
  exact meaning.2.2.2 ▸ positive

end Navier.Stokes3ViscosityProducerCapture.NarrowParts

/-- info: 'Navier.Stokes3ViscosityProducerCapture.length_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.length_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.NarrowParts.narrow_parts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.NarrowParts.narrow_parts_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.NarrowParts.narrow_parts_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.NarrowParts.narrow_parts_some_iff

/-- info: 'Navier.Stokes3ViscosityProducerCapture.NarrowParts.narrow_parts_denominator_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.NarrowParts.narrow_parts_denominator_pos
