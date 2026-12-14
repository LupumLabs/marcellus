import Navier.Arithmetic.Magnitude
import Navier.Arithmetic.EncodingRound
import Navier.Semantics.MagnitudeRounding

/-! Automatic scale selection and one rounding of the exact binary64-product lattice. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.encoding
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic.Encoding
open Navier.SourceProofs.Accumulation (value_set_weight)
open Navier.SourceProofs.Tolerance (value_repeat_zero)
open Navier.Semantics.BinaryEncoding Navier.Semantics.MagnitudeRounding

namespace Navier.SourceProofs.Arithmetic.ProductRounding

private theorem flatten_spec (number : Nat) (position : Option reference.BitPosition)
    (classified : HighestBit number 66 position) :
    (match position with
      | none => ok 0#usize
      | some position => do
          let limb ← 64#usize * position.limb
          let bit ← lift (UScalar.cast .Usize position.bit)
          limb + bit) ⦃ highest => highest.val < 4224 ∧ Magnitude number highest.val ⦄ := by
  cases position with
  | none =>
    simp only [spec_ok]
    exact ⟨by decide, Or.inl ⟨classified, rfl⟩⟩
  | some position =>
    obtain ⟨limb_bound, bit_bound, lower, upper⟩ := classified
    have cast_value : (UScalar.cast .Usize position.bit).val = position.bit.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      scalar_tac
    obtain ⟨limb, multiplied, limb_value⟩ := spec_imp_exists
      (Std.Usize.mul_spec (x := 64#usize) (y := position.limb) (by scalar_tac))
    obtain ⟨highest, added, highest_value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := limb) (y := UScalar.cast .Usize position.bit) (by scalar_tac))
    have exact_highest : highest.val = 64 * position.limb.val + position.bit.val := by scalar_tac
    simp only [multiplied, bind_tc_ok, lift, added, spec_ok]
    exact ⟨by omega, Or.inr (by simpa only [exact_highest] using And.intro lower upper)⟩

private theorem minimum_spec (source : BinaryFormat) :
    ∃ minimum : Std.Usize,
      (match source with | .Binary32 => ok 1999#usize | .Binary64 => ok 1074#usize) = ok minimum ∧
      minimum.val = minimumShift (format source) ∧ minimum.val ≤ 1999 := by
  cases source
  · exact ⟨1999#usize, rfl, rfl, by decide⟩
  · exact ⟨1074#usize, rfl, rfl, by decide⟩

private theorem power_register (shift : Std.Usize) (bounded : shift.val < 4224) :
    (do
      let bit ← shift % 64#usize
      let limb ← shift / 64#usize
      let mask ← 1#u64 <<< bit
      let words ← Array.update (reference.Register.ZERO 66#usize).limbs limb mask
      ok (⟨words⟩ : reference.Register 66#usize)) ⦃ divisor =>
      denote divisor = 2 ^ shift.val ⦄ := by
  obtain ⟨bit, remainder, bit_value⟩ := spec_imp_exists
    (Std.Usize.rem_spec shift (y := 64#usize) (by decide))
  obtain ⟨limb, divided, limb_value⟩ := spec_imp_exists
    (Std.Usize.div_spec shift (y := 64#usize) (by decide))
  have bit_nat : bit.val = shift.val % 64 := by simpa using bit_value
  have limb_nat : limb.val = shift.val / 64 := by simpa using limb_value
  have small : bit.val < 64 := by omega
  have within : limb.val < 66 := by omega
  obtain ⟨mask, shifted, mask_value, _⟩ := spec_imp_exists
    (Std.U64.ShiftLeft_spec 1#u64 bit small)
  have mask_nat : mask.val = 2 ^ bit.val := by
    simp only [Nat.shiftLeft_eq, U64.size, U64.numBits] at mask_value
    change mask.val = 1 * 2 ^ bit.val % 2 ^ 64 at mask_value
    rw [one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) small)] at mask_value
    exact mask_value
  obtain ⟨words, updated, words_value⟩ := spec_imp_exists
    (Array.update_spec (Array.repeat 66#usize 0#u64) limb mask (by simpa using within))
  subst words
  simp only [remainder, bind_tc_ok, divided, shifted, reference.Register.ZERO, updated, spec_ok]
  have all_zero := value_repeat_zero (N := 66#usize) 66 (Nat.le_refl _)
  have old := (value_zero_iff _ _).mp all_zero limb.val within
  have changed := value_set_weight (Array.repeat 66#usize 0#u64) limb mask 66
    (by simpa using within) (Nat.le_refl _)
  rw [all_zero, old, zero_mul, add_zero, zero_add] at changed
  change denote (⟨(Array.repeat 66#usize 0#u64).set limb mask⟩ : reference.Register 66#usize) = _ at changed
  rw [changed, mask_nat, radix, ← pow_mul, ← pow_add, bit_nat, limb_nat]
  congr 1
  omega

private theorem low_word {N : Std.Usize} (register : reference.Register N)
    (width : 0 < N.val) (small : denote register < radix) :
    Array.index_usize register.limbs 0#usize ⦃ word => word.val = denote register ⦄ := by
  obtain ⟨word, read, read_value⟩ := spec_imp_exists
    (Array.index_usize_spec register.limbs 0#usize (by simpa using width))
  have digit := value_digit register.limbs.val N.val 0
  simp only [pow_zero, Nat.div_one, if_pos width] at digit
  have within : 0 < register.limbs.val.length := by simpa using width
  have word_value : word.val = register.limbs.val[0]!.val := by
    rw [getElem!_pos register.limbs.val 0 within]
    simpa using congrArg UScalar.val read_value
  have exact_word : denote register % radix = word.val := digit.trans word_value.symm
  rw [Nat.mod_eq_of_lt small] at exact_word
  rw [read]
  exact exact_word.symm

theorem round_product_units_spec (source : BinaryFormat) (sign : Sign)
    (numerator : reference.Register 66#usize) :
    ∃ word, BinaryFormat.round_product_units source sign numerator = ok word ∧
      wordFormat word = format source ∧
      Rounded (format source) (negative sign) (denote numerator) (wordBits word) := by
  obtain ⟨fraction_bits, max_scale, parameters, fraction_value, maximum, fraction_bound⟩ := parameters_spec source
  obtain ⟨minimum, minimum_call, minimum_value, minimum_bound⟩ := minimum_spec source
  obtain ⟨position, scanned, classified⟩ := spec_imp_exists (highest_bit_spec numerator)
  obtain ⟨highest, flattened, highest_bound, magnitude⟩ := spec_imp_exists
    (flatten_spec (denote numerator) position classified)
  have fraction_cast : (UScalar.cast .Usize fraction_bits).val = fraction_bits.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    scalar_tac
  obtain ⟨floor, floor_call, floor_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := minimum) (y := UScalar.cast .Usize fraction_bits) (by scalar_tac))
  have floor_nat : floor.val = normalFloor (format source) := by
    unfold normalFloor
    scalar_tac
  have max_bound : max_scale.val ≤ 2045 := by
    rw [maximum]; cases source <;> norm_num [format, Format.maxScale]
  have maximum_cast : (core.convert.num.FromUsizeU16.from max_scale).val = max_scale.val := by scalar_tac
  obtain ⟨limit, limit_call, limit_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := floor) (y := core.convert.num.FromUsizeU16.from max_scale) (by scalar_tac))
  have limit_nat : limit.val = normalFloor (format source) + (format source).maxScale := by scalar_tac
  have prelude : BinaryFormat.round_product_units source sign numerator = (do
      if highest > limit then
        let carry ← 2#u64 <<< fraction_bits
        LatticePoint.encode ⟨⟨source, max_scale⟩, carry⟩ sign
      else
        let selected ← lift (core.num.Usize.saturating_sub highest floor)
        let shift ← minimum + selected
        let bit ← shift % 64#usize
        let limb ← shift / 64#usize
        let mask ← 1#u64 <<< bit
        let words ← Array.update (reference.Register.ZERO 66#usize).limbs limb mask
        let rounded ← reference.Register.div_round_ties_even numerator ⟨words⟩
        let selected16 ← lift (UScalar.cast .U16 selected)
        let low ← Array.index_usize rounded.limbs 0#usize
        LatticePoint.encode ⟨⟨source, selected16⟩, low⟩ sign) := by
    unfold BinaryFormat.round_product_units
    simp! only [parameters, bind_tc_ok]
    cases source <;> dsimp only at minimum_call ⊢
    all_goals
      have same := Result.ok.inj minimum_call
      subst minimum
      rw [bind_tc_ok, scanned, bind_tc_ok]
      cases position <;> dsimp only at flattened ⊢
      all_goals
        rw [flattened, bind_tc_ok]
        simp only [lift, bind_tc_ok, floor_call, limit_call]
  rw [prelude]
  by_cases outside : highest > limit
  · have above : highest.val > normalFloor (format source) + (format source).maxScale := by scalar_tac
    obtain ⟨carry, shifted, carry_value, _⟩ := spec_imp_exists
      (Std.U64.ShiftLeft_spec 2#u64 fraction_bits (by omega))
    have carry_nat : carry.val = 2 * (format source).hidden := by
      simp only [Nat.shiftLeft_eq, U64.size, U64.numBits] at carry_value
      change carry.val = 2 * 2 ^ fraction_bits.val % 2 ^ 64 at carry_value
      have bound : 2 * 2 ^ fraction_bits.val < 2 ^ 64 := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) fraction_bound
        norm_num at this ⊢
        omega
      rw [Nat.mod_eq_of_lt bound, fraction_value] at carry_value
      exact carry_value
    have valid : PointValid ⟨⟨source, max_scale⟩, carry⟩ := by
      change Valid (format source) max_scale.val carry.val
      rw [maximum, carry_nat]
      exact ⟨Nat.le_refl _, Nat.le_refl _, Or.inr (by omega)⟩
    obtain ⟨word, encoded_call, encoded⟩ := encode_spec ⟨⟨source, max_scale⟩, carry⟩ sign valid
    refine ⟨word, by simp only [if_pos outside, shifted, bind_tc_ok, encoded_call], encoded.1, ?_⟩
    refine ⟨highest.val, magnitude, ?_⟩
    rw [if_pos above]
    simpa only [maximum, carry_nat] using encoded.2
  · have within : highest.val ≤ normalFloor (format source) + (format source).maxScale := by scalar_tac
    let selected := core.num.Usize.saturating_sub highest floor
    have selected_value : selected.val = scale (format source) highest.val := by
      change (BitVec.ofNat UScalarTy.Usize.numBits (max 0 (highest.val - floor.val))).toNat = _
      rw [BitVec.toNat_ofNat, Nat.zero_max, Nat.mod_eq_of_lt]
      · rw [floor_nat]; rfl
      · exact lt_of_le_of_lt (Nat.sub_le _ _) highest.hBounds
    have selected_bound : selected.val ≤ (format source).maxScale := by
      rw [selected_value, scale]
      omega
    have shift_bound : minimum.val + selected.val < 4224 := by
      rw [minimum_value]
      cases source <;> norm_num [format, minimumShift, Format.maxScale] at selected_bound ⊢ <;> omega
    obtain ⟨shift, shift_call, shift_value⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := minimum) (y := selected) (by scalar_tac))
    have shift_nat : shift.val = minimumShift (format source) + scale (format source) highest.val := by scalar_tac
    have shift_small : shift.val < 4224 := by scalar_tac
    obtain ⟨divisor, powered, divisor_value⟩ := spec_imp_exists (power_register shift shift_small)
    have exact_divisor : denote divisor = denominator (format source) highest.val := by
      rw [divisor_value, shift_nat]; rfl
    obtain ⟨rounded, rounded_call, nearest⟩ := div_round_ties_even_exact numerator divisor (by
      rw [divisor_value]; exact Nat.two_pow_pos _)
    have rounded_valid := rounded_valid magnitude within (by simpa only [exact_divisor] using nearest)
    have small : denote rounded < radix := by
      have bound := rounded_valid.2.1
      have limit : 2 * (format source).hidden < radix := by
        cases source <;> norm_num [format, Format.hidden, Format.fractionBits, radix]
      omega
    obtain ⟨low, low_call, low_value⟩ := spec_imp_exists (low_word rounded (by decide) small)
    have selected_cast : (UScalar.cast .U16 selected).val = selected.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      have maximum_small : (format source).maxScale ≤ 2045 := by
        cases source <;> norm_num [format, Format.maxScale]
      scalar_tac
    have valid : PointValid ⟨⟨source, UScalar.cast .U16 selected⟩, low⟩ := by
      change Valid (format source) (UScalar.cast .U16 selected).val low.val
      simpa only [selected_cast, selected_value, low_value] using rounded_valid
    obtain ⟨word, encoded_call, encoded⟩ := encode_spec ⟨⟨source, UScalar.cast .U16 selected⟩, low⟩ sign valid
    refine ⟨word, ?_, encoded.1, ?_⟩
    · rw [if_neg outside]
      simp only [lift, bind_tc_ok]
      change (do
        let shift ← minimum + selected
        let bit ← shift % 64#usize
        let limb ← shift / 64#usize
        let mask ← 1#u64 <<< bit
        let words ← Array.update (reference.Register.ZERO 66#usize).limbs limb mask
        let rounded ← reference.Register.div_round_ties_even numerator ⟨words⟩
        let low ← Array.index_usize rounded.limbs 0#usize
        LatticePoint.encode ⟨⟨source, UScalar.cast .U16 selected⟩, low⟩ sign) = _
      rw [shift_call, bind_tc_ok]
      have composed := congrArg (fun input : Result (reference.Register 66#usize) => do
        let divisor ← input
        let rounded ← reference.Register.div_round_ties_even numerator divisor
        let low ← Array.index_usize rounded.limbs 0#usize
        LatticePoint.encode ⟨⟨source, UScalar.cast .U16 selected⟩, low⟩ sign) powered
      simpa only [bind_assoc, bind_tc_ok, rounded_call, low_call, encoded_call] using composed
    · refine ⟨highest.val, magnitude, ?_⟩
      rw [if_neg (by omega)]
      refine ⟨denote rounded, by simpa only [exact_divisor] using nearest, ?_⟩
      simpa only [selected_cast, selected_value, low_value] using encoded.2

private theorem returned_spec (source : BinaryFormat) (sign : Sign)
    (numerator : reference.Register 66#usize) (word : BinaryWord)
    (actual : BinaryFormat.round_product_units source sign numerator = ok word) :
    Rounded (format source) (negative sign) (denote numerator) (wordBits word) := by
  obtain ⟨result, called, _, rounded⟩ := round_product_units_spec source sign numerator
  have same := Result.ok.inj (called.symm.trans actual)
  subst result
  exact rounded

theorem round_product_units_nearest (source : BinaryFormat) (sign : Sign)
    (numerator : reference.Register 66#usize) (word : BinaryWord) (output other other_output : Nat)
    (actual : BinaryFormat.round_product_units source sign numerator = ok word)
    (finite : decode (format source) (wordBits word % (format source).signBit) = some output)
    (other_finite : decode (format source) other = some other_output) :
    Nat.dist (denote numerator) (output * 2 ^ minimumShift (format source)) ≤
      Nat.dist (denote numerator) (other_output * 2 ^ minimumShift (format source)) :=
  finite_nearest_word (returned_spec source sign numerator word actual) finite other_finite

theorem round_product_units_overflow (source : BinaryFormat) (sign : Sign)
    (numerator : reference.Register 66#usize) (word : BinaryWord)
    (actual : BinaryFormat.round_product_units source sign numerator = ok word) :
    wordBits word % (format source).signBit = (format source).infinity ↔
      OverflowMagnitude (format source) (denote numerator) :=
  rounded_overflow_iff (returned_spec source sign numerator word actual)

theorem round_product_units_range (source : BinaryFormat) (sign : Sign)
    (numerator : reference.Register 66#usize) (word : BinaryWord)
    (actual : BinaryFormat.round_product_units source sign numerator = ok word) :
    wordBits word % (format source).signBit ≤ (format source).infinity :=
  rounded_range (returned_spec source sign numerator word actual)

end Navier.SourceProofs.Arithmetic.ProductRounding

/-- info: 'Navier.SourceProofs.Arithmetic.ProductRounding.round_product_units_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProductRounding.round_product_units_spec

/-- info: 'Navier.SourceProofs.Arithmetic.ProductRounding.round_product_units_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProductRounding.round_product_units_nearest

/-- info: 'Navier.SourceProofs.Arithmetic.ProductRounding.round_product_units_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProductRounding.round_product_units_overflow

/-- info: 'Navier.SourceProofs.Arithmetic.ProductRounding.round_product_units_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.ProductRounding.round_product_units_range
