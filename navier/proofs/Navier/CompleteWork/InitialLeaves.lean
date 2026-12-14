import Navier.CompleteWork.ModeLeaves

/-! The original input words, their product common denominator, and the checked
absolute clock. No raw input is reconstructed from a reduced rational value. -/
namespace Navier.CompleteWork.InitialLeaves

open Aeneas Aeneas.Std Result WP
open NavierCompleteWorkSource
open Kernel Representation ModeLeaves
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

private theorem add_words (a b expected : Std.Usize)
    (fits : a.val+b.val≤Usize.max) (value : expected.val=a.val+b.val) :
    a+b=ok expected := by
  obtain ⟨actual,called,meaning⟩ := spec_imp_exists (Usize.add_spec (x:=a) (y:=b) fits)
  have same : actual=expected := UScalar.eq_of_val_eq (meaning.trans value.symm)
  simpa only [same] using called

private theorem rem_words (a b expected : Std.Usize)
    (nonzero : b.val≠0) (value : expected.val=a.val%b.val) :
    a%b=ok expected := by
  obtain ⟨actual,called,meaning⟩ := spec_imp_exists (Usize.rem_spec a (y:=b) nonzero)
  have same : actual=expected := UScalar.eq_of_val_eq (meaning.trans value.symm)
  simpa only [same] using called


/-- Read the original signed ratio without changing its sign or denominator. -/
def initialWords (input : free_surface.complete_work.TriadCellInput) (index : Fin 3) :
    free_surface.complete_work.RawSignedRatio :=
  input.initial.val[index.val]'(by rw [input.initial.property]; exact index.isLt)

def rawSignedValue (word : free_surface.complete_work.RawSignedRatio) : ℤ :=
  if word.negative then -(word.magnitude.val:ℤ) else (word.magnitude.val:ℤ)

def commonDenominator (input : free_surface.complete_work.TriadCellInput) : ℕ :=
  (initialWords input 0).denominator.val*(initialWords input 1).denominator.val*
    (initialWords input 2).denominator.val

private def firstIndex (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3,Nat.mod_lt _ (by decide)⟩
private def secondIndex (i : Fin 3) : Fin 3 := ⟨(i.val+2)%3,Nat.mod_lt _ (by decide)⟩

/-- The emitted source multiplies both other denominators, without a gcd. -/
def scaledNumerator (input : free_surface.complete_work.TriadCellInput) (index : Fin 3) : ℤ :=
  rawSignedValue (initialWords input index)*
    ((initialWords input (firstIndex index)).denominator.val:ℤ)*
    ((initialWords input (secondIndex index)).denominator.val:ℤ)

theorem initial_array_identity (input : free_surface.complete_work.TriadCellInput) :
    input.initial=Arrays.ofFn 3#usize (initialWords input) := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp only [input.initial.property,Arrays.ofFn,List.length_ofFn]
  · intro index in_first in_second
    simp only [Arrays.ofFn,List.getElem_ofFn,initialWords]

private theorem initial_index (input : free_surface.complete_work.TriadCellInput)
    (index : Fin 3) :
    Array.index_usize input.initial (wordOfFin 3#usize index)=ok (initialWords input index) := by
  rw [initial_array_identity input]
  have inside : (wordOfFin 3#usize index).val<(3#usize : Std.Usize).val := by
    change (wordOfFin 3#usize index).val<3
    rw [wordOfFin_val]
    exact index.isLt
  have same : (⟨(wordOfFin 3#usize index).val,inside⟩ : Fin 3)=index := by
    apply Fin.ext
    exact wordOfFin_val 3#usize index
  have called := Arrays.index_ofFn 3#usize (initialWords input)
    (wordOfFin 3#usize index) inside
  rw (config := {transparency := .default}) [same] at called
  exact called

private theorem three_word_product_fits (a b c : Std.U64) :
    a.val*b.val*c.val<Navier.FreeSurface.ResidualArithmetic.capacity := by
  have ha : a.val≤18446744073709551615 := by
    have upper := a.hmax
    norm_num at upper
    omega
  have hb : b.val≤18446744073709551615 := by
    have upper := b.hmax
    norm_num at upper
    omega
  have hc : c.val≤18446744073709551615 := by
    have upper := c.hmax
    norm_num at upper
    omega
  have bounded := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  apply lt_of_le_of_lt bounded
  norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]

private theorem two_word_product_fits (a b : Std.U64) :
    a.val*b.val<Navier.FreeSurface.ResidualArithmetic.capacity := by
  simpa using three_word_product_fits a b 1#u64

private theorem product_success (a b : ℕ)
    (ha : a<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : b<Navier.FreeSurface.ResidualArithmetic.capacity)
    (fits : a*b<Navier.FreeSurface.ResidualArithmetic.capacity)
    (stage : free_surface.complete_work.Stage) :
    free_surface.complete_work.product (encodeNat a) (encodeNat b) stage=
      ok (.Ok (encodeNat (a*b))) := by
  rw [product_encoded a b ha hb stage]
  simp only [naturalResult,if_pos fits]

theorem validate_initial_word_exact (input : free_surface.complete_work.TriadCellInput)
    (index : Fin 3) :
    free_surface.complete_work.validate_initial_word input (wordOfFin 3#usize index)=
      ok (if (initialWords input index).denominator=0#u64
        then .Err (.ZeroDenominator (.Initial (wordOfFin 3#usize index))) else .Ok ()) := by
  simp only [free_surface.complete_work.validate_initial_word,initial_index,bind_tc_ok]
  split <;> rfl

theorem validate_initial_exact (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.validate_initial input=
      ok (if (initialWords input 0).denominator=0#u64 then .Err (.ZeroDenominator (.Initial 0#usize))
        else if (initialWords input 1).denominator=0#u64 then .Err (.ZeroDenominator (.Initial 1#usize))
        else if (initialWords input 2).denominator=0#u64 then .Err (.ZeroDenominator (.Initial 2#usize))
        else .Ok ()) := by
  have zero := validate_initial_word_exact input 0
  have one := validate_initial_word_exact input 1
  have two := validate_initial_word_exact input 2
  change free_surface.complete_work.validate_initial_word input 0#usize=
    ok (if (initialWords input 0).denominator=0#u64 then .Err (.ZeroDenominator (.Initial 0#usize)) else .Ok ()) at zero
  change free_surface.complete_work.validate_initial_word input 1#usize=
    ok (if (initialWords input 1).denominator=0#u64 then .Err (.ZeroDenominator (.Initial 1#usize)) else .Ok ()) at one
  change free_surface.complete_work.validate_initial_word input 2#usize=
    ok (if (initialWords input 2).denominator=0#u64 then .Err (.ZeroDenominator (.Initial 2#usize)) else .Ok ()) at two
  rw (config := {transparency := .default}) [free_surface.complete_work.validate_initial,zero,bind_tc_ok]
  split_ifs <;> simp_all only [↓reduceIte,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem initial_common_denominator_encoded (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.initial_common_denominator input=
      ok (.Ok (encodeNat (commonDenominator input))) := by
  have zero := initial_index input 0
  have one := initial_index input 1
  have two := initial_index input 2
  change Array.index_usize input.initial 0#usize=_ at zero
  change Array.index_usize input.initial 1#usize=_ at one
  change Array.index_usize input.initial 2#usize=_ at two
  have p01 := product_success (initialWords input 0).denominator.val (initialWords input 1).denominator.val
    (Encoded.word_small _) (Encoded.word_small _) (two_word_product_fits _ _) .CommonDenominator
  have p012 := product_success
    ((initialWords input 0).denominator.val*(initialWords input 1).denominator.val)
    (initialWords input 2).denominator.val
    (two_word_product_fits _ _) (Encoded.word_small _) (three_word_product_fits _ _ _) .CommonDenominator
  unfold free_surface.complete_work.initial_common_denominator
  rw (config := {transparency := .default}) [zero,bind_tc_ok,natural_encoded,bind_tc_ok,
    one,bind_tc_ok,natural_encoded,bind_tc_ok,p01,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw (config := {transparency := .default}) [two,bind_tc_ok,natural_encoded,bind_tc_ok,p012]
  rfl

theorem common_denominator_fits (input : free_surface.complete_work.TriadCellInput) :
    commonDenominator input<Navier.FreeSurface.ResidualArithmetic.capacity := by
  exact three_word_product_fits _ _ _

theorem common_denominator_positive (input : free_surface.complete_work.TriadCellInput)
    (valid : ∀ i,(initialWords input i).denominator≠0#u64) :
    0<commonDenominator input := by
  have word_positive : ∀ i,0<(initialWords input i).denominator.val := by
    intro i
    have nonzero := valid i
    have : (initialWords input i).denominator.val≠0 := by
      intro equal
      apply nonzero
      apply UScalar.eq_of_val_eq
      exact equal
    omega
  exact Nat.mul_pos (Nat.mul_pos (word_positive 0) (word_positive 1)) (word_positive 2)


theorem scaled_initial_component_encoded (input : free_surface.complete_work.TriadCellInput)
    (index : Fin 3) :
    free_surface.complete_work.scaled_initial_component input (wordOfFin 3#usize index)=
      ok (.Ok (encodeSigned (scaledNumerator input index))) := by
  have zero := initial_index input 0
  have one := initial_index input 1
  have two := initial_index input 2
  change Array.index_usize input.initial 0#usize=_ at zero
  change Array.index_usize input.initial 1#usize=_ at one
  change Array.index_usize input.initial 2#usize=_ at two
  have others_call := fun i => product_success
    (initialWords input (firstIndex i)).denominator.val
    (initialWords input (secondIndex i)).denominator.val
    (Encoded.word_small _) (Encoded.word_small _) (two_word_product_fits _ _) .CommonDenominator
  have magnitude_fits : ∀ i,
      (initialWords input i).magnitude.val*((initialWords input (firstIndex i)).denominator.val*
        (initialWords input (secondIndex i)).denominator.val)<Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro i
    rw [←Nat.mul_assoc]
    exact three_word_product_fits _ _ _
  have magnitude_call := fun i => product_success (initialWords input i).magnitude.val
    ((initialWords input (firstIndex i)).denominator.val*(initialWords input (secondIndex i)).denominator.val)
    (Encoded.word_small _) (two_word_product_fits _ _) (magnitude_fits i) .CommonDenominator
  have parts_call := fun i => Encoded.from_parts_encoded (initialWords input i).negative
    ((initialWords input i).magnitude.val*((initialWords input (firstIndex i)).denominator.val*
      (initialWords input (secondIndex i)).denominator.val)) (magnitude_fits i)
  have value_identity : ∀ i,
      (if (initialWords input i).negative then
        -(((initialWords input i).magnitude.val*((initialWords input (firstIndex i)).denominator.val*
          (initialWords input (secondIndex i)).denominator.val):ℕ):ℤ)
      else (((initialWords input i).magnitude.val*((initialWords input (firstIndex i)).denominator.val*
          (initialWords input (secondIndex i)).denominator.val):ℕ):ℤ))=scaledNumerator input i := by
    intro i
    cases sign : (initialWords input i).negative <;>
      simp only [sign,Bool.false_eq_true,↓reduceIte,scaledNumerator,rawSignedValue,Nat.cast_mul] <;> ring
  fin_cases index
  · change free_surface.complete_work.scaled_initial_component input 0#usize=
      ok (.Ok (encodeSigned (scaledNumerator input 0)))
    unfold free_surface.complete_work.scaled_initial_component
    rw (config := {transparency := .default}) [show 0#usize+1#usize=ok 1#usize from add_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 1#usize%3#usize=ok 1#usize from rem_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 0#usize+2#usize=ok 2#usize from add_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 2#usize%3#usize=ok 2#usize from rem_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      one,bind_tc_ok,natural_encoded,bind_tc_ok,two,bind_tc_ok,natural_encoded,bind_tc_ok,
      others_call 0,bind_tc_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
    rw (config := {transparency := .default}) [zero,bind_tc_ok,natural_encoded,bind_tc_ok,magnitude_call 0,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := {transparency := .default}) [parts_call 0,bind_tc_ok,value_identity 0]
  · change free_surface.complete_work.scaled_initial_component input 1#usize=
      ok (.Ok (encodeSigned (scaledNumerator input 1)))
    unfold free_surface.complete_work.scaled_initial_component
    rw (config := {transparency := .default}) [show 1#usize+1#usize=ok 2#usize from add_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 2#usize%3#usize=ok 2#usize from rem_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 1#usize+2#usize=ok 3#usize from add_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 3#usize%3#usize=ok 0#usize from rem_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      two,bind_tc_ok,natural_encoded,bind_tc_ok,zero,bind_tc_ok,natural_encoded,bind_tc_ok,
      others_call 1,bind_tc_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
    rw (config := {transparency := .default}) [one,bind_tc_ok,natural_encoded,bind_tc_ok,magnitude_call 1,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := {transparency := .default}) [parts_call 1,bind_tc_ok,value_identity 1]
  · change free_surface.complete_work.scaled_initial_component input 2#usize=
      ok (.Ok (encodeSigned (scaledNumerator input 2)))
    unfold free_surface.complete_work.scaled_initial_component
    rw (config := {transparency := .default}) [show 2#usize+1#usize=ok 3#usize from add_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 3#usize%3#usize=ok 0#usize from rem_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 2#usize+2#usize=ok 4#usize from add_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      show 4#usize%3#usize=ok 1#usize from rem_words _ _ _ (by scalar_tac) (by scalar_tac),bind_tc_ok,
      zero,bind_tc_ok,natural_encoded,bind_tc_ok,one,bind_tc_ok,natural_encoded,bind_tc_ok,
      others_call 2,bind_tc_ok]
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
    rw (config := {transparency := .default}) [two,bind_tc_ok,natural_encoded,bind_tc_ok,magnitude_call 2,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := {transparency := .default}) [parts_call 2,bind_tc_ok,value_identity 2]

theorem scaled_initial_encoded (input : free_surface.complete_work.TriadCellInput) :
    free_surface.complete_work.scaled_initial input=
      ok (.Ok (Arrays.encode 3#usize (scaledNumerator input))) := by
  have zero := scaled_initial_component_encoded input 0
  have one := scaled_initial_component_encoded input 1
  have two := scaled_initial_component_encoded input 2
  change free_surface.complete_work.scaled_initial_component input 0#usize=_ at zero
  change free_surface.complete_work.scaled_initial_component input 1#usize=_ at one
  change free_surface.complete_work.scaled_initial_component input 2#usize=_ at two
  simp only [free_surface.complete_work.scaled_initial,zero,one,two,bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem scaled_numerator_fits (input : free_surface.complete_work.TriadCellInput) (index : Fin 3) :
    (scaledNumerator input index).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
  have small := three_word_product_fits (initialWords input index).magnitude
    (initialWords input (firstIndex index)).denominator (initialWords input (secondIndex index)).denominator
  cases sign : (initialWords input index).negative <;>
    simpa only [scaledNumerator,rawSignedValue,sign,Bool.false_eq_true,↓reduceIte,
      Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast] using small

theorem scaled_initial_ratio_identity (input : free_surface.complete_work.TriadCellInput)
    (valid : ∀ i,(initialWords input i).denominator≠0#u64) (index : Fin 3) :
    (scaledNumerator input index:ℚ)/(commonDenominator input:ℚ)=
      (rawSignedValue (initialWords input index):ℚ)/((initialWords input index).denominator.val:ℚ) := by
  have den_nonzero : ∀ i,((initialWords input i).denominator.val:ℚ)≠0 := by
    intro i
    have word_nonzero := valid i
    have natural_nonzero : (initialWords input i).denominator.val≠0 := by
      intro equal
      apply word_nonzero
      apply UScalar.eq_of_val_eq
      exact equal
    exact_mod_cast natural_nonzero
  let a : Fin 3 → ℚ := fun i => (rawSignedValue (initialWords input i):ℚ)
  let d : Fin 3 → ℚ := fun i => ((initialWords input i).denominator.val:ℚ)
  have whole_den := mul_ne_zero (mul_ne_zero (den_nonzero 0) (den_nonzero 1)) (den_nonzero 2)
  fin_cases index <;>
    simp only [scaledNumerator,commonDenominator,firstIndex,secondIndex,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  · change (a 0*d 1*d 2)/(d 0*d 1*d 2)=a 0/d 0
    apply (div_eq_div_iff whole_den (den_nonzero 0)).2
    ring
  · change (a 1*d 2*d 0)/(d 0*d 1*d 2)=a 1/d 1
    apply (div_eq_div_iff whole_den (den_nonzero 1)).2
    ring
  · change (a 2*d 0*d 1)/(d 0*d 1*d 2)=a 2/d 2
    apply (div_eq_div_iff whole_den (den_nonzero 2)).2
    ring

theorem scaled_initial_canonical (input : free_surface.complete_work.TriadCellInput) (index : Fin 3) :
    Canonical (encodeSigned (scaledNumerator input index)) := by
  exact encodeSigned_canonical _ (scaled_numerator_fits input index)

theorem encoded_initial_ratio_identity (input : free_surface.complete_work.TriadCellInput)
    (valid : ∀ i,(initialWords input i).denominator≠0#u64) (index : Fin 3) :
    (signedValue (encodeSigned (scaledNumerator input index)):ℚ)/
      (natValue (encodeNat (commonDenominator input)):ℚ)=
        (rawSignedValue (initialWords input index):ℚ)/((initialWords input index).denominator.val:ℚ) := by
  rw [encodeSigned_value _ (scaled_numerator_fits input index),encodeNat_value _ (common_denominator_fits input)]
  exact scaled_initial_ratio_identity input valid index

theorem scaled_initial_zero (input : free_surface.complete_work.TriadCellInput) (index : Fin 3)
    (zero : (initialWords input index).magnitude=0#u64) :
    free_surface.complete_work.scaled_initial_component input (wordOfFin 3#usize index)=
      ok (.Ok (encodeSigned 0)) := by
  rw [scaled_initial_component_encoded]
  have value : scaledNumerator input index=0 := by
    unfold scaledNumerator rawSignedValue
    rw [zero]
    split <;> norm_num
  rw [value]

/-- The source canonicalizes a zero numerator only after rejecting denominator
zero. Nonzero raw ratios keep their exact original words. -/
def normalizedRatio (raw : free_surface.complete_work.RawRatio) : free_surface.complete_work.RawRatio :=
  if raw.numerator=0#u64 then ⟨0#u64,1#u64⟩ else raw

theorem validate_ratio_exact (raw : free_surface.complete_work.RawRatio)
    (field : free_surface.complete_work.Field) :
    free_surface.complete_work.validate raw field=
      ok (if raw.denominator=0#u64 then .Err (.ZeroDenominator field) else .Ok (normalizedRatio raw)) := by
  unfold free_surface.complete_work.validate normalizedRatio
  split_ifs <;> rfl

theorem normalized_ratio_value (raw : free_surface.complete_work.RawRatio) :
    ((normalizedRatio raw).numerator.val:ℚ)/((normalizedRatio raw).denominator.val:ℚ)=
      (raw.numerator.val:ℚ)/(raw.denominator.val:ℚ) := by
  unfold normalizedRatio
  split_ifs with zero
  · rw [zero]
    norm_num
  · rfl

theorem validate_nonzero_identity (raw : free_surface.complete_work.RawRatio)
    (field : free_surface.complete_work.Field) (numerator : raw.numerator≠0#u64)
    (denominator : raw.denominator≠0#u64) :
    free_surface.complete_work.validate raw field=ok (.Ok raw) := by
  rw [validate_ratio_exact]
  simp only [if_neg denominator,normalizedRatio,if_neg numerator]

/-- Exactly the four checked U64 operations in the emitted clock, in order. -/
def ClockFits (start duration : free_surface.complete_work.RawRatio) : Prop :=
  start.numerator.val*duration.denominator.val≤U64.max ∧
  duration.numerator.val*start.denominator.val≤U64.max ∧
  start.numerator.val*duration.denominator.val+duration.numerator.val*start.denominator.val≤U64.max ∧
  start.denominator.val*duration.denominator.val≤U64.max

theorem absolute_end_spec (start duration : free_surface.complete_work.RawRatio) :
    free_surface.complete_work.absolute_end start duration ⦃ reply =>
      match reply with
      | .Ok out =>
        out.numerator.val=start.numerator.val*duration.denominator.val+
          duration.numerator.val*start.denominator.val ∧
        out.denominator.val=start.denominator.val*duration.denominator.val ∧ ClockFits start duration
      | .Err error => error=.ArithmeticCapacity .EndTime ∧ ¬ClockFits start duration ⦄ := by
  have first_spec := U64.checked_mul_bv_spec start.numerator duration.denominator
  cases first_call : U64.checked_mul start.numerator duration.denominator with
  | none =>
    rw [first_call] at first_spec
    have refused : ¬ClockFits start duration := by
      intro fits
      exact Nat.not_lt_of_ge fits.1 first_spec
    simpa only [free_surface.complete_work.absolute_end,first_call,lift,bind_tc_ok,
      free_surface.complete_work.end_word,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from,spec_ok] using And.intro (show (free_surface.complete_work.Refusal.ArithmeticCapacity .EndTime)=.ArithmeticCapacity .EndTime from rfl) refused
  | some first =>
    rw [first_call] at first_spec
    have second_spec := U64.checked_mul_bv_spec duration.numerator start.denominator
    cases second_call : U64.checked_mul duration.numerator start.denominator with
    | none =>
      rw [second_call] at second_spec
      have refused : ¬ClockFits start duration := by
        intro fits
        exact Nat.not_lt_of_ge fits.2.1 second_spec
      simpa only [free_surface.complete_work.absolute_end,first_call,second_call,lift,bind_tc_ok,
        free_surface.complete_work.end_word,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from,spec_ok] using And.intro (show (free_surface.complete_work.Refusal.ArithmeticCapacity .EndTime)=.ArithmeticCapacity .EndTime from rfl) refused
    | some second =>
      rw [second_call] at second_spec
      have sum_spec := U64.checked_add_bv_spec first second
      cases sum_call : U64.checked_add first second with
      | none =>
        rw [sum_call,first_spec.2.1,second_spec.2.1] at sum_spec
        have refused : ¬ClockFits start duration := by
          intro fits
          exact Nat.not_lt_of_ge fits.2.2.1 sum_spec
        simpa only [free_surface.complete_work.absolute_end,first_call,second_call,sum_call,lift,bind_tc_ok,
          free_surface.complete_work.end_word,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from,spec_ok] using And.intro (show (free_surface.complete_work.Refusal.ArithmeticCapacity .EndTime)=.ArithmeticCapacity .EndTime from rfl) refused
      | some total =>
        rw [sum_call] at sum_spec
        have denominator_spec := U64.checked_mul_bv_spec start.denominator duration.denominator
        cases denominator_call : U64.checked_mul start.denominator duration.denominator with
        | none =>
          rw [denominator_call] at denominator_spec
          have refused : ¬ClockFits start duration := by
            intro fits
            exact Nat.not_lt_of_ge fits.2.2.2 denominator_spec
          simpa only [free_surface.complete_work.absolute_end,first_call,second_call,sum_call,
            denominator_call,lift,bind_tc_ok,free_surface.complete_work.end_word,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from,spec_ok] using And.intro (show (free_surface.complete_work.Refusal.ArithmeticCapacity .EndTime)=.ArithmeticCapacity .EndTime from rfl) refused
        | some denominator =>
          rw [denominator_call] at denominator_spec
          have numerator_value : total.val=start.numerator.val*duration.denominator.val+
              duration.numerator.val*start.denominator.val := by
            rw [sum_spec.2.1,first_spec.2.1,second_spec.2.1]
          have sum_fits : start.numerator.val*duration.denominator.val+
              duration.numerator.val*start.denominator.val≤U64.max := by
            rw [←first_spec.2.1,←second_spec.2.1]
            exact sum_spec.1
          have fits : ClockFits start duration :=
            ⟨first_spec.1,second_spec.1,sum_fits,denominator_spec.1⟩
          simpa only [free_surface.complete_work.absolute_end,first_call,second_call,sum_call,
            denominator_call,lift,bind_tc_ok,free_surface.complete_work.end_word,
            core.result.Result.Insts.CoreOpsTry.branch,spec_ok] using
            And.intro numerator_value (And.intro denominator_spec.2.1 fits)

theorem absolute_end_checked (start duration : free_surface.complete_work.RawRatio)
    (fits : ClockFits start duration) :
    ∃ out, free_surface.complete_work.absolute_end start duration=ok (.Ok out) ∧
      out.numerator.val=start.numerator.val*duration.denominator.val+
        duration.numerator.val*start.denominator.val ∧
      out.denominator.val=start.denominator.val*duration.denominator.val := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists (absolute_end_spec start duration)
  cases reply with
  | Ok out => exact ⟨out,called,meaning.1,meaning.2.1⟩
  | Err error => exact False.elim (meaning.2 fits)

theorem absolute_end_refuses_overflow (start duration : free_surface.complete_work.RawRatio)
    (overflow : ¬ClockFits start duration) :
    free_surface.complete_work.absolute_end start duration=ok (.Err (.ArithmeticCapacity .EndTime)) := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists (absolute_end_spec start duration)
  cases reply with
  | Ok out => exact False.elim (overflow meaning.2.2)
  | Err error => simpa only [meaning.1] using called

theorem absolute_end_ratio_identity (start duration out : free_surface.complete_work.RawRatio)
    (called : free_surface.complete_work.absolute_end start duration=ok (.Ok out))
    (start_positive : start.denominator≠0#u64) (duration_positive : duration.denominator≠0#u64) :
    (out.numerator.val:ℚ)/(out.denominator.val:ℚ)=
      (start.numerator.val:ℚ)/(start.denominator.val:ℚ)+
      (duration.numerator.val:ℚ)/(duration.denominator.val:ℚ) := by
  have meaning := absolute_end_spec start duration
  rw [called,spec_ok] at meaning
  have start_nonzero : (start.denominator.val:ℚ)≠0 := by
    have : start.denominator.val≠0 := by
      intro equal
      apply start_positive
      apply UScalar.eq_of_val_eq
      exact equal
    exact_mod_cast this
  have duration_nonzero : (duration.denominator.val:ℚ)≠0 := by
    have : duration.denominator.val≠0 := by
      intro equal
      apply duration_positive
      apply UScalar.eq_of_val_eq
      exact equal
    exact_mod_cast this
  rw [meaning.1,meaning.2.1]
  push_cast
  field_simp [start_nonzero,duration_nonzero]

end
end Navier.CompleteWork.InitialLeaves
