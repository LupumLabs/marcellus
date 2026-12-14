import Navier.PeriodicPatchTractionSource.Word104
import Navier.PeriodicPatchTractionSource.Order104

/-! Positive upward magnitude encoding at the actual patch lattice, followed by
the enclosure around the returned finite centre. -/

open Aeneas Aeneas.Std Result WP NavierPeriodicPatchTractionSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic

namespace Navier.PeriodicPatchTractionSource.PositiveEncoding

open SharedArithmetic (natDenote intDenote signed intDenote_eq)
open cartesian.stokes3.stress.patch.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev PatchError := SharedArithmetic.Error
abbrev Lattice := reference.encoding.BinaryLattice

/-- The exact final stored-word admission branch, shared by all encode exits. -/
def finiteCheck (word : U64) : Result (core.result.Result U64 PatchError) := do
  let shifted ← word >>> 52#i32
  let exponent ← lift (shifted &&& 2047#u64)
  if exponent = 2047#u64 then ok (.Err .OutputOverflow) else ok (.Ok word)

theorem finiteCheck_successful (word output : U64)
    (actual : finiteCheck word = ok (.Ok output)) : output = word ∧ Word104.FiniteWord output := by
  with_unfolding_all
  obtain ⟨shifted,called,shifted_value,_⟩ := spec_imp_exists
    (Std.U64.ShiftRight_IScalar_spec word 52#i32 (by decide) (by decide))
  have exponent := Navier.SourceProofs.Word.exponent_value word shifted (by simpa using shifted_value)
  unfold finiteCheck at actual
  rw [called,bind_tc_ok] at actual
  simp only [lift,bind_tc_ok] at actual
  by_cases rejected : shifted &&& 2047#u64 = 2047#u64
  · rw [if_pos rejected] at actual
    cases actual
  · rw [if_neg rejected] at actual
    have same := core.result.Result.Ok.inj (Result.ok.inj actual)
    subst output
    refine ⟨rfl,?_⟩
    have different : Navier.SourceProofs.Word.exponent word ≠ 2047 := by
      intro impossible
      apply rejected
      apply UScalar.eq_of_val_eq
      rw [exponent,impossible]
      rfl
    have bounded := Navier.SourceProofs.Word.exponent_bound word
    change Navier.SourceProofs.Word.exponent word < 2047
    omega

/-- A successful source scan clears every high digit; the abstract list remains opaque. -/
theorem high_zero_value (words : List U64) (count : Nat) (positive : 0 < count)
    (within : count ≤ words.length) (cleared : ∀ word ∈ words.drop 1, word = 0#u64) :
    value words count = words[0]!.val := by
  induction count with
  | zero => omega
  | succ count ih =>
    cases count with
    | zero => simp only [value_succ,value_zero,pow_zero,Nat.mul_one,Nat.zero_add]
    | succ previous =>
      have inside : previous + 1 < words.length := by omega
      have member : words[previous+1] ∈ words.drop 1 := by
        apply List.mem_drop_iff_getElem.mpr
        refine ⟨previous,by omega,?_⟩
        congr 1
        omega
      have empty : words[previous+1]!.val = 0 := by
        rw [getElem!_pos words (previous+1) inside,cleared _ member]
        rfl
      rw [value_succ,ih (by omega) (by omega),empty,zero_mul,Nat.add_zero]

def tail (words : Array U64 104#usize) : Slice U64 := words.to_slice.drop 1#usize

theorem tail_values (words : Array U64 104#usize) : (tail words).val = words.val.drop 1 := by
  with_unfolding_all rfl

theorem tail_call (words : Array U64 104#usize) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U64))
      words {start := 1#usize} = ok (tail words) := by
  rw [Array.index_SliceIndexRangeFromUsizeSlice]
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
  rw [if_pos (by change 1 ≤ words.val.length; rw [words.property]; decide)]
  rfl

/-- This is exactly the source tail after the directed quotient has been selected. -/
def pack (lattice : Lattice) (quotient : reference.Register 104#usize) :
    Result (core.result.Result U64 PatchError) := do
  let words ← reference.Register.impl.limbs quotient
  let slice ← core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFromUsizeSlice U64)) words {start := 1#usize}
  let iterator ← core.slice.Slice.iter slice
  let (nonzero,_) ← core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
    Integer.encode.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool iterator ()
  if nonzero then ok (.Err .OutputOverflow) else do
    let low ← Array.index_usize words 0#usize
    let result ← reference.encoding.BinaryLattice.point lattice low
    let result ← core.result.Result.map_err
      Integer.encode.closure_3.Insts.CoreOpsFunctionFnOnceTupleEncodingErrorPatchTraction3Error result ()
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue point => do
      let encoded ← reference.encoding.LatticePoint.encode point .Positive
      let word ← reference.encoding.BinaryWord.to_bits encoded
      finiteCheck word
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        U64 (core.convert.FromSame PatchError) residual

theorem positive_point_value (lattice : Lattice) (low : U64) (point : reference.encoding.LatticePoint)
    (encoded : reference.encoding.BinaryWord) (word : U64)
    (format : lattice.format = .Binary64) (valid : Encoding.LatticeValid lattice)
    (point_call : reference.encoding.BinaryLattice.point lattice low = ok (.Ok point))
    (encoded_call : reference.encoding.LatticePoint.encode point .Positive = ok encoded)
    (bits_call : reference.encoding.BinaryWord.to_bits encoded = ok word)
    (finite : Word104.FiniteWord word) :
    Word104.units word = (low.val * 2^lattice.scale.val : Nat) := by
  have point_valid := Encoding.point_accepted lattice low point valid
    (by rw [←SharedArithmetic.point_call]; exact point_call)
  have point_same : point = ⟨lattice,low⟩ := by
    rw [SharedArithmetic.point_call,Encoding.point_spec] at point_call
    split_ifs at point_call <;> cases point_call
    rfl
  subst point
  obtain ⟨expected,expected_call,meaning⟩ := Encoding.encode_spec ⟨lattice,low⟩ .Positive point_valid
  rw [←SharedArithmetic.encode_call,encoded_call] at expected_call
  have same_encoded := Result.ok.inj expected_call
  subst encoded
  obtain ⟨raw,raw_call,raw_value⟩ := Encoding.word_to_bits_spec expected
  rw [←SharedArithmetic.bits_call,bits_call] at raw_call
  have same_raw := Result.ok.inj raw_call
  subst word
  have packed : raw.val = Navier.Semantics.BinaryEncoding.magnitudeBits .binary64 lattice.scale.val low.val := by
    rw [raw_value,meaning.2]
    simp only [Encoding.format,format,Navier.Semantics.BinaryEncoding.bits,Encoding.negative,
      Bool.false_eq_true,↓reduceIte,zero_add]
  have magnitude_bound : raw.val < 2^63 := by
    rw [packed]
    simpa only [Encoding.PointValid,Encoding.format,format,Navier.Semantics.BinaryEncoding.Format.signBit]
      using Navier.Semantics.BinaryEncoding.sign_separate point_valid
  have decoded := Navier.SourceProofs.Arithmetic.FiniteDecoding.decoded_word raw finite
  rw [Nat.mod_eq_of_lt magnitude_bound,packed] at decoded
  have decoded_point := Navier.Semantics.BinaryEncoding.encode_decode point_valid
  rw [format] at decoded_point
  change Navier.Semantics.BinaryEncoding.decode .binary64
    (Navier.Semantics.BinaryEncoding.magnitudeBits .binary64 lattice.scale.val low.val) = _ at decoded_point
  split_ifs at decoded_point
  · rw [decoded] at decoded_point
    cases decoded_point
  · rw [decoded] at decoded_point
    have value_eq := Option.some.inj decoded_point
    unfold Word104.units
    rw [Nat.div_eq_of_lt magnitude_bound]
    simp only [ne_eq,not_true_eq_false,decide_false,signed,Bool.false_eq_true,↓reduceIte]
    exact_mod_cast value_eq

theorem pack_successful (lattice : Lattice) (quotient : reference.Register 104#usize) (output : U64)
    (format : lattice.format = .Binary64) (valid : Encoding.LatticeValid lattice)
    (actual : pack lattice quotient = ok (.Ok output)) :
    Word104.FiniteWord output ∧ Word104.units output = (natDenote quotient * 2^lattice.scale.val : Nat) := by
  with_unfolding_all
  unfold pack at actual
  rw [SharedArithmetic.limbs_call,limbs_spec,bind_tc_ok,tail_call,bind_tc_ok,
    core.slice.Slice.iter,bind_tc_ok] at actual
  obtain ⟨⟨found,iterator⟩,scanned,rest⟩ := SharedArithmetic.bind_success _ _ _ actual
  cases found with
  | true => cases rest
  | false =>
    have cleared := Library.encode_scan_zero ⟨tail quotient.limbs,0⟩ iterator scanned
    change ∀ word ∈ (tail quotient.limbs).val, word = 0#u64 at cleared
    rw [tail_values] at cleared
    have magnitude_eq : natDenote quotient = quotient.limbs.val[0]!.val :=
      high_zero_value quotient.limbs.val 104 (by decide) (by rw [quotient.limbs.property]; decide) cleared
    obtain ⟨low,read,low_value⟩ := spec_imp_exists
      (Array.index_usize_spec quotient.limbs 0#usize
        (by change 0 < quotient.limbs.val.length; rw [quotient.limbs.property]; decide))
    rw [read,bind_tc_ok] at rest
    obtain ⟨returned,point_call,rest⟩ := SharedArithmetic.bind_success _ _ _ rest
    cases returned with
    | Err error =>
      simp only [core.result.Result.map_err,
        Integer.encode.closure_3.Insts.CoreOpsFunctionFnOnceTupleEncodingErrorPatchTraction3Error.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at rest
      cases rest
    | Ok point =>
      simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at rest
      obtain ⟨encoded,encoded_call,rest⟩ := SharedArithmetic.bind_success _ _ _ rest
      obtain ⟨word,bits_call,rest⟩ := SharedArithmetic.bind_success _ _ _ rest
      have finite := finiteCheck_successful word output rest
      have same := finite.1
      subst output
      have point_value := positive_point_value lattice low point encoded word format valid point_call encoded_call bits_call finite.2
      have low_exact : low = quotient.limbs.val[0]! := by
        rw [getElem!_pos quotient.limbs.val 0 (by rw [quotient.limbs.property]; decide)]
        exact low_value
      exact ⟨finite.2,by simpa only [magnitude_eq,low_exact] using point_value⟩

def directedQuotient (numerator : reference.Register 104#usize) (denominator : reference.NonZeroRegister 104#usize)
    (one : reference.Register 104#usize) (lattice : Lattice) : Result (core.result.Result U64 PatchError) := do
  let division ← reference.Register.div_rem numerator denominator
  let quotient ← reference.Division.impl.quotient division
  let quotient ← reference.Register.Insts.CoreCloneClone.clone quotient
  let remainder ← reference.Division.impl.remainder division
  let empty ← reference.Register.is_zero remainder
  if empty then pack lattice quotient else do
    let (carry,rounded) ← reference.Register.overflowing_add quotient one
    if carry then ok (.Err .Capacity) else pack lattice rounded

theorem add_low_successful (left right output : reference.Register 104#usize)
    (actual : reference.Register.overflowing_add left right = ok (false,output)) :
    natDenote output = natDenote left + natDenote right := by
  have called : NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.add left right =
      ok (.Ok output) := by
    unfold NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.add
    rw [Navier.FreeSurfaceResponseResidualSource.RegisterOps.clone_call,bind_tc_ok,
      Navier.FreeSurfaceResponseResidualSource.RegisterOps.overflowing_add_call,
      ←SharedArithmetic.add_call,actual,bind_tc_ok]
    rfl
  exact Navier.FreeSurfaceResponseResidualSource.RegisterOps.add_successful left right output called

theorem directedQuotient_successful (numerator : reference.Register 104#usize)
    (denominator : reference.NonZeroRegister 104#usize) (one : reference.Register 104#usize)
    (lattice : Lattice) (output : U64) (positive : 0 < natDenote denominator)
    (one_value : natDenote one = 1) (format : lattice.format = .Binary64) (valid : Encoding.LatticeValid lattice)
    (actual : directedQuotient numerator denominator one lattice = ok (.Ok output)) :
    Word104.FiniteWord output ∧ ∃ quotient : reference.Register 104#usize,
      natDenote numerator ≤ natDenote quotient * natDenote denominator ∧
      Word104.units output = (natDenote quotient * 2^lattice.scale.val : Nat) := by
  obtain ⟨division,divided,equation,reduced⟩ := div_rem_ordinary numerator denominator positive
  unfold directedQuotient at actual
  rw [SharedArithmetic.division_call,divided,bind_tc_ok,
    SharedArithmetic.quotient_call,division_quotient,bind_tc_ok,
    SharedArithmetic.clone_call,clone_spec,bind_tc_ok,
    SharedArithmetic.remainder_call,division_remainder,bind_tc_ok] at actual
  obtain ⟨empty,empty_call,empty_value⟩ := spec_imp_exists (is_zero_spec division.remainder)
  rw [SharedArithmetic.zero_call,empty_call,bind_tc_ok] at actual
  change natDenote numerator = natDenote division.quotient * natDenote denominator + natDenote division.remainder at equation
  change natDenote division.remainder < natDenote denominator at reduced
  cases empty with
  | true =>
    have packed := pack_successful lattice division.quotient output format valid actual
    refine ⟨packed.1,division.quotient,?_,packed.2⟩
    have zero : natDenote division.remainder = 0 := empty_value.mp rfl
    omega
  | false =>
    obtain ⟨⟨carry,quotient⟩,added,rest⟩ := SharedArithmetic.bind_success _ _ _ actual
    cases carry with
    | true => cases rest
    | false =>
      have packed := pack_successful lattice quotient output format valid rest
      have sum := add_low_successful division.quotient one quotient added
      refine ⟨packed.1,quotient,?_,packed.2⟩
      rw [sum,one_value]
      nlinarith

/-- Scalar-only contacts keep fixed Register values out of scalar automation. -/
theorem scale_bound (scale : Usize) (admitted : ¬scale > 2045#usize) : scale.val ≤ 2045 := by scalar_tac

theorem scale_cast (scale : Usize) (bound : scale.val ≤ 2045) :
    (UScalar.cast .U16 scale).val = scale.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  scalar_tac

theorem add_value (left right output : Usize) (actual : left + right = ok output) :
    output.val = left.val + right.val := by
  have spec := UScalar.add_equiv left right
  rw [actual] at spec
  exact spec.2.1

theorem minimum_call : Usize.checked_sub 3366#usize 1074#usize = some 2292#usize := by
  with_unfolding_all
  have spec := Usize.checked_sub_bv_spec 3366#usize 1074#usize
  cases called : Usize.checked_sub 3366#usize 1074#usize with
  | none =>
    rw [called] at spec
    change 3366 < 1074 at spec
    omega
  | some minimum =>
    rw [called] at spec
    have same : minimum = 2292#usize := UScalar.eq_of_val_eq (by scalar_tac)
    exact congrArg some same

theorem offset_call : 2292#usize + 52#usize = ok 2344#usize := by
  with_unfolding_all
  obtain ⟨output,called,value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := 2292#usize) (y := 52#usize) (by scalar_tac))
  have same : output = 2344#usize := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [same] using called

/-- This inequality needs no statement about the selected centre or selected scale. -/
theorem rescale_ceiling (number quotient minimum scale small : Nat)
    (bound : number ≤ quotient * 2^(minimum+scale)) :
    (number : ℝ) / 2^(minimum+small) ≤ ((quotient : ℝ) * 2^scale) / 2^small := by
  have positive : (0 : ℝ) < 2^small := pow_pos (by norm_num) _
  have positive_full : (0 : ℝ) < 2^(minimum+small) := pow_pos (by norm_num) _
  apply (div_le_div_iff₀ positive_full positive).2
  have real_bound : (number : ℝ) ≤ (quotient : ℝ) * 2^(minimum+scale) := by exact_mod_cast bound
  have scaled := mul_le_mul_of_nonneg_right real_bound positive.le
  rw [pow_add] at scaled
  rw [pow_add]
  convert scaled using 1
  ring

/-- Actual successful positive upward encoding at BASE, in physical value units. -/
theorem upward_successful (input : Integer) (output : U64) (positive : input.negative = false)
    (actual : Integer.encode input BASE true = ok (.Ok output)) :
    Word104.FiniteWord output ∧ (intDenote input : ℝ) / 2^3366 ≤ Word104.decoded output := by
  unfold BASE Integer.encode at actual
  simp only [minimum_call,lift,core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
  obtain ⟨highest,highest_call,rest⟩ := SharedArithmetic.bind_success _ _ _ actual
  obtain ⟨chosen,chosen_call,rest⟩ := SharedArithmetic.bind_success _ _ _ rest
  rw [offset_call,bind_tc_ok] at rest
  let scale := core.num.Usize.saturating_sub chosen 2344#usize
  by_cases outside : scale > 2045#usize
  · rw [if_pos outside] at rest
    cases rest
  · rw [if_neg outside] at rest
    have bounded := scale_bound scale outside
    have lattice_call : reference.encoding.BinaryLattice.new .Binary64 (UScalar.cast .U16 scale) =
        ok (.Ok ⟨.Binary64,UScalar.cast .U16 scale⟩) := by
      rw [SharedArithmetic.lattice_call,Encoding.lattice_new_spec]
      have cast_bounded : (UScalar.cast .U16 scale).val ≤ 2045 := by
        rw [scale_cast scale bounded]
        exact bounded
      rw [if_neg (by change ¬(UScalar.cast .U16 scale).val > 2045; omega)]
    rw [lattice_call,bind_tc_ok] at rest
    simp only [core.result.Result.map_err, bind_tc_ok] at rest
    obtain ⟨one,one_call,one_spec⟩ := spec_imp_exists (Natural104.natural_spec 1#u128)
    have one_value : natDenote one.magnitude = 1 := one_spec.2.1
    rw [one_call,bind_tc_ok] at rest
    obtain ⟨shift,shift_call,rest⟩ := SharedArithmetic.bind_success _ _ _ rest
    have shift_value := add_value 2292#usize scale shift shift_call
    obtain ⟨returned,denominator_call,rest⟩ := SharedArithmetic.bind_success _ _ _ rest
    cases returned with
    | Err error => simp only [bind_tc_ok] at rest; cases rest
    | Ok denominator =>
      simp only [bind_tc_ok] at rest
      have denominator_value := CheckedShift104.successful one denominator shift denominator_call
      obtain ⟨nonzero,nonzero_call,rest⟩ := SharedArithmetic.bind_success _ _ _ rest
      rw [SharedArithmetic.nonzero_call] at nonzero_call
      cases nonzero with
      | none => simp only [bind_tc_ok] at rest; cases rest
      | some divisor =>
        have admitted := nonzero_new_positive denominator.magnitude divisor nonzero_call
        have divisor_value : natDenote divisor = 2^(2292+scale.val) := by
          rw [admitted.1, denominator_value.1, one_value, one_mul, shift_value]
          rfl
        simp only [positive, Bool.false_eq_true, ↓reduceIte, bind_tc_ok] at rest
        change directedQuotient input.magnitude divisor one.magnitude
          ⟨.Binary64,UScalar.cast .U16 scale⟩ = ok (.Ok output) at rest
        have valid : Encoding.LatticeValid (⟨.Binary64,UScalar.cast .U16 scale⟩ : Lattice) := by
          simpa only [Encoding.LatticeValid,Encoding.format,
            Navier.Semantics.BinaryEncoding.Format.maxScale,scale_cast scale bounded] using bounded
        have packed := directedQuotient_successful input.magnitude divisor one.magnitude _ output admitted.2
          one_value rfl valid rest
        obtain ⟨quotient,upper,value⟩ := packed.2
        refine ⟨packed.1,?_⟩
        rw [divisor_value] at upper
        have physical := rescale_ceiling (natDenote input.magnitude) (natDenote quotient) 2292 scale.val 1074 upper
        have value_real : (Word104.units output : ℝ) = (natDenote quotient : ℝ) * 2 ^ scale.val := by
          change Word104.units output = (natDenote quotient * 2 ^ (UScalar.cast .U16 scale).val : Nat) at value
          rw [scale_cast scale bounded] at value
          exact_mod_cast value
        rw [intDenote_eq,positive]
        rw [Word104.decoded, value_real]
        exact physical

end Navier.PeriodicPatchTractionSource.PositiveEncoding

/-- info: 'Navier.PeriodicPatchTractionSource.PositiveEncoding.upward_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.PositiveEncoding.upward_successful
