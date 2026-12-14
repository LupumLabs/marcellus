import Navier.Arithmetic.QuarticSigned

/-! Admission of all 184 original words and the full widened i16 coefficient.
Successful admission is an arithmetic fact, not a prepared-owner assertion. -/

open Aeneas Aeneas.Std Result WP NavierQuarticSource
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.Signed
open reference.quartic

namespace Navier.SourceProofs.Arithmetic.QuarticAdmission

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def rawFactor (term : Term) (index : Fin 4) : Std.U64 :=
  term.factors.val[index.val]'(by simp)

def decodedFactor (term : Decoded) (index : Fin 4) : binary64.Finite :=
  term.factors.val[index.val]'(by simp)

def coefficientValue (magnitude : Std.U64) (negative : Bool) : Int :=
  if negative then -(magnitude.val : Int) else magnitude.val

structure DecodedTerm (raw : Term) (decoded : Decoded) : Prop where
  factors : ∀ i, FiniteDecoded (rawFactor raw i) (decodedFactor decoded i)
  coefficient : coefficientValue decoded.coefficient decoded.negative = raw.coefficient.val
  coefficient_bound : decoded.coefficient.val ≤ 2 ^ 15
  negative : decoded.negative = decide (raw.coefficient.val < 0)

def RawFinite (raw : Term) : Prop := ∀ i, Word.exponent (rawFactor raw i) < 2047

def DecodeRefusal (raw : Term) (index : Std.Usize) (error : reference.quartic.Error) : Prop :=
  ∃ factor : Fin 4,
    (∀ earlier : Fin 4, earlier.val < factor.val → Word.exponent (rawFactor raw earlier) < 2047) ∧
    Word.exponent (rawFactor raw factor) = 2047 ∧
    error = .Nonfinite index (Usize.ofNatCore factor.val (by have := factor.isLt; scalar_tac))

theorem raw_index (raw : Term) (index : Std.Usize) (inside : index.val < 4) :
    Array.index_usize raw.factors index = ok (rawFactor raw ⟨index.val, inside⟩) := by
  obtain ⟨read, called, value⟩ := spec_imp_exists
    (Array.index_usize_spec raw.factors index (by scalar_tac))
  have same : read = rawFactor raw ⟨index.val, inside⟩ := value
  simpa only [same] using called

theorem finite_spec (word : Std.U64) (term factor : Std.Usize) :
    finite word term factor ⦃ returned => match returned with
      | .Ok decoded => FiniteDecoded word decoded
      | .Err error => Word.exponent word = 2047 ∧ error = .Nonfinite term factor ⦄ := by
  obtain ⟨result, called, specification⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases result <;> simp only [finite, QuarticShared.finite_decoder, called, bind_tc_ok, spec_ok]
  · exact ⟨specification, trivial⟩
  · exact specification

theorem decoded_finite (word : Std.U64) (decoded : binary64.Finite)
    (valid : FiniteDecoded word decoded) : Word.exponent word < 2047 := by
  simpa only [unsigned_exponent] using valid.1.1.1

private theorem hcast_nonnegative (word : Std.I32) (nonnegative : 0 ≤ word.val)
    (bounded : word.val < 2 ^ 64) : ((IScalar.hcast .U64 word).val : Int) = word.val := by
  rw [IScalar.hcast_val_eq]
  change (((word.val % 18446744073709551616).toNat) : Int) = word.val
  rw [Int.emod_eq_of_lt nonnegative (by norm_num at bounded; exact bounded),
    Int.toNat_of_nonneg nonnegative]

/-- This is the scalar fragment in the emitted decode body, not a new premise. -/
def coefficient (raw : Std.I16) : Result (Std.U64 × Bool) := do
  let wide ← lift (core.convert.num.FromI32I16.from raw)
  if wide < 0#i32 then
    let positive ← -. wide
    ok (IScalar.hcast .U64 positive, true)
  else ok (IScalar.hcast .U64 wide, false)

theorem coefficient_spec (raw : Std.I16) :
    coefficient raw ⦃ result =>
      coefficientValue result.1 result.2 = raw.val ∧ result.1.val ≤ 2 ^ 15 ∧
        result.2 = decide (raw.val < 0) ⦄ := by
  let wide := core.convert.num.FromI32I16.from raw
  have wide_value : wide.val = raw.val := core.convert.num.FromI32I16.from_val_eq raw
  have lower : -(32768 : Int) ≤ raw.val := by have := raw.hmin; scalar_tac
  have upper : raw.val ≤ 32767 := by have := raw.hmax; scalar_tac
  by_cases negative : wide < 0#i32
  · have signed : raw.val < 0 := by
      simpa only [IScalar.lt_equiv, wide_value, show (0#i32).val = 0 from rfl] using negative
    have not_minimum : wide ≠ IScalar.min .I32 := by scalar_tac
    obtain ⟨positive, negated, value⟩ := spec_imp_exists (IScalar.neg_step wide not_minimum)
    have positive_value : positive.val = -raw.val := by simpa only [wide_value] using value
    have magnitude : ((IScalar.hcast .U64 positive).val : Int) = -raw.val := by
      rw [hcast_nonnegative positive (by omega) (by omega), positive_value]
    unfold coefficient
    change (do
      let wide ← lift wide
      if wide < 0#i32 then do
        let positive ← -. wide
        ok (IScalar.hcast .U64 positive, true)
      else ok (IScalar.hcast .U64 wide, false)) ⦃ _ ⦄
    rw [lift, bind_tc_ok, if_pos negative]
    simp only [HNeg.hNeg] at *
    rw [negated, bind_tc_ok, spec_ok]
    refine ⟨?_, ?_, ?_⟩
    · change -((IScalar.hcast .U64 positive).val : Int) = raw.val
      omega
    · have bounded : ((IScalar.hcast .U64 positive).val : Int) ≤ 32768 := by omega
      exact_mod_cast bounded
    · simp only [decide_eq_true signed]
  · have signed : ¬raw.val < 0 := by
      intro contradiction
      apply negative
      simpa only [IScalar.lt_equiv, wide_value, show (0#i32).val = 0 from rfl] using contradiction
    have magnitude : ((IScalar.hcast .U64 wide).val : Int) = raw.val := by
      rw [hcast_nonnegative wide (by omega) (by omega), wide_value]
    unfold coefficient
    change (do
      let wide ← lift wide
      if wide < 0#i32 then do
        let positive ← -. wide
        ok (IScalar.hcast .U64 positive, true)
      else ok (IScalar.hcast .U64 wide, false)) ⦃ _ ⦄
    rw [lift, bind_tc_ok, if_neg negative, spec_ok]
    refine ⟨?_, ?_, ?_⟩
    · change ((IScalar.hcast .U64 wide).val : Int) = raw.val
      exact magnitude
    · have bounded : ((IScalar.hcast .U64 wide).val : Int) ≤ 32768 := by omega
      exact_mod_cast bounded
    · simp only [decide_eq_false signed]

private def decodedCoefficient (raw : Std.I16) (factors : Array binary64.Finite 4#usize) :
    Result (core.result.Result Decoded reference.quartic.Error) := do
  let wide ← lift (core.convert.num.FromI32I16.from raw)
  if wide < 0#i32 then
    let positive ← -. wide
    let magnitude ← lift (IScalar.hcast .U64 positive)
    ok (.Ok ⟨factors, magnitude, true⟩)
  else
    let magnitude ← lift (IScalar.hcast .U64 wide)
    ok (.Ok ⟨factors, magnitude, false⟩)

private theorem decoded_coefficient_eq (raw : Std.I16) (factors : Array binary64.Finite 4#usize) :
    decodedCoefficient raw factors = (do
      let pair ← coefficient raw
      ok (.Ok ⟨factors, pair.1, pair.2⟩)) := by
  simp only [decodedCoefficient, coefficient, lift, bind_tc_ok]
  split <;> simp only [bind_assoc, bind_tc_ok]

theorem decode_spec (raw : Term) (index : Std.Usize) :
    decode raw index ⦃ returned => match returned with
      | .Ok decoded => DecodedTerm raw decoded
      | .Err error => DecodeRefusal raw index error ⦄ := by
  have read0 : Array.index_usize raw.factors 0#usize = ok (rawFactor raw 0) := raw_index raw _ (by decide)
  have read1 : Array.index_usize raw.factors 1#usize = ok (rawFactor raw 1) := raw_index raw _ (by decide)
  have read2 : Array.index_usize raw.factors 2#usize = ok (rawFactor raw 2) := raw_index raw _ (by decide)
  have read3 : Array.index_usize raw.factors 3#usize = ok (rawFactor raw 3) := raw_index raw _ (by decide)
  obtain ⟨first, called0, valid0⟩ := spec_imp_exists (finite_spec (rawFactor raw 0) index 0#usize)
  unfold decode
  rw [read0, bind_tc_ok, called0, bind_tc_ok]
  cases first with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact ⟨0, fun _ earlier => False.elim (by omega), valid0⟩
  | Ok first =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨second, called1, valid1⟩ := spec_imp_exists (finite_spec (rawFactor raw 1) index 1#usize)
    rw [read1, bind_tc_ok, called1, bind_tc_ok]
    cases second with
    | Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok]
      refine ⟨1, ?_, valid1⟩
      intro earlier inside
      have same : earlier = 0 := Fin.ext (by omega)
      simpa only [same] using decoded_finite _ _ valid0
    | Ok second =>
      simp only [bind_tc_ok]
      obtain ⟨third, called2, valid2⟩ := spec_imp_exists (finite_spec (rawFactor raw 2) index 2#usize)
      rw [read2, bind_tc_ok, called2, bind_tc_ok]
      cases third with
      | Err error =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        refine ⟨2, ?_, valid2⟩
        intro earlier inside
        have finite0 := decoded_finite _ _ valid0
        have finite1 := decoded_finite _ _ valid1
        fin_cases earlier <;> simp_all
      | Ok third =>
        simp only [bind_tc_ok]
        obtain ⟨fourth, called3, valid3⟩ := spec_imp_exists (finite_spec (rawFactor raw 3) index 3#usize)
        rw [read3, bind_tc_ok, called3, bind_tc_ok]
        cases fourth with
        | Err error =>
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, spec_ok]
          refine ⟨3, ?_, valid3⟩
          intro earlier inside
          have finite0 := decoded_finite _ _ valid0
          have finite1 := decoded_finite _ _ valid1
          have finite2 := decoded_finite _ _ valid2
          fin_cases earlier <;> simp_all
        | Ok fourth =>
          simp only [bind_tc_ok]
          change decodedCoefficient raw.coefficient
            (Array.make 4#usize [first, second, third, fourth]) ⦃ _ ⦄
          rw [decoded_coefficient_eq]
          obtain ⟨pair, called, exact_coefficient, bounded, sign⟩ := spec_imp_exists (coefficient_spec raw.coefficient)
          rw [called, bind_tc_ok, spec_ok]
          refine ⟨?_, exact_coefficient, bounded, sign⟩
          intro i
          fin_cases i <;> simpa [decodedFactor, Array.make] using (by assumption)

def rawAt (terms : Array Term 46#usize) (cell : Fin 46) : Term :=
  terms.val[cell.val]'(by simp)

def decodedAt (terms : Array Decoded 46#usize) (cell : Fin 46) : Decoded :=
  terms.val[cell.val]'(by simp)

def RawPrefix (terms : Array Term 46#usize) (count : Nat) : Prop :=
  ∀ cell : Fin 46, cell.val < count → RawFinite (rawAt terms cell)

def DecodedPrefix (terms : Array Term 46#usize) (decoded : Array Decoded 46#usize)
    (count : Nat) : Prop :=
  ∀ cell : Fin 46, cell.val < count → DecodedTerm (rawAt terms cell) (decodedAt decoded cell)

def InputAdmitted (terms : Array Term 46#usize) : Prop := RawPrefix terms 46

def DecodedInput (terms : Array Term 46#usize) (decoded : Admitted) : Prop :=
  DecodedPrefix terms decoded.terms 46

def RowRefusal (terms : Array Term 46#usize) (error : reference.quartic.Error) : Prop :=
  ∃ index : Std.Usize, ∃ inside : index.val < 46,
    RawPrefix terms index.val ∧ DecodeRefusal (rawAt terms ⟨index.val, inside⟩) index error

theorem decoded_term_finite (raw : Term) (decoded : Decoded) (valid : DecodedTerm raw decoded) :
    RawFinite raw := by
  intro i
  exact decoded_finite _ _ (valid.factors i)

theorem decoded_prefix_finite (terms : Array Term 46#usize) (decoded : Array Decoded 46#usize)
    (count : Nat) (valid : DecodedPrefix terms decoded count) : RawPrefix terms count := by
  intro cell inside
  exact decoded_term_finite _ _ (valid cell inside)

theorem decoded_prefix_set (terms : Array Term 46#usize) (decoded : Array Decoded 46#usize)
    (index : Std.Usize) (inside : index.val < 46) (next : Decoded)
    (prior : DecodedPrefix terms decoded index.val)
    (valid : DecodedTerm (rawAt terms ⟨index.val, inside⟩) next) :
    DecodedPrefix terms (decoded.set index next) (index.val + 1) := by
  intro cell before_next
  unfold decodedAt
  by_cases before : cell.val < index.val
  · have same := Array.getElem_Nat_set_ne decoded index cell.val next (by simp) (by omega)
    change (decoded.set index next).val[cell.val]'(by simp) = decoded.val[cell.val]'(by simp) at same
    exact (congrArg (DecodedTerm (rawAt terms cell)) same).mpr (prior cell before)
  · have at_index : index.val = cell.val := by omega
    have same := Array.getElem_Nat_set_eq decoded index cell.val next (by simp) at_index
    change (decoded.set index next).val[cell.val]'(by simp) = next at same
    have at_raw : (⟨index.val, inside⟩ : Fin 46) = cell := Fin.ext at_index
    exact (congrArg (DecodedTerm (rawAt terms cell)) same).mpr (by simpa only [at_raw] using valid)

theorem admit_loop_spec (terms : Array Term 46#usize) (initial : Array Decoded 46#usize) :
    admit_loop terms initial 0#usize ⦃ returned => match returned with
      | .Ok decoded => DecodedInput terms decoded
      | .Err error => RowRefusal terms error ⦄ := by
  unfold admit_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => 46 - index.val)
    (inv := fun (decoded, index) => index.val ≤ 46 ∧ DecodedPrefix terms decoded index.val)
    (post := fun returned => match returned with
      | .Ok decoded => DecodedInput terms decoded
      | .Err error => RowRefusal terms error)
    (body := fun (decoded, index) => admit_loop.body terms decoded index)
    (x := (initial, 0#usize))
  · rintro ⟨decoded, index⟩ ⟨count, prior⟩
    dsimp only
    by_cases inside : index.val < 46
    · have active : index < 46#usize := inside
      obtain ⟨raw, read, at_raw⟩ := spec_imp_exists
        (Array.index_usize_spec terms index (by simpa using inside))
      obtain ⟨result, called, checked⟩ := spec_imp_exists (decode_spec raw index)
      have same_raw : raw = rawAt terms ⟨index.val, inside⟩ := at_raw
      rw [same_raw] at checked
      cases result with
      | Err error =>
        simp only [admit_loop.body, if_pos active, read, bind_tc_ok, called,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨index, inside, decoded_prefix_finite terms decoded _ prior, checked⟩
      | Ok next =>
        obtain ⟨updated, updated_call, updated_eq⟩ := spec_imp_exists
          (Array.update_spec decoded index next (by scalar_tac))
        subst updated
        obtain ⟨advanced, advanced_call, advanced_eq⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have advanced_count : advanced.val = index.val + 1 := by scalar_tac
        simp only [admit_loop.body, if_pos active, read, bind_tc_ok, called,
          core.result.Result.Insts.CoreOpsTry.branch, updated_call, advanced_call, spec_ok]
        refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
        rw [advanced_count]
        exact decoded_prefix_set terms decoded index inside next prior checked
    · have inactive : ¬index < 46#usize := inside
      have final_count : index.val = 46 := by omega
      simp only [admit_loop.body, if_neg inactive, spec_ok]
      simpa only [DecodedInput, final_count] using prior
  · simp only [UScalar.ofNatCore_val_eq]
    exact ⟨by decide, fun _ inside => False.elim (by omega)⟩

theorem admit_spec (terms : Array Term 46#usize) :
    admit terms ⦃ returned => match returned with
      | .Ok decoded => DecodedInput terms decoded
      | .Err error => RowRefusal terms error ⦄ := by
  exact admit_loop_spec terms _

theorem decoded_input_admitted (terms : Array Term 46#usize) (state : Admitted)
    (valid : DecodedInput terms state) : InputAdmitted terms :=
  decoded_prefix_finite terms state.terms 46 valid

theorem row_refusal_invalid (terms : Array Term 46#usize) (error : reference.quartic.Error)
    (refused : RowRefusal terms error) : ¬InputAdmitted terms := by
  obtain ⟨index, inside, _, factor, _, nonfinite, _⟩ := refused
  intro admitted
  have finite := admitted ⟨index.val, inside⟩ inside factor
  omega

theorem row_refusal_capacity_excluded (terms : Array Term 46#usize) :
    ¬RowRefusal terms .Capacity := by
  rintro ⟨_, _, _, _, _, _, impossible⟩
  cases impossible

end Navier.SourceProofs.Arithmetic.QuarticAdmission
