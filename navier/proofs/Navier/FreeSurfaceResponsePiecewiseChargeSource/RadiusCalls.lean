import Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations

/-! Exact successful-call meanings for the final emitted radius checker.
All integer arithmetic is tied to its actual returned operands. Candidate
validation and comparisons remain part of the source program. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls

open WordMeaning
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev Words := radius.RadiusWordsV1
abbrev Ratio := radius.kernel.Ratio
abbrev RadiusError := radius.RadiusRefusal

def radiusValue (word : Words) : ℚ :=
  (word.significand.val : ℚ)*(2 : ℚ)^word.exponent.val

def ratioValue (value : Ratio) : ℚ :=
  (natDenote value.numerator : ℚ)/(natDenote value.denominator : ℚ)

def PositiveDenominator (value : Ratio) : Prop := 0<natDenote value.denominator

/-- The actual canonical dyadic format: zero has exponent zero; a nonzero
significand has its high bit set and a bounded signed exponent. -/
def Canonical (word : Words) : Prop :=
  if word.significand=0#u64 then word.exponent=0#i32 else
    word.significand &&& 9223372036854775808#u64≠0#u64 ∧
      -1024 ≤ word.exponent.val ∧ word.exponent.val≤1024

theorem radius_nonnegative (word : Words) : 0≤radiusValue word := by
  unfold radiusValue
  positivity

theorem radius_zero_iff (word : Words) : radiusValue word=0 ↔ word.significand.val=0 := by
  have nonzero : (2 : ℚ)^word.exponent.val≠0 := ne_of_gt (zpow_pos (by norm_num) _)
  simp only [radiusValue,mul_eq_zero,nonzero,or_false,Nat.cast_eq_zero]

theorem ratio_nonnegative (value : Ratio) : 0≤ratioValue value := by
  unfold ratioValue
  positivity

theorem ratio_zero_iff (value : Ratio) (positive : PositiveDenominator value) :
    ratioValue value=0 ↔ natDenote value.numerator=0 := by
  have nonzero : natDenote value.denominator≠0 := Nat.ne_of_gt positive
  simp only [ratioValue,div_eq_zero_iff,Nat.cast_eq_zero,or_iff_left nonzero]

theorem canonical_exponent_bounds (word : Words) (canonical : Canonical word) :
    -1024 ≤ word.exponent.val ∧ word.exponent.val≤1024 := by
  by_cases zero : word.significand=0#u64
  · simp only [Canonical,if_pos zero] at canonical
    rw [canonical]
    decide
  · simp only [Canonical,if_neg zero] at canonical
    exact canonical.2

theorem converted_error_impossible {B E F : Type} (convert : core.convert.From F E)
    (error : E) (context : Context) (output : B) (final : Context)
    (actual : (do
      let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual B convert (.Err error)
      ok (refused,context))=ok (.Ok output,final)) : False := by
  unfold core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual at actual
  cases converted : convert.from error <;> simp [converted] at actual

theorem converted_error_result_impossible {B E F : Type} (convert : core.convert.From F E)
    (error : E) (output : B)
    (actual : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual B convert (.Err error)=ok (.Ok output)) : False := by
  unfold core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual at actual
  cases converted : convert.from error <;> simp [converted] at actual

/- Expose the emitted tuple bind directly. This avoids higher-order inference
through its uncurry continuation and unfolds only the current Try branch. -/
syntax "radius_context_step " ident ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| radius_context_step $value:ident $context:ident $called:ident $tail:ident at $actual:ident) =>
    `(tactic|
      (obtain ⟨⟨returned,$context⟩,$called,$tail⟩ := bind_success _ _ _ $actual
       simp only [uncurry_apply_pair] at $tail:ident
       have has_value : ∃ input,returned=core.result.Result.Ok input := by
         cases returned with
         | Ok input => exact ⟨input,rfl⟩
         | Err error =>
           rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
           exact False.elim (converted_error_impossible _ _ _ _ _ $tail)
       obtain ⟨$value,returnedEq⟩ := has_value
       rw [returnedEq] at $called:ident $tail:ident
       rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
       dsimp! only at $tail:ident))

syntax "radius_pure_step " ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| radius_pure_step $value:ident $called:ident $tail:ident at $actual:ident) =>
    `(tactic|
      (obtain ⟨returned,$called,$tail⟩ := bind_success _ _ _ $actual
       have has_value : ∃ input,returned=core.result.Result.Ok input := by
         cases returned with
         | Ok input => exact ⟨input,rfl⟩
         | Err error =>
           rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
           simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at $tail:ident
       obtain ⟨$value,returnedEq⟩ := has_value
       rw [returnedEq] at $called:ident $tail:ident
       rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
       dsimp! only at $tail:ident))

syntax "radius_context_result_step " ident ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| radius_context_result_step $value:ident $context:ident $called:ident $tail:ident at $actual:ident) =>
    `(tactic|
      (obtain ⟨⟨returned,$context⟩,$called,$tail⟩ := bind_success _ _ _ $actual
       simp only [uncurry_apply_pair] at $tail:ident
       have has_value : ∃ input,returned=core.result.Result.Ok input := by
         cases returned with
         | Ok input => exact ⟨input,rfl⟩
         | Err error =>
           rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
           exact False.elim (converted_error_result_impossible _ _ _ $tail)
       obtain ⟨$value,returnedEq⟩ := has_value
       rw [returnedEq] at $called:ident $tail:ident
       rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
       dsimp! only at $tail:ident))

theorem validate_successful (word : Words) (actual : radius.validate word=ok (.Ok ())) : Canonical word := by
  unfold radius.validate at actual
  by_cases zero : word.significand=0#u64
  · rw [if_pos zero] at actual
    by_cases nonzero : word.exponent != 0#i32
    · simp [nonzero] at actual
    · simp only [Canonical,if_pos zero]
      scalar_tac
  · rw [if_neg zero] at actual
    have highCall : (1#u64 <<< 63#i32 : Result U64)=ok 9223372036854775808#u64 := rfl
    rw [highCall,bind_tc_ok] at actual
    simp only [lift,bind_tc_ok] at actual
    by_cases clear : word.significand &&& 9223372036854775808#u64=0#u64
    · simp [clear] at actual
    · rw [if_neg clear] at actual
      unfold radius.RADIUS_MIN_EXPONENT radius.RADIUS_MAX_EXPONENT at actual
      by_cases lower : word.exponent<(-1024)#i32
      · simp [lower] at actual
      · rw [if_neg lower] at actual
        by_cases upper : word.exponent>1024#i32
        · simp [upper] at actual
        · exact (by simp only [Canonical,if_neg zero]; exact ⟨clear,by scalar_tac,by scalar_tac⟩)

theorem parts_successful (word mantissa : U64) (power : I32) (negative : Bool)
    (actual : arithmetic.parts word=ok (.Ok (mantissa,power,negative))) :
    Navier.SourceProofs.Word.exponent word<2047 ∧ -1074 ≤ power.val ∧ power.val≤1023 ∧
      (if negative then -(mantissa.val : ℚ) else (mantissa.val : ℚ))*(2 : ℚ)^power.val=
        OriginalWords.wordRational word := by
  obtain ⟨returned,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurfaceResponseResidualSource.WordAdmission.parts_spec word)
  have transport := ReconstructionOperations.parts_call word
  rw [actual,called,bind_tc_ok] at transport
  cases returned with
  | none =>
    change (ok (core.result.Result.Ok (mantissa,power,negative)) : Result (core.result.Result (U64 × I32 × Bool) Refusal))=
      ok (core.result.Result.Err ChargeRefusal.Nonfinite) at transport
    cases transport
  | some part =>
    change ok (core.result.Result.Ok (mantissa,power,negative))=
      ok (core.result.Result.Ok (part.mantissa,part.exponent,part.negative)) at transport
    have components := core.result.Result.Ok.inj (Result.ok.inj transport)
    have mantissaEq := congrArg Prod.fst components
    have powerEq := congrArg (fun pair : U64 × I32 × Bool => pair.2.1) components
    have negativeEq := congrArg (fun pair : U64 × I32 × Bool => pair.2.2) components
    change mantissa=part.mantissa at mantissaEq
    change power=part.exponent at powerEq
    change negative=part.negative at negativeEq
    rw [mantissaEq,powerEq,negativeEq]
    refine ⟨meaning.2.finite,meaning.2.lower,meaning.2.upper,?_⟩
    simpa only [OriginalWords.wordRational,Navier.FreeSurfaceResponseResidualSource.WordAdmission.partsValue] using meaning.2.exact

theorem zero_successful (value : Ratio) (empty : Bool)
    (actual : radius.kernel.zero value=ok empty) : empty=true ↔ natDenote value.numerator=0 := by
  exact ArithmeticFacts.is_zero_successful value.numerator empty actual

theorem denominator_zero_successful (value : ExactChargeRatio) (empty : Bool)
    (actual : radius.kernel.denominator_zero value=ok empty) : empty=true ↔ natDenote value.denominator=0 := by
  simp only [radius.kernel.denominator_zero,ExactChargeRatio.impl.denominator,reference.NonZeroRegister.register,bind_tc_ok] at actual
  exact ArithmeticFacts.is_zero_successful value.denominator empty actual

private theorem register_clone_call {N : Usize} (value : Register N) :
    reference.Register.Insts.CoreCloneClone.clone value=ok value := by
  have same : reference.Register.Insts.CoreCloneClone.clone value=
      NavierArithmeticSource.reference.Register.Insts.CoreCloneClone.clone value := rfl
  rw [same]
  exact Navier.SourceProofs.Arithmetic.clone_spec value

theorem original_ratio_successful (ctx : Context) (value : ExactChargeRatio) (output : Ratio) (next : Context)
    (actual : radius.kernel.original_ratio ctx value=ok (.Ok output,next)) :
    0<natDenote value.denominator ∧ PositiveDenominator output ∧ ratioValue output=OriginalWords.quotient value := by
  unfold radius.kernel.original_ratio at actual
  obtain ⟨invalid,invalidCall,tail⟩ := bind_success _ _ _ actual
  have invalidMeaning := denominator_zero_successful value invalid invalidCall
  cases invalid with
  | true => simp at tail
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,ExactChargeRatio.impl.numerator,bind_tc_ok] at tail
    radius_context_step noted afterNote noteCall tail at tail
    simp only [ExactChargeRatio.impl.denominator,reference.NonZeroRegister.register,bind_tc_ok] at tail
    radius_context_step noted1 afterNote1 noteCall1 tail at tail
    simp only [register_clone_call,bind_tc_ok] at tail
    have same : ({numerator := value.numerator,denominator := value.denominator} : Ratio)=output := by
      exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
    rw [←same]
    have positive : 0<natDenote value.denominator := by
      simp only [Bool.false_eq_true,false_iff] at invalidMeaning
      exact Nat.pos_of_ne_zero invalidMeaning
    exact ⟨positive,positive,rfl⟩

def pack (ctx : Context) (numerator denominator : Register 160#usize) (power : I32) :
    Result (core.result.Result Ratio RadiusError × Context) := do
  if power>=0#i32 then
    let amount ← lift (IScalar.hcast .Usize power)
    let (returned,next) ← arithmetic.Context.shift ctx numerator amount
    let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
    match branch with
    | .Continue shifted => ok (.Ok {numerator := shifted,denominator},next)
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Ratio
        radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal residual
      ok (error,next)
  else
    let positive ← -. power
    let amount ← lift (IScalar.hcast .Usize positive)
    let (returned,next) ← arithmetic.Context.shift ctx denominator amount
    let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
    match branch with
    | .Continue shifted => ok (.Ok {numerator,denominator := shifted},next)
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Ratio
        radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal residual
      ok (error,next)

theorem pack_successful (ctx : Context) (numerator denominator : Register 160#usize) (power : I32)
    (unitDenominator : natDenote denominator=1) (lower : -1074 ≤ power.val) (upper : power.val≤1024)
    (output : Ratio) (next : Context)
    (actual : pack ctx numerator denominator power=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=(natDenote numerator : ℚ)*(2 : ℚ)^power.val := by
  unfold pack at actual
  by_cases nonnegative : power>=0#i32
  · rw [if_pos nonnegative] at actual
    have castValue : ((IScalar.hcast .Usize power).val : ℤ)=power.val := by
      have cast := IScalar.hcast_inBounds_spec .Usize power (by scalar_tac)
      simpa only [lift,spec_ok] using cast
    simp only [lift,bind_tc_ok] at actual
    radius_context_step shifted after shiftCall tail at actual
    have shiftedValue := ReconstructionOperations.shift_successful ctx numerator (IScalar.hcast .Usize power) shifted after shiftCall
    have same : ({numerator := shifted,denominator} : Ratio)=output := by
      exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
    rw [←same]
    refine ⟨by simpa only [PositiveDenominator,unitDenominator] using (by decide : 0<1),?_⟩
    simp only [ratioValue,unitDenominator,Nat.cast_one,div_one,shiftedValue,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [←zpow_natCast,castValue]
  · rw [if_neg nonnegative] at actual
    obtain ⟨positive,negCall,negValue⟩ := spec_imp_exists (IScalar.neg_step power (by scalar_tac))
    have nativeNeg : (-. power : Result I32)=ok positive := negCall
    have positiveValue : positive.val= -power.val := negValue
    rw [nativeNeg,bind_tc_ok] at actual
    have castValue : ((IScalar.hcast .Usize positive).val : ℤ)= -power.val := by
      have cast := IScalar.hcast_inBounds_spec .Usize positive (by scalar_tac)
      simpa only [lift,spec_ok,positiveValue] using cast
    simp only [lift,bind_tc_ok] at actual
    radius_context_step shifted after shiftCall tail at actual
    have shiftedValue := ReconstructionOperations.shift_successful ctx denominator (IScalar.hcast .Usize positive) shifted after shiftCall
    rw [unitDenominator,one_mul] at shiftedValue
    have same : ({numerator,denominator := shifted} : Ratio)=output := by
      exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
    rw [←same]
    refine ⟨?_,?_⟩
    · change 0<natDenote shifted
      rw [shiftedValue]
      positivity
    · simp only [ratioValue,shiftedValue,Nat.cast_pow,Nat.cast_ofNat]
      rw [←zpow_natCast,castValue,zpow_neg,div_inv_eq_mul]

theorem represented_successful (ctx : Context) (word : Words) (output : Ratio) (next : Context)
    (actual : radius.kernel.represented ctx word=ok (.Ok output,next)) :
    Canonical word ∧ PositiveDenominator output ∧ ratioValue output=radiusValue word := by
  unfold radius.kernel.represented at actual
  radius_pure_step validated validateCall tail at actual
  cases validated
  have canonical := validate_successful word validateCall
  radius_context_step numerator afterNumerator numeratorCall tail at tail
  radius_context_step denominator afterDenominator denominatorCall tail at tail
  have numeratorValue := ArithmeticFacts.natural_successful 160#usize ctx word.significand numerator afterNumerator numeratorCall
  have denominatorValue := ArithmeticFacts.natural_successful 160#usize afterNumerator 1#u64 denominator afterDenominator denominatorCall
  have bounds := canonical_exponent_bounds word canonical
  change pack afterDenominator numerator denominator word.exponent=ok (.Ok output,next) at tail
  have result := pack_successful afterDenominator numerator denominator word.exponent
    (by simpa using denominatorValue) (by omega) bounds.2 output next tail
  exact ⟨canonical,result.1,by simpa only [numeratorValue,radiusValue] using result.2⟩

theorem duration_successful (ctx : Context) (word : U64) (output : Ratio) (next : Context)
    (actual : radius.kernel.duration ctx word=ok (.Ok output,next)) :
    Navier.SourceProofs.Word.exponent word<2047 ∧ 0<OriginalWords.wordRational word ∧
      PositiveDenominator output ∧ ratioValue output=OriginalWords.wordRational word := by
  unfold radius.kernel.duration at actual
  obtain ⟨returned,partsCall,tail⟩ := bind_success _ _ _ actual
  obtain ⟨mapped,mappedCall,tail⟩ := bind_success _ _ _ tail
  cases mapped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok data =>
    rcases data with ⟨mantissa,power,negative⟩
    have returnedEq := map_err_success _ returned () _ mappedCall
    rw [returnedEq] at partsCall
    have partsMeaning := parts_successful word mantissa power negative partsCall
    rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    dsimp! only at tail
    by_cases zero : mantissa=0#u64
    · simp [zero] at tail
    · rw [if_neg zero] at tail
      cases negative with
      | true => simp at tail
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte] at tail
        radius_context_step numerator afterNumerator numeratorCall tail at tail
        radius_context_step denominator afterDenominator denominatorCall tail at tail
        have numeratorValue := ArithmeticFacts.natural_successful 160#usize ctx mantissa numerator afterNumerator numeratorCall
        have denominatorValue := ArithmeticFacts.natural_successful 160#usize afterNumerator 1#u64 denominator afterDenominator denominatorCall
        change pack afterDenominator numerator denominator power=ok (.Ok output,next) at tail
        have result := pack_successful afterDenominator numerator denominator power
          (by simpa using denominatorValue) partsMeaning.2.1 (by omega) output next tail
        have exactValue : (mantissa.val : ℚ)*(2 : ℚ)^power.val=OriginalWords.wordRational word := by
          simpa only [Bool.false_eq_true,↓reduceIte] using partsMeaning.2.2.2
        have positive : 0<OriginalWords.wordRational word := by
          rw [←exactValue]
          have positiveMantissa : 0<mantissa.val := by scalar_tac
          positivity
        exact ⟨partsMeaning.1,positive,result.1,by simpa only [numeratorValue,exactValue] using result.2⟩

theorem square_successful (ctx : Context) (input output : Ratio) (positive : PositiveDenominator input)
    (next : Context) (actual : radius.kernel.square ctx input=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=ratioValue input^2 := by
  unfold radius.kernel.square at actual
  radius_context_step numerator afterNumerator numeratorCall tail at actual
  radius_context_step denominator afterDenominator denominatorCall tail at tail
  have numeratorValue := ArithmeticFacts.mul_nat_successful 160#usize ctx input.numerator input.numerator numerator afterNumerator numeratorCall
  have denominatorValue := ArithmeticFacts.mul_nat_successful 160#usize afterNumerator input.denominator input.denominator denominator afterDenominator denominatorCall
  have same : ({numerator,denominator} : Ratio)=output := by
    exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
  rw [←same]
  refine ⟨?_,?_⟩
  · change 0<natDenote denominator
    rw [denominatorValue]
    exact Nat.mul_pos positive positive
  · have nonzero : (natDenote input.denominator : ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt positive
    simp only [ratioValue,numeratorValue,denominatorValue,Nat.cast_mul]
    field_simp

theorem product_successful (ctx : Context) (left right output : Ratio)
    (leftPositive : PositiveDenominator left) (rightPositive : PositiveDenominator right)
    (next : Context) (actual : radius.kernel.product ctx left right=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=ratioValue left*ratioValue right := by
  unfold radius.kernel.product at actual
  radius_context_step numerator afterNumerator numeratorCall tail at actual
  radius_context_step denominator afterDenominator denominatorCall tail at tail
  have numeratorValue := ArithmeticFacts.mul_nat_successful 160#usize ctx left.numerator right.numerator numerator afterNumerator numeratorCall
  have denominatorValue := ArithmeticFacts.mul_nat_successful 160#usize afterNumerator left.denominator right.denominator denominator afterDenominator denominatorCall
  have same : ({numerator,denominator} : Ratio)=output := by
    exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
  rw [←same]
  refine ⟨?_,?_⟩
  · change 0<natDenote denominator
    rw [denominatorValue]
    exact Nat.mul_pos leftPositive rightPositive
  · have leftNonzero : (natDenote left.denominator : ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt leftPositive
    have rightNonzero : (natDenote right.denominator : ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt rightPositive
    simp only [ratioValue,numeratorValue,denominatorValue,Nat.cast_mul]
    field_simp

theorem divided_successful (ctx : Context) (input output : Ratio) (divisor : U64)
    (positive : PositiveDenominator input) (divisorPositive : 0<divisor.val) (next : Context)
    (actual : radius.kernel.divided ctx input divisor=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=ratioValue input/(divisor.val : ℚ) := by
  unfold radius.kernel.divided at actual
  radius_context_step denominator after denominatorCall tail at actual
  have denominatorValue := ArithmeticFacts.word_nat_successful ctx input.denominator denominator divisor after denominatorCall
  have same : ({input with denominator} : Ratio)=output := by
    exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
  rw [←same]
  refine ⟨?_,?_⟩
  · change 0<natDenote denominator
    rw [denominatorValue]
    exact Nat.mul_pos positive divisorPositive
  · have nonzero : (natDenote input.denominator : ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt positive
    have divisorNonzero : (divisor.val : ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt divisorPositive
    simp only [ratioValue,denominatorValue,Nat.cast_mul]
    field_simp

private theorem magnitude_of_nonnegative {N : Usize} (input : Integer N) (nonnegative : 0≤ intDenote input) :
    (natDenote input.magnitude : ℤ)=intDenote input := by
  change (natDenote input.magnitude : ℤ)=if input.negative then -(natDenote input.magnitude : ℤ) else (natDenote input.magnitude : ℤ)
  change 0≤ if input.negative then -(natDenote input.magnitude : ℤ) else (natDenote input.magnitude : ℤ) at nonnegative
  cases sign : input.negative with
  | false => simp only [Bool.false_eq_true,↓reduceIte]
  | true =>
    simp only [sign,↓reduceIte] at nonnegative ⊢
    have lower : (0 : ℤ)≤natDenote input.magnitude := Int.natCast_nonneg _
    omega

theorem add_successful (ctx : Context) (left right output : Ratio)
    (leftPositive : PositiveDenominator left) (rightPositive : PositiveDenominator right)
    (next : Context) (actual : radius.kernel.add ctx left right=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=ratioValue left+ratioValue right := by
  unfold radius.kernel.add at actual
  radius_context_step leftProduct afterLeft leftCall tail at actual
  radius_context_step rightProduct afterRight rightCall tail at tail
  have leftValue := ArithmeticFacts.mul_nat_successful 160#usize ctx left.numerator right.denominator leftProduct afterLeft leftCall
  have rightValue := ArithmeticFacts.mul_nat_successful 160#usize afterLeft right.numerator left.denominator rightProduct afterRight rightCall
  obtain ⟨leftSigned,leftSignedCall,tail⟩ := bind_success _ _ _ tail
  obtain ⟨rightSigned,rightSignedCall,tail⟩ := bind_success _ _ _ tail
  have leftSignedValue : intDenote leftSigned=(natDenote leftProduct : ℤ) := by
    simpa only [Bool.false_eq_true,↓reduceIte] using ArithmeticFacts.signed_successful leftProduct false leftSigned leftSignedCall
  have rightSignedValue : intDenote rightSigned=(natDenote rightProduct : ℤ) := by
    simpa only [Bool.false_eq_true,↓reduceIte] using ArithmeticFacts.signed_successful rightProduct false rightSigned rightSignedCall
  radius_context_step added afterAdd addCall tail at tail
  have addedValue := ArithmeticFacts.add_successful afterRight leftSigned rightSigned added afterAdd addCall
  have nonnegative : 0≤ intDenote added := by rw [addedValue,leftSignedValue,rightSignedValue]; positivity
  have magnitudeValue : natDenote added.magnitude=natDenote leftProduct+natDenote rightProduct := by
    have exactInteger : (natDenote added.magnitude : ℤ)=(natDenote leftProduct : ℤ)+(natDenote rightProduct : ℤ) := by
      rw [magnitude_of_nonnegative added nonnegative,addedValue,leftSignedValue,rightSignedValue]
    exact_mod_cast exactInteger
  radius_context_step denominator afterDenominator denominatorCall tail at tail
  have denominatorValue := ArithmeticFacts.mul_nat_successful 160#usize afterAdd left.denominator right.denominator denominator afterDenominator denominatorCall
  have same : ({numerator := added.magnitude,denominator} : Ratio)=output := by
    exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
  rw [←same]
  refine ⟨?_,?_⟩
  · change 0<natDenote denominator
    rw [denominatorValue]
    exact Nat.mul_pos leftPositive rightPositive
  · have leftNonzero : (natDenote left.denominator : ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt leftPositive
    have rightNonzero : (natDenote right.denominator : ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt rightPositive
    simp only [ratioValue,magnitudeValue,leftValue,rightValue,denominatorValue,Nat.cast_add,Nat.cast_mul]
    field_simp

private theorem compare_call {N : Usize} (left right : Register N) :
    free_surface.response.residual.arithmetic.compare left right=
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.compare left right := rfl

theorem at_least_successful (ctx : Context) (left right : Ratio)
    (leftPositive : PositiveDenominator left) (rightPositive : PositiveDenominator right) (next : Context)
    (actual : radius.kernel.at_least ctx left right=ok (.Ok true,next)) : ratioValue right≤ratioValue left := by
  unfold radius.kernel.at_least at actual
  radius_context_step leftProduct afterLeft leftCall tail at actual
  radius_context_step rightProduct afterRight rightCall tail at tail
  have leftValue := ArithmeticFacts.mul_nat_successful 160#usize ctx left.numerator right.denominator leftProduct afterLeft leftCall
  have rightValue := ArithmeticFacts.mul_nat_successful 160#usize afterLeft right.numerator left.denominator rightProduct afterRight rightCall
  obtain ⟨order,orderCall,tail⟩ := bind_success _ _ _ tail
  rw [compare_call] at orderCall
  have specification := Navier.FreeSurfaceResponseResidualSource.RegisterOps.compare_spec leftProduct rightProduct
  have ordered : Navier.SourceProofs.Inventory.Ordered (natDenote leftProduct) (natDenote rightProduct) order := by
    simpa only [orderCall,spec_ok] using specification
  have cross : natDenote rightProduct≤natDenote leftProduct := by
    cases order with
    | lt => simp at tail
    | eq => change natDenote leftProduct=natDenote rightProduct at ordered; omega
    | gt => change natDenote rightProduct<natDenote leftProduct at ordered; omega
  unfold ratioValue
  apply (div_le_div_iff₀ (by exact_mod_cast rightPositive : (0 : ℚ)<natDenote right.denominator)
    (by exact_mod_cast leftPositive : (0 : ℚ)<natDenote left.denominator)).2
  have crossExact : natDenote right.numerator*natDenote left.denominator≤
      natDenote left.numerator*natDenote right.denominator := by rw [←rightValue,←leftValue]; exact cross
  exact_mod_cast crossExact

structure TargetsMeaning (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : ExactCellCharge) (output : radius.kernel.Targets) : Prop where
  prior_canonical : Canonical prior.words
  duration_finite : Navier.SourceProofs.Word.exponent durationWord<2047
  duration_positive : 0<OriginalWords.wordRational durationWord
  momentum_denominator : 0<natDenote charge.momentum.denominator
  kinematic_denominator : 0<natDenote charge.kinematic.denominator
  momentum_nonnegative : 0≤OriginalWords.quotient charge.momentum
  kinematic_nonnegative : 0≤OriginalWords.quotient charge.kinematic
  combined_positive : PositiveDenominator output.combined
  kinematic_positive : PositiveDenominator output.kinematic
  combined_value : ratioValue output.combined=radiusValue prior.words^2+OriginalWords.quotient charge.momentum/4
  kinematic_value : ratioValue output.kinematic=OriginalWords.wordRational durationWord*OriginalWords.quotient charge.kinematic/2

theorem targets_successful (ctx : Context) (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : ExactCellCharge) (output : radius.kernel.Targets) (next : Context)
    (actual : radius.kernel.targets ctx prior durationWord charge=ok (.Ok output,next)) :
    TargetsMeaning prior durationWord charge output := by
  unfold radius.kernel.targets at actual
  radius_context_step represented afterPrior representedCall tail at actual
  have representedMeaning := represented_successful ctx prior.words represented afterPrior representedCall
  radius_context_step squared afterSquare squareCall tail at tail
  have squareMeaning := square_successful afterPrior represented squared representedMeaning.2.1 afterSquare squareCall
  simp only [ExactCellCharge.impl.momentum,bind_tc_ok] at tail
  radius_context_step momentum afterMomentum momentumCall tail at tail
  have momentumMeaning := original_ratio_successful afterSquare charge.momentum momentum afterMomentum momentumCall
  radius_context_step quarter afterQuarter quarterCall tail at tail
  have quarterMeaning := divided_successful afterMomentum momentum quarter 4#u64 momentumMeaning.2.1 (by decide) afterQuarter quarterCall
  radius_context_step combined afterCombined combinedCall tail at tail
  have combinedMeaning := add_successful afterQuarter squared quarter combined squareMeaning.1 quarterMeaning.1 afterCombined combinedCall
  radius_context_step duration afterDuration durationCall tail at tail
  have durationMeaning := duration_successful afterCombined durationWord duration afterDuration durationCall
  simp only [ExactCellCharge.impl.kinematic,bind_tc_ok] at tail
  radius_context_step kinematic afterKinematic kinematicCall tail at tail
  have kinematicMeaning := original_ratio_successful afterDuration charge.kinematic kinematic afterKinematic kinematicCall
  radius_context_step product afterProduct productCall tail at tail
  have productMeaning := product_successful afterKinematic duration kinematic product durationMeaning.2.2.1 kinematicMeaning.2.1 afterProduct productCall
  radius_context_step half afterHalf halfCall tail at tail
  have halfMeaning := divided_successful afterProduct product half 2#u64 productMeaning.1 (by decide) afterHalf halfCall
  have same : ({combined,kinematic := half} : radius.kernel.Targets)=output := by
    exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
  rw [←same]
  refine {
    prior_canonical := representedMeaning.1
    duration_finite := durationMeaning.1
    duration_positive := durationMeaning.2.1
    momentum_denominator := momentumMeaning.1
    kinematic_denominator := kinematicMeaning.1
    momentum_nonnegative := by unfold OriginalWords.quotient; positivity
    kinematic_nonnegative := by unfold OriginalWords.quotient; positivity
    combined_positive := combinedMeaning.1
    kinematic_positive := halfMeaning.1
    combined_value := ?_
    kinematic_value := ?_
  }
  · simpa only [squareMeaning.2,representedMeaning.2.2,quarterMeaning.2,momentumMeaning.2.2,
      show (4#u64 : U64).val=4 from rfl,Nat.cast_ofNat] using combinedMeaning.2
  · simpa only [productMeaning.2,durationMeaning.2.2.2,kinematicMeaning.2.2,
      show (2#u64 : U64).val=2 from rfl,Nat.cast_ofNat] using halfMeaning.2

private def rootPipeline (ctx : Context) (target : Ratio) (word : Words) :
    Result (core.result.Result Ratio RadiusError × Context) := do
  let (returned,after) ← radius.kernel.represented ctx word
  let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
  match branch with
  | .Continue represented =>
    let (returned1,after1) ← radius.kernel.square after represented
    let branch1 ← core.result.Result.Insts.CoreOpsTry.branch returned1
    match branch1 with
    | .Continue squared =>
      let (returned2,after2) ← radius.kernel.at_least after1 squared target
      let branch2 ← core.result.Result.Insts.CoreOpsTry.branch returned2
      match branch2 with
      | .Continue accepted =>
        if accepted then ok (.Ok represented,after2) else ok (.Err radius.RadiusRefusal.InsufficientRoot,after2)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Ratio
          (core.convert.FromSame RadiusError) residual
        ok (error,after2)
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Ratio
        (core.convert.FromSame RadiusError) residual
      ok (error,after1)
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Ratio
      (core.convert.FromSame RadiusError) residual
    ok (error,after)

private theorem root_pipeline_successful (ctx : Context) (target : Ratio) (positive : PositiveDenominator target)
    (word : Words) (output : Ratio) (next : Context)
    (actual : rootPipeline ctx target word=ok (.Ok output,next)) :
    Canonical word ∧ PositiveDenominator output ∧ ratioValue output=radiusValue word ∧
      ratioValue target≤radiusValue word^2 := by
  unfold rootPipeline at actual
  radius_context_step represented afterRepresented representedCall tail at actual
  have representedMeaning := represented_successful ctx word represented afterRepresented representedCall
  radius_context_step squared afterSquare squareCall tail at tail
  have squareMeaning := square_successful afterRepresented represented squared representedMeaning.2.1 afterSquare squareCall
  radius_context_step accepted afterCompared compareCall tail at tail
  cases accepted with
  | false => simp at tail
  | true =>
    simp only [↓reduceIte] at tail
    have compared := at_least_successful afterSquare squared target squareMeaning.1 positive afterCompared compareCall
    have same : represented=output := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
    rw [←same]
    refine ⟨representedMeaning.1,representedMeaning.2.1,representedMeaning.2.2,?_⟩
    simpa only [squareMeaning.2,representedMeaning.2.2] using compared

theorem root_check_successful (ctx : Context) (target : Ratio) (positive : PositiveDenominator target)
    (word : Words) (output : Ratio) (next : Context)
    (actual : radius.kernel.root_check ctx target word=ok (.Ok output,next)) :
    Canonical word ∧ PositiveDenominator output ∧ ratioValue output=radiusValue word ∧
      ratioValue target≤radiusValue word^2 ∧ (ratioValue target=0 → radiusValue word=0) := by
  unfold radius.kernel.root_check at actual
  obtain ⟨empty,zeroCall,tail⟩ := bind_success _ _ _ actual
  have zeroMeaning := zero_successful target empty zeroCall
  have contact : (natDenote target.numerator=0 → word.significand=0#u64) ∧
      rootPipeline ctx target word=ok (.Ok output,next) := by
    cases empty with
    | false =>
      simp only [Bool.false_eq_true,false_iff] at zeroMeaning
      simp only [Bool.false_eq_true,↓reduceIte] at tail
      exact ⟨fun zero => False.elim (zeroMeaning zero),tail⟩
    | true =>
      simp only [↓reduceIte] at tail
      by_cases wrong : word.significand != 0#u64
      · simp [wrong] at tail
      · rw [if_neg wrong] at tail
        have zeroWord : word.significand=0#u64 := by scalar_tac
        exact ⟨fun _ => zeroWord,tail⟩
  have result := root_pipeline_successful ctx target positive word output next contact.2
  refine ⟨result.1,result.2.1,result.2.2.1,result.2.2.2,?_⟩
  intro zeroValue
  have zeroWord := contact.1 ((ratio_zero_iff target positive).mp zeroValue)
  apply (radius_zero_iff word).2
  rw [zeroWord]
  rfl

private def sumPipeline (ctx : Context) (target : Ratio) (word : Words) :
    Result (core.result.Result Unit RadiusError × Context) := do
  let (returned,after) ← radius.kernel.represented ctx word
  let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
  match branch with
  | .Continue represented =>
    let (returned1,after1) ← radius.kernel.at_least after represented target
    let branch1 ← core.result.Result.Insts.CoreOpsTry.branch returned1
    match branch1 with
    | .Continue accepted =>
      if accepted then ok (.Ok (),after1) else ok (.Err radius.RadiusRefusal.InsufficientSum,after1)
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
        (core.convert.FromSame RadiusError) residual
      ok (error,after1)
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Unit
      (core.convert.FromSame RadiusError) residual
    ok (error,after)

private theorem sum_pipeline_successful (ctx : Context) (target : Ratio) (positive : PositiveDenominator target)
    (word : Words) (next : Context)
    (actual : sumPipeline ctx target word=ok (.Ok (),next)) :
    Canonical word ∧ ratioValue target≤radiusValue word := by
  unfold sumPipeline at actual
  radius_context_step represented afterRepresented representedCall tail at actual
  have representedMeaning := represented_successful ctx word represented afterRepresented representedCall
  radius_context_step accepted afterCompared compareCall tail at tail
  cases accepted with
  | false => simp at tail
  | true =>
    have compared := at_least_successful afterRepresented represented target representedMeaning.2.1 positive afterCompared compareCall
    exact ⟨representedMeaning.1,by simpa only [representedMeaning.2.2] using compared⟩

theorem sum_check_successful (ctx : Context) (first second : Ratio)
    (firstPositive : PositiveDenominator first) (secondPositive : PositiveDenominator second)
    (word : Words) (next : Context)
    (actual : radius.kernel.sum_check ctx first second word=ok (.Ok (),next)) :
    Canonical word ∧ ratioValue first+ratioValue second≤radiusValue word ∧
      (ratioValue first+ratioValue second=0 → radiusValue word=0) := by
  unfold radius.kernel.sum_check at actual
  radius_context_step added afterAdd addCall tail at actual
  have addMeaning := add_successful ctx first second added firstPositive secondPositive afterAdd addCall
  obtain ⟨empty,zeroCall,tail⟩ := bind_success _ _ _ tail
  have zeroMeaning := zero_successful added empty zeroCall
  have contact : (natDenote added.numerator=0 → word.significand=0#u64) ∧
      sumPipeline afterAdd added word=ok (.Ok (),next) := by
    cases empty with
    | false =>
      simp only [Bool.false_eq_true,false_iff] at zeroMeaning
      simp only [Bool.false_eq_true,↓reduceIte] at tail
      exact ⟨fun zero => False.elim (zeroMeaning zero),tail⟩
    | true =>
      simp only [↓reduceIte] at tail
      by_cases wrong : word.significand != 0#u64
      · simp [wrong] at tail
      · rw [if_neg wrong] at tail
        have zeroWord : word.significand=0#u64 := by scalar_tac
        exact ⟨fun _ => zeroWord,tail⟩
  have result := sum_pipeline_successful afterAdd added addMeaning.1 word next contact.2
  refine ⟨result.1,by simpa only [addMeaning.2] using result.2,?_⟩
  intro zeroValue
  have zeroAdded : ratioValue added=0 := addMeaning.2.trans zeroValue
  have zeroWord := contact.1 ((ratio_zero_iff added addMeaning.1).mp zeroAdded)
  apply (radius_zero_iff word).2
  rw [zeroWord]
  rfl

structure EvaluationMeaning (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : ExactCellCharge) (candidates : radius.RadiusCandidates) (output : radius.RadiusAssessment) : Prop where
  prior_canonical : Canonical prior.words
  combined_canonical : Canonical candidates.combined_root
  kinematic_canonical : Canonical candidates.kinematic_root
  returned_canonical : Canonical output.radius.words
  duration_finite : Navier.SourceProofs.Word.exponent durationWord<2047
  duration_positive : 0<OriginalWords.wordRational durationWord
  momentum_denominator : 0<natDenote charge.momentum.denominator
  kinematic_denominator : 0<natDenote charge.kinematic.denominator
  momentum_nonnegative : 0≤OriginalWords.quotient charge.momentum
  kinematic_nonnegative : 0≤OriginalWords.quotient charge.kinematic
  returned_words : output.radius.words=candidates.next
  combined_bound : radiusValue prior.words^2+OriginalWords.quotient charge.momentum/4≤radiusValue candidates.combined_root^2
  kinematic_bound : OriginalWords.wordRational durationWord*OriginalWords.quotient charge.kinematic/2≤radiusValue candidates.kinematic_root^2
  sum_bound : radiusValue candidates.combined_root+radiusValue candidates.kinematic_root≤radiusValue output.radius.words
  zero_targets : radiusValue prior.words^2+OriginalWords.quotient charge.momentum/4=0 →
    OriginalWords.wordRational durationWord*OriginalWords.quotient charge.kinematic/2=0 → radiusValue output.radius.words=0

/-- Every inequality is derived from an actual accepted comparison in the
emitted checker. The candidates are data, never supplied root certificates. -/
theorem evaluate_radius_successful (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : ExactCellCharge) (candidates : radius.RadiusCandidates) (output : radius.RadiusAssessment)
    (actual : radius.kernel.evaluate_radius prior durationWord charge candidates=ok (.Ok output)) :
    EvaluationMeaning prior durationWord charge candidates output := by
  unfold radius.kernel.evaluate_radius at actual
  radius_pure_step priorValidated priorCall tail at actual
  cases priorValidated
  radius_pure_step combinedValidated combinedValidateCall tail at tail
  cases combinedValidated
  radius_pure_step kinematicValidated kinematicValidateCall tail at tail
  cases kinematicValidated
  radius_pure_step nextValidated nextValidateCall tail at tail
  cases nextValidated
  obtain ⟨context,_,tail⟩ := bind_success _ _ _ tail
  radius_context_result_step targets afterTargets targetsCall tail at tail
  have targetsMeaning := targets_successful {context with stage := ChargeStage.Combine} prior durationWord charge targets afterTargets targetsCall
  radius_context_result_step first afterFirst firstCall tail at tail
  have firstMeaning := root_check_successful afterTargets targets.combined targetsMeaning.combined_positive
    candidates.combined_root first afterFirst firstCall
  radius_context_result_step second afterSecond secondCall tail at tail
  have secondMeaning := root_check_successful afterFirst targets.kinematic targetsMeaning.kinematic_positive
    candidates.kinematic_root second afterSecond secondCall
  radius_context_result_step accepted afterSum sumCall tail at tail
  cases accepted
  have sumMeaning := sum_check_successful afterSecond first second firstMeaning.2.1 secondMeaning.2.1 candidates.next afterSum sumCall
  have outputEq := core.result.Result.Ok.inj (Result.ok.inj tail)
  have wordsEq : output.radius.words=candidates.next := by rw [←outputEq]
  refine {
    prior_canonical := targetsMeaning.prior_canonical
    combined_canonical := firstMeaning.1
    kinematic_canonical := secondMeaning.1
    returned_canonical := by rw [wordsEq]; exact sumMeaning.1
    duration_finite := targetsMeaning.duration_finite
    duration_positive := targetsMeaning.duration_positive
    momentum_denominator := targetsMeaning.momentum_denominator
    kinematic_denominator := targetsMeaning.kinematic_denominator
    momentum_nonnegative := targetsMeaning.momentum_nonnegative
    kinematic_nonnegative := targetsMeaning.kinematic_nonnegative
    returned_words := wordsEq
    combined_bound := by simpa only [targetsMeaning.combined_value] using firstMeaning.2.2.2.1
    kinematic_bound := by simpa only [targetsMeaning.kinematic_value] using secondMeaning.2.2.2.1
    sum_bound := ?_
    zero_targets := ?_
  }
  · rw [wordsEq]
    simpa only [firstMeaning.2.2.1,secondMeaning.2.2.1] using sumMeaning.2.1
  · intro firstZero secondZero
    have firstTargetZero : ratioValue targets.combined=0 := targetsMeaning.combined_value.trans firstZero
    have secondTargetZero : ratioValue targets.kinematic=0 := targetsMeaning.kinematic_value.trans secondZero
    have firstWordZero := firstMeaning.2.2.2.2 firstTargetZero
    have secondWordZero := secondMeaning.2.2.2.2 secondTargetZero
    rw [wordsEq]
    apply sumMeaning.2.2
    rw [firstMeaning.2.2.1,secondMeaning.2.2.1,firstWordZero,secondWordZero,add_zero]

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.targets_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.targets_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.root_check_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.root_check_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.sum_check_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.sum_check_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.evaluate_radius_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls.evaluate_radius_successful
