import Navier.FreeSurfaceResponsePiecewisePortSource.CommonCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls

/-! Exact successful-call meanings for the emitted port radius checker.
Shared helpers cross lanes only through CommonCalls' emitted-call equalities.
The port functions, the mode loop and the public return are proved here.
Every inequality comes from an actual accepted comparison. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewisePortSource

namespace Navier.FreeSurfaceResponsePiecewisePortSource.PortCalls

open Navier.FreeSurfaceResponsePiecewiseChargeSource
open Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls
  (Words Ratio radiusValue ratioValue Canonical PositiveDenominator)
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev Corner := radius.kernel.port.PortCornerV1
abbrev Candidates := radius.kernel.port.PortCandidates
abbrev Medium := radius.kernel.port.Medium
abbrev Assessment := radius.kernel.port.PortAssessment
abbrev PortError := radius.kernel.port.PortRefusal

/-! Shared helpers, through the emitted-call equalities. -/

theorem validate_successful (word : Words) (actual : radius.validate word=ok (.Ok ())) :
    Canonical word := by
  rw [CommonCalls.radius_validate_call] at actual
  exact RadiusCalls.validate_successful word actual

theorem represented_successful (ctx : Context) (word : Words) (output : Ratio) (next : Context)
    (actual : radius.kernel.represented ctx word=ok (.Ok output,next)) :
    Canonical word ∧ PositiveDenominator output ∧ ratioValue output=radiusValue word := by
  rw [CommonCalls.radius_represented_call] at actual
  exact RadiusCalls.represented_successful ctx word output next actual

theorem square_successful (ctx : Context) (input output : Ratio) (positive : PositiveDenominator input)
    (next : Context) (actual : radius.kernel.square ctx input=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=ratioValue input^2 := by
  rw [CommonCalls.radius_square_call] at actual
  exact RadiusCalls.square_successful ctx input output positive next actual

theorem product_successful (ctx : Context) (left right output : Ratio)
    (leftPositive : PositiveDenominator left) (rightPositive : PositiveDenominator right)
    (next : Context) (actual : radius.kernel.product ctx left right=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=ratioValue left*ratioValue right := by
  rw [CommonCalls.radius_product_call] at actual
  exact RadiusCalls.product_successful ctx left right output leftPositive rightPositive next actual

theorem add_successful (ctx : Context) (left right output : Ratio)
    (leftPositive : PositiveDenominator left) (rightPositive : PositiveDenominator right)
    (next : Context) (actual : radius.kernel.add ctx left right=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=ratioValue left+ratioValue right := by
  rw [CommonCalls.radius_add_call] at actual
  exact RadiusCalls.add_successful ctx left right output leftPositive rightPositive next actual

theorem at_least_successful (ctx : Context) (left right : Ratio)
    (leftPositive : PositiveDenominator left) (rightPositive : PositiveDenominator right) (next : Context)
    (actual : radius.kernel.at_least ctx left right=ok (.Ok true,next)) : ratioValue right≤ratioValue left := by
  rw [CommonCalls.radius_at_least_call] at actual
  exact RadiusCalls.at_least_successful ctx left right leftPositive rightPositive next actual

theorem duration_successful (ctx : Context) (word : U64) (output : Ratio) (next : Context)
    (actual : radius.kernel.duration ctx word=ok (.Ok output,next)) :
    Navier.SourceProofs.Word.exponent word<2047 ∧ 0<OriginalWords.wordRational word ∧
      PositiveDenominator output ∧ ratioValue output=OriginalWords.wordRational word := by
  rw [CommonCalls.radius_duration_call] at actual
  exact RadiusCalls.duration_successful ctx word output next actual

theorem targets_successful (ctx : Context) (prior : radius.DimensionalRadius) (durationWord : U64)
    (charge : ExactCellCharge) (output : radius.kernel.Targets) (next : Context)
    (actual : radius.kernel.targets ctx prior durationWord charge=ok (.Ok output,next)) :
    RadiusCalls.TargetsMeaning prior durationWord charge output := by
  rw [CommonCalls.radius_targets_call] at actual
  exact RadiusCalls.targets_successful ctx prior durationWord charge output next actual

theorem root_check_successful (ctx : Context) (target : Ratio) (positive : PositiveDenominator target)
    (word : Words) (output : Ratio) (next : Context)
    (actual : radius.kernel.root_check ctx target word=ok (.Ok output,next)) :
    Canonical word ∧ PositiveDenominator output ∧ ratioValue output=radiusValue word ∧
      ratioValue target≤radiusValue word^2 ∧ (ratioValue target=0 → radiusValue word=0) := by
  rw [CommonCalls.radius_root_check_call] at actual
  exact RadiusCalls.root_check_successful ctx target positive word output next actual

theorem zero_successful (value : Ratio) (empty : Bool)
    (actual : radius.kernel.zero value=ok empty) : empty=true ↔ natDenote value.numerator=0 := by
  rw [CommonCalls.radius_zero_call] at actual
  exact RadiusCalls.zero_successful value empty actual

theorem natural_successful (N : Usize) (ctx : Context) (word : U64) (output : Register N) (next : Context)
    (actual : arithmetic.Context.natural N ctx word=ok (.Ok output,next)) : natDenote output=word.val := by
  rw [CommonCalls.natural_call] at actual
  exact ArithmeticFacts.natural_successful N ctx word output next actual

theorem word_nat_successful {N : Usize} (ctx : Context) (input output : Register N) (word : U64)
    (next : Context) (actual : arithmetic.Context.word_nat ctx input word=ok (.Ok output,next)) :
    natDenote output=natDenote input*word.val := by
  rw [CommonCalls.word_nat_call] at actual
  exact ArithmeticFacts.word_nat_successful ctx input output word next actual

theorem shift_successful {N : Usize} (ctx : Context) (input : Register N) (amount : Usize)
    (output : Register N) (next : Context)
    (actual : arithmetic.Context.shift ctx input amount=ok (.Ok output,next)) :
    natDenote output=natDenote input*2^amount.val := by
  rw [CommonCalls.shift_call] at actual
  exact ReconstructionOperations.shift_successful ctx input amount output next actual

theorem register_clone_call {N : Usize} (value : Register N) :
    reference.Register.Insts.CoreCloneClone.clone value=ok value := by
  rw [CommonCalls.register_clone_call]
  have same : NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.Insts.CoreCloneClone.clone value=
      NavierArithmeticSource.reference.Register.Insts.CoreCloneClone.clone value := rfl
  rw [same]
  exact Navier.SourceProofs.Arithmetic.clone_spec value

theorem index_usize_successful {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α)
    (actual : Array.index_usize v i=ok x) : v.val[i.val]?=some x := by
  unfold Array.index_usize at actual
  rw [Array.getElem?_Usize_eq] at actual
  cases found : v.val[i.val]? with
  | none => simp [found] at actual
  | some y =>
    simp only [found,Result.ok.injEq] at actual
    rw [actual]

theorem index_usize_word {n : Usize} (v : Array U64 n) (i : Usize) (x : U64)
    (actual : Array.index_usize v i=ok x) : x=v.val[i.val]! := by
  have found := index_usize_successful v i x actual
  simp [getElem!_def,found]

/- Error branches, including converted errors, cannot yield an `Ok` return. -/
theorem converted_error_impossible {B E F : Type} (convert : core.convert.From F E)
    (error : E) (context : Context) (output : B) (final : Context)
    (actual : (do
      let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual B convert (.Err error)
      ok (refused,context))=ok (.Ok output,final)) : False := by
  unfold core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual at actual
  cases converted : convert.from error <;> simp [converted] at actual

theorem converted_error_result_impossible {B E F : Type} (convert : core.convert.From F E)
    (error : E) (output : B)
    (actual : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      B convert (.Err error)=ok (.Ok output)) : False := by
  unfold core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual at actual
  cases converted : convert.from error <;> simp [converted] at actual

/- Tuple and Try decompositions, as in the base lane. -/
syntax "port_context_step " ident ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| port_context_step $value:ident $context:ident $called:ident $tail:ident at $actual:ident) =>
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

syntax "port_pure_step " ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| port_pure_step $value:ident $called:ident $tail:ident at $actual:ident) =>
    `(tactic|
      (obtain ⟨returned,$called,$tail⟩ := bind_success _ _ _ $actual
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

syntax "port_context_result_step " ident ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| port_context_result_step $value:ident $context:ident $called:ident $tail:ident at $actual:ident) =>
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

/-! New port functions. -/

/-- The emitted shift tail of `parameter`, with its port error conversion. -/
def pack (ctx : Context) (numerator denominator : Register 160#usize) (power : I32) :
    Result (core.result.Result Ratio PortError × Context) := do
  if power>=0#i32 then
    let amount ← lift (IScalar.hcast .Usize power)
    let (returned,next) ← arithmetic.Context.shift ctx numerator amount
    let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
    match branch with
    | .Continue shifted => ok (.Ok {numerator := shifted,denominator},next)
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Ratio
        radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal residual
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
        radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal residual
      ok (error,next)

theorem pack_successful (ctx : Context) (numerator denominator : Register 160#usize) (power : I32)
    (unitDenominator : natDenote denominator=1) (lower : -1074≤power.val) (upper : power.val≤1024)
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
    port_context_step shifted after shiftCall tail at actual
    have shiftedValue := shift_successful ctx numerator (IScalar.hcast .Usize power) shifted after shiftCall
    have same : ({numerator := shifted,denominator} : Ratio)=output := by
      exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
    rw [←same]
    refine ⟨by simpa only [PositiveDenominator,unitDenominator] using Nat.one_pos,?_⟩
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
    port_context_step shifted after shiftCall tail at actual
    have shiftedValue := shift_successful ctx denominator (IScalar.hcast .Usize positive) shifted after shiftCall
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

/-- `parameter` decodes a finite positive binary64 word exactly. -/
theorem parameter_successful (ctx : Context) (word : U64) (output : Ratio) (next : Context)
    (actual : radius.kernel.port.parameter ctx word=ok (.Ok output,next)) :
    Navier.SourceProofs.Word.exponent word<2047 ∧ 0<OriginalWords.wordRational word ∧
      PositiveDenominator output ∧ ratioValue output=OriginalWords.wordRational word := by
  unfold radius.kernel.port.parameter at actual
  obtain ⟨returned,partsCall,tail⟩ := bind_success _ _ _ actual
  obtain ⟨mapped,mappedCall,tail⟩ := bind_success _ _ _ tail
  cases mapped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok data =>
    rcases data with ⟨mantissa,power,negative⟩
    have returnedEq := map_err_success _ returned () _ mappedCall
    rw [returnedEq,CommonCalls.parts_call] at partsCall
    have partsMeaning := RadiusCalls.parts_successful word mantissa power negative partsCall
    rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    dsimp! only at tail
    by_cases zero : mantissa=0#u64
    · simp [zero] at tail
    · rw [if_neg zero] at tail
      cases negative with
      | true => simp at tail
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte] at tail
        port_context_step numerator afterNumerator numeratorCall tail at tail
        port_context_step denominator afterDenominator denominatorCall tail at tail
        have numeratorValue := natural_successful 160#usize ctx mantissa numerator afterNumerator numeratorCall
        have denominatorValue := natural_successful 160#usize afterNumerator 1#u64 denominator afterDenominator denominatorCall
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

theorem scaled_successful (ctx : Context) (value output : Ratio) (word : U64)
    (positive : PositiveDenominator value) (next : Context)
    (actual : radius.kernel.port.scaled ctx value word=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=ratioValue value*(word.val : ℚ) := by
  unfold radius.kernel.port.scaled at actual
  port_context_step numerator after numeratorCall tail at actual
  have numeratorValue := word_nat_successful ctx value.numerator numerator word after numeratorCall
  simp only [register_clone_call,bind_tc_ok] at tail
  have same : ({numerator,denominator := value.denominator} : Ratio)=output := by
    exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
  rw [←same]
  refine ⟨positive,?_⟩
  simp only [ratioValue,numeratorValue,Nat.cast_mul]
  ring

theorem unit_successful (ctx : Context) (output : Ratio) (next : Context)
    (actual : radius.kernel.port.unit ctx=ok (.Ok output,next)) :
    PositiveDenominator output ∧ ratioValue output=1 := by
  unfold radius.kernel.port.unit at actual
  port_context_step numerator afterNumerator numeratorCall tail at actual
  port_context_step denominator afterDenominator denominatorCall tail at tail
  have numeratorValue := natural_successful 160#usize ctx 1#u64 numerator afterNumerator numeratorCall
  have denominatorValue := natural_successful 160#usize afterNumerator 1#u64 denominator afterDenominator denominatorCall
  have same : ({numerator,denominator} : Ratio)=output := by
    exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
  rw [←same]
  have one : (1#u64 : U64).val=1 := rfl
  refine ⟨?_,?_⟩
  · change 0<natDenote denominator
    rw [denominatorValue,one]
    exact Nat.one_pos
  · simp only [ratioValue,numeratorValue,denominatorValue,one,Nat.cast_one,div_one]

/-- `medium` decodes words 1, 3, 4, 5 (rho, g, gamma, k0). -/
structure MediumMeaning (parameters : Array U64 6#usize) (medium : Medium) : Prop where
  density_finite : Navier.SourceProofs.Word.exponent parameters.val[1]!<2047
  gravity_finite : Navier.SourceProofs.Word.exponent parameters.val[3]!<2047
  tension_finite : Navier.SourceProofs.Word.exponent parameters.val[4]!<2047
  base_finite : Navier.SourceProofs.Word.exponent parameters.val[5]!<2047
  density_word_positive : 0<OriginalWords.wordRational parameters.val[1]!
  gravity_word_positive : 0<OriginalWords.wordRational parameters.val[3]!
  tension_word_positive : 0<OriginalWords.wordRational parameters.val[4]!
  base_word_positive : 0<OriginalWords.wordRational parameters.val[5]!
  density_positive : PositiveDenominator medium.density
  weight_positive : PositiveDenominator medium.weight
  tension_positive : PositiveDenominator medium.tension
  base_square_positive : PositiveDenominator medium.base_square
  density_value : ratioValue medium.density=OriginalWords.wordRational parameters.val[1]!
  weight_value : ratioValue medium.weight=
    OriginalWords.wordRational parameters.val[1]!*OriginalWords.wordRational parameters.val[3]!
  tension_value : ratioValue medium.tension=OriginalWords.wordRational parameters.val[4]!
  base_square_value : ratioValue medium.base_square=OriginalWords.wordRational parameters.val[5]!^2

theorem medium_successful (ctx : Context) (parameters : Array U64 6#usize) (output : Medium) (next : Context)
    (actual : radius.kernel.port.medium ctx parameters=ok (.Ok output,next)) :
    MediumMeaning parameters output := by
  unfold radius.kernel.port.medium at actual
  obtain ⟨densityWord,densityIndex,tail⟩ := bind_success _ _ _ actual
  port_context_step density afterDensity densityCall tail at tail
  obtain ⟨gravityWord,gravityIndex,tail⟩ := bind_success _ _ _ tail
  port_context_step gravity afterGravity gravityCall tail at tail
  obtain ⟨tensionWord,tensionIndex,tail⟩ := bind_success _ _ _ tail
  port_context_step tension afterTension tensionCall tail at tail
  obtain ⟨baseWord,baseIndex,tail⟩ := bind_success _ _ _ tail
  port_context_step base afterBase baseCall tail at tail
  have densityMeaning := parameter_successful ctx densityWord density afterDensity densityCall
  have gravityMeaning := parameter_successful afterDensity gravityWord gravity afterGravity gravityCall
  have tensionMeaning := parameter_successful afterGravity tensionWord tension afterTension tensionCall
  have baseMeaning := parameter_successful afterTension baseWord base afterBase baseCall
  port_context_step weight afterWeight weightCall tail at tail
  have weightMeaning := product_successful afterBase density gravity weight densityMeaning.2.2.1
    gravityMeaning.2.2.1 afterWeight weightCall
  port_context_step baseSquare afterSquare squareCall tail at tail
  have squareMeaning := square_successful afterWeight base baseSquare baseMeaning.2.2.1 afterSquare squareCall
  have same : ({density,weight,tension,base_square := baseSquare} : Medium)=output := by
    exact core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
  rw [←same]
  have densityEq : densityWord=parameters.val[1]! := index_usize_word parameters 1#usize densityWord densityIndex
  have gravityEq : gravityWord=parameters.val[3]! := index_usize_word parameters 3#usize gravityWord gravityIndex
  have tensionEq : tensionWord=parameters.val[4]! := index_usize_word parameters 4#usize tensionWord tensionIndex
  have baseEq : baseWord=parameters.val[5]! := index_usize_word parameters 5#usize baseWord baseIndex
  subst densityEq gravityEq tensionEq baseEq
  exact {
    density_finite := densityMeaning.1
    gravity_finite := gravityMeaning.1
    tension_finite := tensionMeaning.1
    base_finite := baseMeaning.1
    density_word_positive := densityMeaning.2.1
    gravity_word_positive := gravityMeaning.2.1
    tension_word_positive := tensionMeaning.2.1
    base_word_positive := baseMeaning.2.1
    density_positive := densityMeaning.2.2.1
    weight_positive := weightMeaning.1
    tension_positive := tensionMeaning.2.2.1
    base_square_positive := squareMeaning.1
    density_value := densityMeaning.2.2.2
    weight_value := by rw [weightMeaning.2,densityMeaning.2.2.2,gravityMeaning.2.2.2]
    tension_value := tensionMeaning.2.2.2
    base_square_value := by rw [squareMeaning.2,baseMeaning.2.2.2]
  }

/-- Squared integer lengths of `WAVES = [[1,0],[0,2],[1,2]]`. -/
def waveCount : Fin 3 → ℚ := ![1,4,5]

/-- Corner of mode `m`. -/
def corner (corners : Array Corner 3#usize) (m : Fin 3) : Corner :=
  corners.val[m.val]'(by rw [corners.property]; exact m.isLt)

theorem corner_index (corners : Array Corner 3#usize) (mode : Usize) (m : Fin 3) (same : mode.val=m.val)
    (output : Corner) (actual : Array.index_usize corners mode=ok output) : output=corner corners m := by
  have found := index_usize_successful corners mode output actual
  rw [same] at found
  obtain ⟨_,value⟩ := List.getElem?_eq_some_iff.mp found
  exact value.symm

private theorem computed {α : Type} {call : Result α} {value result : α}
    (evaluated : call=ok value) (actual : call=ok result) : result=value :=
  Result.ok.inj (actual.symm.trans evaluated)

/-- The emitted count of mode `m` on the actual `WAVES` table. -/
theorem wave_count_successful (mode : Usize) (m : Fin 3) (same : mode.val=m.val)
    (wave : Array I32 2#usize) (first firstSquare second secondSquare total : I32) (count : U64)
    (waveCall : Array.index_usize free_surface.response.WAVES mode=ok wave)
    (firstCall : Array.index_usize wave 0#usize=ok first)
    (firstSquareCall : first*first=ok firstSquare)
    (secondCall : Array.index_usize wave 1#usize=ok second)
    (secondSquareCall : second*second=ok secondSquare)
    (totalCall : firstSquare+secondSquare=ok total)
    (countCall : lift (IScalar.hcast .U64 total)=ok count) :
    (count.val : ℚ)=waveCount m := by
  fin_cases m
  · have modeEq : mode=0#usize := UScalar.eq_of_val_eq (by simpa using same)
    subst modeEq
    obtain rfl := computed (by unfold free_surface.response.WAVES; rfl :
      Array.index_usize free_surface.response.WAVES 0#usize=ok (Array.make 2#usize [1#i32,0#i32])) waveCall
    obtain rfl := computed (by rfl : Array.index_usize (Array.make 2#usize [1#i32,0#i32]) 0#usize=ok 1#i32) firstCall
    obtain rfl := computed (by rfl : (1#i32*1#i32 : Result I32)=ok 1#i32) firstSquareCall
    obtain rfl := computed (by rfl : Array.index_usize (Array.make 2#usize [1#i32,0#i32]) 1#usize=ok 0#i32) secondCall
    obtain rfl := computed (by rfl : (0#i32*0#i32 : Result I32)=ok 0#i32) secondSquareCall
    obtain rfl := computed (by rfl : (1#i32+0#i32 : Result I32)=ok 1#i32) totalCall
    obtain rfl := computed (by rfl : lift (IScalar.hcast .U64 1#i32)=ok (IScalar.hcast .U64 1#i32)) countCall
    have countValue : (IScalar.hcast .U64 1#i32).val=1 := rfl
    simp [countValue,waveCount]
  · have modeEq : mode=1#usize := UScalar.eq_of_val_eq (by simpa using same)
    subst modeEq
    obtain rfl := computed (by unfold free_surface.response.WAVES; rfl :
      Array.index_usize free_surface.response.WAVES 1#usize=ok (Array.make 2#usize [0#i32,2#i32])) waveCall
    obtain rfl := computed (by rfl : Array.index_usize (Array.make 2#usize [0#i32,2#i32]) 0#usize=ok 0#i32) firstCall
    obtain rfl := computed (by rfl : (0#i32*0#i32 : Result I32)=ok 0#i32) firstSquareCall
    obtain rfl := computed (by rfl : Array.index_usize (Array.make 2#usize [0#i32,2#i32]) 1#usize=ok 2#i32) secondCall
    obtain rfl := computed (by rfl : (2#i32*2#i32 : Result I32)=ok 4#i32) secondSquareCall
    obtain rfl := computed (by rfl : (0#i32+4#i32 : Result I32)=ok 4#i32) totalCall
    obtain rfl := computed (by rfl : lift (IScalar.hcast .U64 4#i32)=ok (IScalar.hcast .U64 4#i32)) countCall
    have countValue : (IScalar.hcast .U64 4#i32).val=4 := rfl
    simp [countValue,waveCount]
  · have modeEq : mode=2#usize := UScalar.eq_of_val_eq (by simpa using same)
    subst modeEq
    obtain rfl := computed (by unfold free_surface.response.WAVES; rfl :
      Array.index_usize free_surface.response.WAVES 2#usize=ok (Array.make 2#usize [1#i32,2#i32])) waveCall
    obtain rfl := computed (by rfl : Array.index_usize (Array.make 2#usize [1#i32,2#i32]) 0#usize=ok 1#i32) firstCall
    obtain rfl := computed (by rfl : (1#i32*1#i32 : Result I32)=ok 1#i32) firstSquareCall
    obtain rfl := computed (by rfl : Array.index_usize (Array.make 2#usize [1#i32,2#i32]) 1#usize=ok 2#i32) secondCall
    obtain rfl := computed (by rfl : (2#i32*2#i32 : Result I32)=ok 4#i32) secondSquareCall
    obtain rfl := computed (by rfl : (1#i32+4#i32 : Result I32)=ok 5#i32) totalCall
    obtain rfl := computed (by rfl : lift (IScalar.hcast .U64 5#i32)=ok (IScalar.hcast .U64 5#i32)) countCall
    have countValue : (IScalar.hcast .U64 5#i32).val=5 := rfl
    simp [countValue,waveCount]

/-- Accepted wave and rate comparisons of one mode, on the medium's ratios. -/
structure RateMeaning (medium : Medium) (m : Fin 3) (corner : Corner) (rate : Ratio) : Prop where
  height_canonical : Canonical corner.height_response
  velocity_canonical : Canonical corner.velocity_response
  wave_canonical : Canonical corner.wave_number
  wave_bound : ratioValue medium.base_square*waveCount m≤radiusValue corner.wave_number^2
  rate_bound : radiusValue corner.height_response^2*radiusValue corner.wave_number≤
    4*ratioValue rate*(ratioValue rate*ratioValue medium.density+
      radiusValue corner.velocity_response*radiusValue corner.wave_number)*
      (ratioValue medium.weight+ratioValue medium.tension*(ratioValue medium.base_square*waveCount m))

theorem rate_check_successful (ctx : Context) (medium : Medium) (mode : Usize) (m : Fin 3)
    (same : mode.val=m.val) (corner : Corner) (rate : Ratio)
    (densityPositive : PositiveDenominator medium.density) (weightPositive : PositiveDenominator medium.weight)
    (tensionPositive : PositiveDenominator medium.tension)
    (basePositive : PositiveDenominator medium.base_square) (ratePositive : PositiveDenominator rate)
    (next : Context) (actual : radius.kernel.port.rate_check ctx medium mode corner rate=ok (.Ok (),next)) :
    RateMeaning medium m corner rate := by
  unfold radius.kernel.port.rate_check at actual
  obtain ⟨wave,waveCall,tail⟩ := bind_success _ _ _ actual
  obtain ⟨first,firstCall,tail⟩ := bind_success _ _ _ tail
  obtain ⟨firstSquare,firstSquareCall,tail⟩ := bind_success _ _ _ tail
  obtain ⟨second,secondCall,tail⟩ := bind_success _ _ _ tail
  obtain ⟨secondSquare,secondSquareCall,tail⟩ := bind_success _ _ _ tail
  obtain ⟨total,totalCall,tail⟩ := bind_success _ _ _ tail
  obtain ⟨count,countCall,tail⟩ := bind_success _ _ _ tail
  have countValue := wave_count_successful mode m same wave first firstSquare second secondSquare total count
    waveCall firstCall firstSquareCall secondCall secondSquareCall totalCall countCall
  port_context_step waveSquare afterWave waveSquareCall tail at tail
  have waveSquareMeaning := scaled_successful ctx medium.base_square waveSquare count basePositive afterWave waveSquareCall
  port_context_step q afterQ qCall tail at tail
  have qMeaning := represented_successful afterWave corner.wave_number q afterQ qCall
  port_context_step qSquare afterQSquare qSquareCall tail at tail
  have qSquareMeaning := square_successful afterQ q qSquare qMeaning.2.1 afterQSquare qSquareCall
  port_context_step covers afterCovers coversCall tail at tail
  cases covers with
  | false => simp at tail
  | true =>
  simp only [↓reduceIte] at tail
  have coversMeaning := at_least_successful afterQSquare qSquare waveSquare qSquareMeaning.1
    waveSquareMeaning.1 afterCovers coversCall
  port_context_step capillary afterCapillary capillaryCall tail at tail
  have capillaryMeaning := product_successful afterCovers medium.tension waveSquare capillary tensionPositive
    waveSquareMeaning.1 afterCapillary capillaryCall
  port_context_step restoring afterRestoring restoringCall tail at tail
  have restoringMeaning := add_successful afterCapillary medium.weight capillary restoring weightPositive
    capillaryMeaning.1 afterRestoring restoringCall
  port_context_step response afterResponse responseCall tail at tail
  have responseMeaning := represented_successful afterRestoring corner.height_response response afterResponse responseCall
  port_context_step responseSquare afterResponseSquare responseSquareCall tail at tail
  have responseSquareMeaning := square_successful afterResponse response responseSquare responseMeaning.2.1
    afterResponseSquare responseSquareCall
  port_context_step demand afterDemand demandCall tail at tail
  have demandMeaning := product_successful afterResponseSquare responseSquare q demand responseSquareMeaning.1
    qMeaning.2.1 afterDemand demandCall
  port_context_step velocity afterVelocity velocityCall tail at tail
  have velocityMeaning := represented_successful afterDemand corner.velocity_response velocity afterVelocity velocityCall
  port_context_step inertial afterInertial inertialCall tail at tail
  have inertialMeaning := product_successful afterVelocity rate medium.density inertial ratePositive densityPositive
    afterInertial inertialCall
  port_context_step damped afterDamped dampedCall tail at tail
  have dampedMeaning := product_successful afterInertial velocity q damped velocityMeaning.2.1 qMeaning.2.1
    afterDamped dampedCall
  port_context_step shifted afterShifted shiftedCall tail at tail
  have shiftedMeaning := add_successful afterDamped inertial damped shifted inertialMeaning.1 dampedMeaning.1
    afterShifted shiftedCall
  port_context_step quadratic afterQuadratic quadraticCall tail at tail
  have quadraticMeaning := product_successful afterShifted rate shifted quadratic ratePositive shiftedMeaning.1
    afterQuadratic quadraticCall
  port_context_step weighted afterWeighted weightedCall tail at tail
  have weightedMeaning := product_successful afterQuadratic quadratic restoring weighted quadraticMeaning.1
    restoringMeaning.1 afterWeighted weightedCall
  port_context_step supply afterSupply supplyCall tail at tail
  have supplyMeaning := scaled_successful afterWeighted weighted supply 4#u64 weightedMeaning.1 afterSupply supplyCall
  port_context_step sufficient afterSufficient sufficientCall tail at tail
  cases sufficient with
  | false => simp at tail
  | true =>
  have sufficientMeaning := at_least_successful afterSupply supply demand supplyMeaning.1 demandMeaning.1
    afterSufficient sufficientCall
  have four : (4#u64 : U64).val=4 := rfl
  refine {
    height_canonical := responseMeaning.1
    velocity_canonical := velocityMeaning.1
    wave_canonical := qMeaning.1
    wave_bound := ?_
    rate_bound := ?_
  }
  · have bound := coversMeaning
    rw [waveSquareMeaning.2,countValue,qSquareMeaning.2,qMeaning.2.2] at bound
    exact bound
  · have bound := sufficientMeaning
    rw [demandMeaning.2,responseSquareMeaning.2,responseMeaning.2.2,qMeaning.2.2,supplyMeaning.2,four,
      weightedMeaning.2,quadraticMeaning.2,shiftedMeaning.2,inertialMeaning.2,dampedMeaning.2,
      velocityMeaning.2.2,qMeaning.2.2,restoringMeaning.2,capillaryMeaning.2,waveSquareMeaning.2,countValue] at bound
    exact bound.trans_eq (by push_cast; ring)

theorem loop_successful {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (output : β)
    (actual : loop body x=ok output) :
    ∃ step, body x=ok step ∧ (match step with
      | .cont y => loop body y=ok output
      | .done y => y=output) := by
  rw [loop] at actual
  cases called : body x with
  | ok step =>
    rw [called] at actual
    cases step with
    | cont y => exact ⟨.cont y,rfl,actual⟩
    | done y => exact ⟨.done y,rfl,Result.ok.inj actual⟩
  | fail error => rw [called] at actual; cases actual
  | div => rw [called] at actual; cases actual

/-- The mode loop accepts every mode from `mode` on. -/
theorem rate_checks_loop_successful (medium : Medium) (corners : Array Corner 3#usize) (rate : Ratio)
    (densityPositive : PositiveDenominator medium.density) (weightPositive : PositiveDenominator medium.weight)
    (tensionPositive : PositiveDenominator medium.tension)
    (basePositive : PositiveDenominator medium.base_square) (ratePositive : PositiveDenominator rate) :
    ∀ (remaining : ℕ) (ctx : Context) (mode : Usize) (next : Context), 3-mode.val=remaining →
      radius.kernel.port.rate_checks_loop ctx medium corners rate mode=ok (.Ok (),next) →
      ∀ m : Fin 3, mode.val≤m.val → RateMeaning medium m (corner corners m) rate := by
  intro remaining
  induction remaining with
  | zero =>
    intro ctx mode next counted _ m below
    have := m.isLt
    omega
  | succ remaining step =>
    intro ctx mode next counted actual m below
    unfold radius.kernel.port.rate_checks_loop at actual
    obtain ⟨result,bodyCall,tail⟩ := loop_successful _ (ctx,mode) _ actual
    dsimp only at bodyCall
    unfold radius.kernel.port.rate_checks_loop.body at bodyCall
    by_cases inside : mode<free_surface.response.MODES
    · rw [if_pos inside] at bodyCall
      have bounded : mode.val<3 := by unfold free_surface.response.MODES at inside; scalar_tac
      obtain ⟨found,foundCall,bodyTail⟩ := bind_success _ _ _ bodyCall
      obtain ⟨⟨returned,after⟩,checkCall,bodyTail⟩ := bind_success _ _ _ bodyTail
      simp only [uncurry_apply_pair] at bodyTail
      cases returned with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at bodyTail
        rw [←Result.ok.inj bodyTail] at tail
        simp at tail
      | Ok checked =>
        rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at bodyTail
        dsimp only at bodyTail
        obtain ⟨advanced,advanceCall,bodyTail⟩ := bind_success _ _ _ bodyTail
        obtain ⟨successor,successorCall,successorValue⟩ := spec_imp_exists
          (Usize.add_spec (x := mode) (y := 1#usize) (by scalar_tac))
        have advancedEq : advanced=successor := computed successorCall advanceCall
        have successorNat : advanced.val=mode.val+1 := by rw [advancedEq]; scalar_tac
        rw [←Result.ok.inj bodyTail] at tail
        dsimp only at tail
        let current : Fin 3 := ⟨mode.val,bounded⟩
        have foundEq := corner_index corners mode current rfl found foundCall
        subst foundEq
        by_cases here : m.val=mode.val
        · have mEq : m=current := Fin.ext here
          subst mEq
          cases checked
          exact rate_check_successful ctx medium mode current rfl (corner corners current) rate densityPositive
            weightPositive tensionPositive basePositive ratePositive after checkCall
        · exact step after advanced next (by omega) tail m (by omega)
    · have outside : 3≤mode.val := by unfold free_surface.response.MODES at inside; scalar_tac
      have := m.isLt
      omega

theorem rate_checks_successful (ctx : Context) (medium : Medium) (corners : Array Corner 3#usize) (rate : Ratio)
    (densityPositive : PositiveDenominator medium.density) (weightPositive : PositiveDenominator medium.weight)
    (tensionPositive : PositiveDenominator medium.tension)
    (basePositive : PositiveDenominator medium.base_square) (ratePositive : PositiveDenominator rate)
    (next : Context) (actual : radius.kernel.port.rate_checks ctx medium corners rate=ok (.Ok (),next)) :
    ∀ m : Fin 3, RateMeaning medium m (corner corners m) rate := by
  intro m
  exact rate_checks_loop_successful medium corners rate densityPositive weightPositive tensionPositive
    basePositive ratePositive 3 ctx 0#usize next rfl actual m (Nat.zero_le _)

theorem growth_check_successful (ctx : Context) (rate duration growth : Ratio)
    (ratePositive : PositiveDenominator rate) (durationPositive : PositiveDenominator duration)
    (growthPositive : PositiveDenominator growth) (next : Context)
    (actual : radius.kernel.port.growth_check ctx rate duration growth=ok (.Ok (),next)) :
    ratioValue rate*ratioValue duration≤1 ∧
      1+ratioValue rate*ratioValue duration+(ratioValue rate*ratioValue duration)^2≤ratioValue growth := by
  unfold radius.kernel.port.growth_check at actual
  port_context_step x afterX xCall tail at actual
  have xMeaning := product_successful ctx rate duration x ratePositive durationPositive afterX xCall
  port_context_step one afterOne oneCall tail at tail
  have oneMeaning := unit_successful afterX one afterOne oneCall
  port_context_step ranged afterRanged rangedCall tail at tail
  cases ranged with
  | false => simp at tail
  | true =>
  simp only [↓reduceIte] at tail
  have rangedMeaning := at_least_successful afterOne one x oneMeaning.1 xMeaning.1 afterRanged rangedCall
  port_context_step xSquare afterSquare squareCall tail at tail
  have squareMeaning := square_successful afterRanged x xSquare xMeaning.1 afterSquare squareCall
  port_context_step linear afterLinear linearCall tail at tail
  have linearMeaning := add_successful afterSquare one x linear oneMeaning.1 xMeaning.1 afterLinear linearCall
  port_context_step target afterTarget targetCall tail at tail
  have targetMeaning := add_successful afterLinear linear xSquare target linearMeaning.1 squareMeaning.1
    afterTarget targetCall
  port_context_step sufficient afterSufficient sufficientCall tail at tail
  cases sufficient with
  | false => simp at tail
  | true =>
  have sufficientMeaning := at_least_successful afterTarget growth target growthPositive targetMeaning.1
    afterSufficient sufficientCall
  refine ⟨?_,?_⟩
  · simpa only [xMeaning.2,oneMeaning.2] using rangedMeaning
  · simpa only [targetMeaning.2,linearMeaning.2,squareMeaning.2,xMeaning.2,oneMeaning.2] using sufficientMeaning

/-- The emitted tail after the zero test of `evaluate_port_radius`; both
branches of that test continue with exactly this program. -/
def nextPipeline (ctx : Context) (amplified : Ratio) (candidates : Candidates) :
    Result (core.result.Result Assessment PortError) := do
  let (returned,after) ← radius.kernel.represented ctx candidates.next
  let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
  match branch with
  | .Continue next =>
    let (returned1,after1) ← radius.kernel.at_least after next amplified
    let branch1 ← core.result.Result.Insts.CoreOpsTry.branch returned1
    match branch1 with
    | .Continue accepted =>
      if accepted then
        ok (.Ok {
          radius := {words := candidates.next}
          rate := candidates.rate
          growth := candidates.growth
          statistics := {
            maximum_intermediate_bits := after1.stats.maximum_intermediate_bits
            arithmetic_operations := after1.stats.arithmetic_operations
            limb_work := after1.stats.limb_work}})
      else ok (.Err radius.kernel.port.PortRefusal.InsufficientNext)
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Assessment
        radius.kernel.port.PortRefusal.Insts.CoreConvertFromRadiusRefusal residual
  | .Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Assessment
      radius.kernel.port.PortRefusal.Insts.CoreConvertFromRadiusRefusal residual

theorem next_pipeline_successful (ctx : Context) (amplified : Ratio) (positive : PositiveDenominator amplified)
    (candidates : Candidates) (output : Assessment)
    (actual : nextPipeline ctx amplified candidates=ok (.Ok output)) :
    ratioValue amplified≤radiusValue candidates.next ∧ output.radius.words=candidates.next ∧
      output.rate=candidates.rate ∧ output.growth=candidates.growth := by
  unfold nextPipeline at actual
  port_context_result_step next afterNext nextCall tail at actual
  have nextMeaning := represented_successful ctx candidates.next next afterNext nextCall
  port_context_result_step accepted afterCompared compareCall tail at tail
  cases accepted with
  | false => simp at tail
  | true =>
  simp only [↓reduceIte] at tail
  have compared := at_least_successful afterNext next amplified nextMeaning.2.1 positive afterCompared compareCall
  have outputEq := core.result.Result.Ok.inj (Result.ok.inj tail)
  rw [nextMeaning.2.2] at compared
  refine ⟨compared,?_,?_,?_⟩ <;> rw [←outputEq]

/-- Exact value of original parameter word `i`, in the order h, rho, mu, g, gamma, k0. -/
abbrev parameterValue (parameters : Array U64 6#usize) (i : ℕ) : ℚ :=
  OriginalWords.wordRational parameters.val[i]!

/-- Accepted inequalities of a successful port radius call, in exact rationals:
rho, g, gamma, k0 are `parameterValue parameters` 1, 3, 4, 5, `D` is the duration
word, `k` the rate word and mode `m` reads `corner corners m`. -/
structure PortEvaluationMeaning (prior : radius.DimensionalRadius) (parameters : Array U64 6#usize)
    (durationWord : U64) (charge : ExactCellCharge) (corners : Array Corner 3#usize)
    (allowance : radius.DimensionalRadius) (candidates : Candidates) (output : Assessment) : Prop where
  returned_words : output.radius.words=candidates.next
  returned_rate : output.rate=candidates.rate
  returned_growth : output.growth=candidates.growth
  prior_canonical : Canonical prior.words
  allowance_canonical : Canonical allowance.words
  rate_canonical : Canonical candidates.rate
  growth_canonical : Canonical candidates.growth
  combined_canonical : Canonical candidates.combined_root
  kinematic_canonical : Canonical candidates.kinematic_root
  next_canonical : Canonical candidates.next
  corner_canonical : ∀ m, Canonical (corner corners m).height_response ∧
    Canonical (corner corners m).velocity_response ∧ Canonical (corner corners m).wave_number
  parameters_finite : Navier.SourceProofs.Word.exponent parameters.val[1]!<2047 ∧
    Navier.SourceProofs.Word.exponent parameters.val[3]!<2047 ∧
    Navier.SourceProofs.Word.exponent parameters.val[4]!<2047 ∧
    Navier.SourceProofs.Word.exponent parameters.val[5]!<2047
  duration_finite : Navier.SourceProofs.Word.exponent durationWord<2047
  density_positive : 0<parameterValue parameters 1
  gravity_positive : 0<parameterValue parameters 3
  tension_positive : 0<parameterValue parameters 4
  base_positive : 0<parameterValue parameters 5
  duration_positive : 0<OriginalWords.wordRational durationWord
  momentum_nonnegative : 0≤OriginalWords.quotient charge.momentum
  kinematic_nonnegative : 0≤OriginalWords.quotient charge.kinematic
  wave_bound : ∀ m, parameterValue parameters 5^2*waveCount m≤radiusValue (corner corners m).wave_number^2
  rate_bound : ∀ m, radiusValue (corner corners m).height_response^2*radiusValue (corner corners m).wave_number≤
    4*radiusValue candidates.rate*(radiusValue candidates.rate*parameterValue parameters 1+
      radiusValue (corner corners m).velocity_response*radiusValue (corner corners m).wave_number)*
      (parameterValue parameters 1*parameterValue parameters 3+
        parameterValue parameters 4*(parameterValue parameters 5^2*waveCount m))
  growth_range : radiusValue candidates.rate*OriginalWords.wordRational durationWord≤1
  growth_bound : 1+radiusValue candidates.rate*OriginalWords.wordRational durationWord+
    (radiusValue candidates.rate*OriginalWords.wordRational durationWord)^2≤radiusValue candidates.growth
  combined_bound : radiusValue prior.words^2+OriginalWords.quotient charge.momentum/4≤
    radiusValue candidates.combined_root^2
  kinematic_bound : OriginalWords.wordRational durationWord*OriginalWords.quotient charge.kinematic/2≤
    radiusValue candidates.kinematic_root^2
  step_bound : radiusValue candidates.growth*(radiusValue candidates.combined_root+
    radiusValue candidates.kinematic_root+radiusValue allowance.words)≤radiusValue candidates.next
  step_zero : radiusValue candidates.growth*(radiusValue candidates.combined_root+
    radiusValue candidates.kinematic_root+radiusValue allowance.words)=0 → radiusValue candidates.next=0

/-- Every inequality is derived from an actual accepted comparison of the
emitted port checker. Candidates and corners are data, never certificates. -/
theorem evaluate_port_radius_successful (prior : radius.DimensionalRadius) (parameters : Array U64 6#usize)
    (durationWord : U64) (charge : ExactCellCharge) (corners : Array Corner 3#usize)
    (allowance : radius.DimensionalRadius) (candidates : Candidates) (output : Assessment)
    (actual : radius.kernel.port.evaluate_port_radius prior parameters durationWord charge corners
      allowance candidates=ok (.Ok output)) :
    PortEvaluationMeaning prior parameters durationWord charge corners allowance candidates output := by
  unfold radius.kernel.port.evaluate_port_radius at actual
  port_pure_step priorValidated priorCall tail at actual
  cases priorValidated
  have priorCanonical := validate_successful prior.words priorCall
  port_pure_step allowanceValidated allowanceCall tail at tail
  cases allowanceValidated
  have allowanceCanonical := validate_successful allowance.words allowanceCall
  port_pure_step rateValidated rateValidateCall tail at tail
  cases rateValidated
  have rateCanonical := validate_successful candidates.rate rateValidateCall
  port_pure_step growthValidated growthValidateCall tail at tail
  cases growthValidated
  have growthCanonical := validate_successful candidates.growth growthValidateCall
  port_pure_step combinedValidated combinedValidateCall tail at tail
  cases combinedValidated
  have combinedCanonical := validate_successful candidates.combined_root combinedValidateCall
  port_pure_step kinematicValidated kinematicValidateCall tail at tail
  cases kinematicValidated
  have kinematicCanonical := validate_successful candidates.kinematic_root kinematicValidateCall
  port_pure_step nextValidated nextValidateCall tail at tail
  cases nextValidated
  have nextCanonical := validate_successful candidates.next nextValidateCall
  obtain ⟨context,_,tail⟩ := bind_success _ _ _ tail
  port_context_result_step medium afterMedium mediumCall tail at tail
  have mediumMeaning := medium_successful _ parameters medium afterMedium mediumCall
  port_context_result_step rate afterRate rateCall tail at tail
  have rateMeaning := represented_successful afterMedium candidates.rate rate afterRate rateCall
  port_context_result_step checked afterChecks checksCall tail at tail
  cases checked
  have checksMeaning := rate_checks_successful afterRate medium corners rate mediumMeaning.density_positive
    mediumMeaning.weight_positive mediumMeaning.tension_positive mediumMeaning.base_square_positive
    rateMeaning.2.1 afterChecks checksCall
  port_context_result_step elapsed afterElapsed elapsedCall tail at tail
  have elapsedMeaning := duration_successful afterChecks durationWord elapsed afterElapsed elapsedCall
  port_context_result_step growth afterGrowth growthCall tail at tail
  have growthMeaning := represented_successful afterElapsed candidates.growth growth afterGrowth growthCall
  port_context_result_step grown afterGrowthCheck growthCheckCall tail at tail
  cases grown
  have growthCheckMeaning := growth_check_successful afterGrowth rate elapsed growth rateMeaning.2.1
    elapsedMeaning.2.2.1 growthMeaning.2.1 afterGrowthCheck growthCheckCall
  port_context_result_step targets afterTargets targetsCall tail at tail
  have targetsMeaning := targets_successful afterGrowthCheck prior durationWord charge targets afterTargets targetsCall
  port_context_result_step first afterFirst firstCall tail at tail
  have firstMeaning := root_check_successful afterTargets targets.combined targetsMeaning.combined_positive
    candidates.combined_root first afterFirst firstCall
  port_context_result_step second afterSecond secondCall tail at tail
  have secondMeaning := root_check_successful afterFirst targets.kinematic targetsMeaning.kinematic_positive
    candidates.kinematic_root second afterSecond secondCall
  port_context_result_step roots afterRoots rootsCall tail at tail
  have rootsMeaning := add_successful afterSecond first second roots firstMeaning.2.1 secondMeaning.2.1
    afterRoots rootsCall
  port_context_result_step extra afterExtra extraCall tail at tail
  have extraMeaning := represented_successful afterRoots allowance.words extra afterExtra extraCall
  port_context_result_step sum afterSum sumCall tail at tail
  have sumMeaning := add_successful afterExtra roots extra sum rootsMeaning.1 extraMeaning.2.1 afterSum sumCall
  port_context_result_step amplified afterAmplified amplifiedCall tail at tail
  have amplifiedMeaning := product_successful afterSum growth sum amplified growthMeaning.2.1 sumMeaning.1
    afterAmplified amplifiedCall
  obtain ⟨empty,zeroCall,tail⟩ := bind_success _ _ _ tail
  have zeroMeaning := zero_successful amplified empty zeroCall
  have contact : (natDenote amplified.numerator=0 → candidates.next.significand=0#u64) ∧
      nextPipeline afterAmplified amplified candidates=ok (.Ok output) := by
    cases empty with
    | false =>
      simp only [Bool.false_eq_true,false_iff] at zeroMeaning
      simp only [Bool.false_eq_true,↓reduceIte] at tail
      exact ⟨fun zero => False.elim (zeroMeaning zero),tail⟩
    | true =>
      simp only [↓reduceIte] at tail
      by_cases wrong : candidates.next.significand != 0#u64
      · simp [wrong] at tail
      · rw [if_neg wrong] at tail
        have zeroWord : candidates.next.significand=0#u64 := by scalar_tac
        exact ⟨fun _ => zeroWord,tail⟩
  have pipelineMeaning := next_pipeline_successful afterAmplified amplified amplifiedMeaning.1 candidates output contact.2
  have amplifiedValue : ratioValue amplified=radiusValue candidates.growth*(radiusValue candidates.combined_root+
      radiusValue candidates.kinematic_root+radiusValue allowance.words) := by
    rw [amplifiedMeaning.2,growthMeaning.2.2,sumMeaning.2,rootsMeaning.2,firstMeaning.2.2.1,secondMeaning.2.2.1,
      extraMeaning.2.2]
  refine {
    returned_words := pipelineMeaning.2.1
    returned_rate := pipelineMeaning.2.2.1
    returned_growth := pipelineMeaning.2.2.2
    prior_canonical := priorCanonical
    allowance_canonical := allowanceCanonical
    rate_canonical := rateCanonical
    growth_canonical := growthCanonical
    combined_canonical := combinedCanonical
    kinematic_canonical := kinematicCanonical
    next_canonical := nextCanonical
    corner_canonical := fun m => ⟨(checksMeaning m).height_canonical,(checksMeaning m).velocity_canonical,
      (checksMeaning m).wave_canonical⟩
    parameters_finite := ⟨mediumMeaning.density_finite,mediumMeaning.gravity_finite,
      mediumMeaning.tension_finite,mediumMeaning.base_finite⟩
    duration_finite := elapsedMeaning.1
    density_positive := mediumMeaning.density_word_positive
    gravity_positive := mediumMeaning.gravity_word_positive
    tension_positive := mediumMeaning.tension_word_positive
    base_positive := mediumMeaning.base_word_positive
    duration_positive := elapsedMeaning.2.1
    momentum_nonnegative := targetsMeaning.momentum_nonnegative
    kinematic_nonnegative := targetsMeaning.kinematic_nonnegative
    wave_bound := ?_
    rate_bound := ?_
    growth_range := ?_
    growth_bound := ?_
    combined_bound := by simpa only [targetsMeaning.combined_value] using firstMeaning.2.2.2.1
    kinematic_bound := by simpa only [targetsMeaning.kinematic_value] using secondMeaning.2.2.2.1
    step_bound := by rw [←amplifiedValue]; exact pipelineMeaning.1
    step_zero := ?_
  }
  · intro m
    have bound := (checksMeaning m).wave_bound
    rw [mediumMeaning.base_square_value] at bound
    exact bound
  · intro m
    have bound := (checksMeaning m).rate_bound
    rw [rateMeaning.2.2,mediumMeaning.density_value,mediumMeaning.weight_value,mediumMeaning.tension_value,
      mediumMeaning.base_square_value] at bound
    exact bound
  · have bound := growthCheckMeaning.1
    rw [rateMeaning.2.2,elapsedMeaning.2.2.2] at bound
    exact bound
  · have bound := growthCheckMeaning.2
    rw [rateMeaning.2.2,elapsedMeaning.2.2.2,growthMeaning.2.2] at bound
    exact bound
  · intro zero
    have zeroAmplified : ratioValue amplified=0 := amplifiedValue.trans zero
    have zeroWord := contact.1 ((RadiusCalls.ratio_zero_iff amplified amplifiedMeaning.1).mp zeroAmplified)
    apply (RadiusCalls.radius_zero_iff candidates.next).2
    rw [zeroWord]
    rfl

end
end Navier.FreeSurfaceResponsePiecewisePortSource.PortCalls
