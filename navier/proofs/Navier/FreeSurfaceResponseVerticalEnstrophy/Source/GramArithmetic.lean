import Navier.FreeSurfaceResponseVerticalEnstrophy.DepthGram
import Navier.FreeSurfaceResponseVerticalEnstrophy.Source.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts

/-! Successful-return meaning of the emitted shape and Gram loops. -/

open Aeneas Aeneas.Std Result WP NavierVerticalEnstrophySource

namespace Navier.FreeSurfaceResponseVerticalEnstrophy.Source

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open SharedArithmetic
open free_surface.response.vertical_enstrophy
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev Shape := Array I64 9#usize
abbrev Gram := Array (Array I64 8#usize) 8#usize
abbrev ShapeTable := Array Shape 8#usize

private abbrev Calc (α : Type) := core.result.Result α free_surface.response.residual.arithmetic.Capacity

private theorem next_usize (index : Usize) (bound : index.val < 81) :
    ∃ next, index + 1#usize = ok next ∧ next.val = index.val + 1 := by
  obtain ⟨next, called, value⟩ := spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  exact ⟨next, called, value⟩

private theorem usize_len_to_slice (shape : Shape) : (Array.to_slice shape).len = 9#usize := by
  apply UScalar.eq_imp
  rw [Slice.len_val]
  exact shape.property

private theorem basis_call (i p : Usize) (hi : i.val < 8) (hp : p.val < 9) :
    free_surface.response.basis.transverse_coefficient i p =
      ok (some (descriptor ⟨i.val, hi⟩ ⟨p.val, hp⟩)) := by
  have sameI : Navier.FreeSurfaceResponseSource.Basis.argument (⟨i.val, hi⟩ : Fin 8) (by decide) = i :=
    UScalar.eq_imp _ _ rfl
  have sameP : Navier.FreeSurfaceResponseSource.Basis.argument (⟨p.val, hp⟩ : Fin 9) (by decide) = p :=
    UScalar.eq_imp _ _ rfl
  rw [transverse_coefficient_call]
  simpa only [sameI, sameP] using descriptor_call ⟨i.val, hi⟩ ⟨p.val, hp⟩

private theorem cast_u16_i64 (x : U16) : (UScalar.hcast .I64 x).val = (x.val : ℤ) := by
  have specification := UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)
  simpa only [lift, spec_ok] using specification

private theorem shape_active (index power : Usize) (coefficients : Shape)
    (indexBound : index.val < 8) (active : power.val < 9)
    (flow : ControlFlow (Shape × Usize) (Calc Shape))
    (notError : ∀ error, flow ≠ .done (.Err error))
    (actual : kernel.shape_loop.body index coefficients power = ok flow) :
    ∃ value next, flow = .cont (coefficients.set power value, next) ∧
      next.val = power.val + 1 ∧ value.val = scaledBasis ⟨index.val, indexBound⟩ ⟨power.val, active⟩ := by
  let d := descriptor ⟨index.val, indexBound⟩ ⟨power.val, active⟩
  let denominator := UScalar.hcast .I64 d.denominator
  have call : free_surface.response.basis.transverse_coefficient index power = ok (some d) :=
    basis_call index power indexBound active
  have inside : power < 9#usize := active
  have denom : denominator.val = (d.denominator.val : ℤ) := cast_u16_i64 _
  have denPos : 0 < denominator.val := by
    rw [denom]
    exact_mod_cast (descriptor_denominator ⟨index.val, indexBound⟩ ⟨power.val, active⟩).1
  have denNonzero : denominator ≠ 0#i64 := by scalar_tac
  have denCall : I64.Insts.CoreConvertFromU16.from d.denominator = ok denominator := rfl
  simp only [kernel.shape_loop.body, lift, bind_tc_ok, usize_len_to_slice, if_pos inside, call,
    NavierVerticalEnstrophySource.core.option.Option.ok_or,
    NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, denCall, if_neg denNonzero] at actual
  obtain ⟨remainder, _, actual⟩ := bind_success _ _ _ actual
  by_cases divides : remainder = 0#i64
  · simp only [divides, bne_self_eq_false, Bool.false_eq_true, if_false] at actual
    obtain ⟨quotient, quotCall, actual⟩ := bind_success _ _ _ actual
    have spec := I64.div_spec (x := kernel.SHAPE_DENOMINATOR) (y := denominator) (by omega) (by scalar_tac)
    have quotientValue : quotient.val = Int.ofNat ((840 : ℕ) / d.denominator.val) := by
      rw [quotCall, spec_ok] at spec
      change quotient.val = (kernel.SHAPE_DENOMINATOR.val).tdiv denominator.val at spec
      rw [denom] at spec
      change quotient.val = ((840 / d.denominator.val : ℕ) : ℤ)
      rw [Int.ofNat_tdiv, Nat.cast_ofNat]
      simpa only [kernel.SHAPE_DENOMINATOR, show (840#i64).val = (840 : ℤ) from rfl] using spec
    cases read : I64.checked_mul d.numerator quotient with
    | none =>
      simp only [read, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at actual
      exact False.elim (notError () (Result.ok.inj actual).symm)
    | some value =>
      simp only [read, bind_tc_ok] at actual
      have checked := I64.checked_mul_bv_spec d.numerator quotient
      rw [show core.num.checked_mul_IScalar d.numerator quotient = some value from read] at checked
      have scaled : value.val = scaledBasis ⟨index.val, indexBound⟩ ⟨power.val, active⟩ := by
        simpa only [quotientValue, scaledBasis] using checked.2.2.1
      obtain ⟨next, increment, nextValue⟩ := next_usize power (by omega)
      rw [update_call coefficients power active value, increment] at actual
      simp only [bind_tc_ok] at actual
      exact ⟨value, next, (Result.ok.inj actual).symm, nextValue, scaled⟩
  · simp only [bne_iff_ne, if_pos divides] at actual
    exact False.elim (notError () (Result.ok.inj actual).symm)

def ShapeMeaning (index : Fin 8) (shape : Shape) : Prop :=
  ∀ p : Power, (entry shape p).val = scaledBasis index p

theorem shape_successful (index : Usize) (bound : index.val < 8) (shape : Shape)
    (actual : kernel.shape index = ok (.Ok shape)) : ShapeMeaning ⟨index.val, bound⟩ shape := by
  unfold kernel.shape kernel.shape_loop at actual
  refine LoopFacts.successful
    (body := fun (coefficients, power) => kernel.shape_loop.body index coefficients power)
    (invariant := fun (coefficients, power) =>
      ∀ p : Power, p.val < power.val → (entry coefficients p).val = scaledBasis ⟨index.val, bound⟩ p)
    (measure := fun state => 9 - state.2.val)
    (post := fun result => match result with | .Err _ => True | .Ok output => ShapeMeaning ⟨index.val, bound⟩ output)
    ?_ ?_ _ ?_ _ actual
  · rintro ⟨coefficients, power⟩ ⟨nextShape, nextPower⟩ accumulated called
    by_cases active : power.val < 9
    · obtain ⟨value, next, same, valNext, scaled⟩ := shape_active index power coefficients bound active
        (.cont (nextShape, nextPower)) (by intro error; simp) called
      cases same
      change (∀ p : Power, p.val < nextPower.val →
        (entry (coefficients.set power value) p).val = scaledBasis ⟨index.val, bound⟩ p) ∧
          9 - nextPower.val < 9 - power.val
      refine ⟨?_, by omega⟩
      intro p inside
      rw [entry_set]
      split_ifs with samePower
      · have sameIndex : p = ⟨power.val, active⟩ := Fin.ext samePower
        simpa only [sameIndex] using scaled
      · apply accumulated
        omega
    · simp only [kernel.shape_loop.body, lift, bind_tc_ok, usize_len_to_slice,
        if_neg (show ¬power < 9#usize from active)] at called
      cases called
  · rintro ⟨coefficients, power⟩ result accumulated called
    cases result with
    | Err error => trivial
    | Ok output =>
      by_cases active : power.val < 9
      · obtain ⟨_, _, impossible, _, _⟩ := shape_active index power coefficients bound active
          (.done (.Ok output)) (by intro error; simp) called
        cases impossible
      · simp only [kernel.shape_loop.body, lift, bind_tc_ok, usize_len_to_slice,
          if_neg (show ¬power < 9#usize from active)] at called
        cases called
        intro p
        apply accumulated
        omega
  · intro p inside
    exact False.elim (Nat.not_lt_zero _ inside)

private theorem powers_call : kernel.POWERS = ok 9#usize := by
  unfold kernel.POWERS free_surface.response.MAX_VERTICAL
  obtain ⟨value, called, denotation⟩ := next_usize 8#usize (by decide)
  have same : value = 9#usize := UScalar.eq_imp _ _ denotation
  simpa only [same] using called

private theorem pair_count_call : 9#usize * 9#usize = ok 81#usize := by
  obtain ⟨value, called, denotation⟩ := spec_imp_exists
    (Usize.mul_spec (x := 9#usize) (y := 9#usize) (by scalar_tac))
  have same : value = 81#usize := UScalar.eq_imp _ _ denotation
  simpa only [same] using called

private theorem narrow_successful (input : I128) (output : I64)
    (actual : kernel.narrow_gram_entry input = ok (.Ok output)) : output.val = input.val := by
  simp only [kernel.narrow_gram_entry, lift, bind_tc_ok] at actual
  split at actual
  · cases actual
  · rename_i lower
    split at actual
    · cases actual
    · rename_i upper
      cases actual
      change ¬ input.val < (IScalar.cast .I128 core.num.I64.MIN).val at lower
      change ¬ (IScalar.cast .I128 core.num.I64.MAX).val < input.val at upper
      rw [IScalar.val_mod_pow_greater_numBits _ _ (by decide)] at lower upper
      change ¬ input.val < -(2^63 : ℤ) at lower
      change ¬ (2^63 - 1 : ℤ) < input.val at upper
      apply IScalar.val_mod_pow_inBounds
      · change -(2^63 : ℤ) ≤ input.val
        omega
      · change input.val < (2^63 : ℤ)
        omega

private def depthTerm (left right : Shape) (pair : ℕ) : ℤ :=
  if hp : pair / 9 < 9 then
    let p : Fin 9 := ⟨pair / 9, hp⟩
    let q : Fin 9 := ⟨pair % 9, Nat.mod_lt _ (by decide)⟩
    (entry left p).val * (entry right q).val * scaledMoment p q
  else 0

private theorem term_divisor (index : Usize) (bound : index.val < 81) (p q powerSum divisor : Usize)
    (pCall : index / 9#usize = ok p) (qCall : index % 9#usize = ok q)
    (partialCall : p + q = ok powerSum) (divisorCall : powerSum + 1#usize = ok divisor) :
    p.val = index.val / 9 ∧ q.val = index.val % 9 ∧ divisor.val = p.val + q.val + 1 ∧ divisor.val ≤ 17 := by
  have pSpec := UScalar.div_spec index (y := 9#usize) (by decide)
  obtain ⟨returned, returnedCall, pValue⟩ := pSpec
  rw [pCall] at returnedCall
  cases returnedCall
  have qSpec := UScalar.rem_spec index (y := 9#usize) (by decide)
  rw [qCall, spec_ok] at qSpec
  have partialSpec := UScalar.add_equiv p q
  rw [partialCall] at partialSpec
  have divisorSpec := UScalar.add_equiv powerSum 1#usize
  rw [divisorCall] at divisorSpec
  refine ⟨pValue, qSpec, ?_, ?_⟩
  all_goals have partValue := partialSpec.2.1
  all_goals have addValue := divisorSpec.2.1
  all_goals change p.val = index.val / 9 at pValue
  all_goals change q.val = index.val % 9 at qSpec
  all_goals change divisor.val = powerSum.val + 1 at addValue
  all_goals omega

local macro "extract_step " first:term " as " value:ident ", " called:ident " at " actual:ident " excluding " forbidden:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input, rfl⟩
       | Err error =>
         simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
         exact False.elim ($forbidden error (Result.ok.inj $actual).symm)
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

private theorem checked_option {α : Type} (input : Option α) (value : α)
    (actual : NavierVerticalEnstrophySource.core.option.Option.ok_or input () = ok (.Ok value)) : input = some value := by
  cases input <;> simp_all [NavierVerticalEnstrophySource.core.option.Option.ok_or,
    NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or]

private theorem product_active (left right : Shape) (integral : I128) (pair : Usize) (active : pair.val < 81)
    (flow : ControlFlow (I128 × Usize) (Calc I64)) (notError : ∀ error, flow ≠ .done (.Err error))
    (actual : kernel.integrate_product_loop.body left right integral pair = ok flow) :
    ∃ next cursor, flow = .cont (next, cursor) ∧ cursor.val = pair.val + 1 ∧
      next.val = integral.val + depthTerm left right pair.val := by
  simp only [kernel.integrate_product_loop.body, powers_call, pair_count_call, bind_tc_ok,
    if_pos (show pair < 81#usize from active), lift] at actual
  obtain ⟨p, pCall, actual⟩ := bind_success _ _ _ actual
  obtain ⟨q, qCall, actual⟩ := bind_success _ _ _ actual
  obtain ⟨powerSum, partialCall, actual⟩ := bind_success _ _ _ actual
  obtain ⟨divisor, divisorCall, actual⟩ := bind_success _ _ _ actual
  obtain ⟨pValue, qValue, divisorValue, divisorBound⟩ :=
    term_divisor pair active p q powerSum divisor pCall qCall partialCall divisorCall
  have hp : p.val < 9 := by omega
  have hq : q.val < 9 := by omega
  have castValue : (UScalar.hcast .I64 divisor).val = (divisor.val : ℤ) := by
    have spec := UScalar.hcast_inBounds_spec .I64 divisor (by scalar_tac)
    simpa only [lift, spec_ok] using spec
  obtain ⟨weight, weightCall, actual⟩ := bind_success _ _ _ actual
  have interpreted := I64.div_spec (x := kernel.MOMENT_DENOMINATOR) (y := UScalar.hcast .I64 divisor)
    (by omega) (by scalar_tac)
  rw [weightCall, spec_ok] at interpreted
  have weightValue : weight.val = scaledMoment ⟨p.val, hp⟩ ⟨q.val, hq⟩ := by
    change weight.val = kernel.MOMENT_DENOMINATOR.val.tdiv (UScalar.hcast .I64 divisor).val at interpreted
    rw [castValue, divisorValue] at interpreted
    change weight.val = ((12252240 / (p.val + q.val + 1) : ℕ) : ℤ)
    rw [Int.ofNat_tdiv, Nat.cast_ofNat]
    simpa only [kernel.MOMENT_DENOMINATOR, show (12252240#i64).val = (12252240 : ℤ) from rfl] using interpreted
  rw [entry_call left p hp, entry_call right q hq] at actual
  simp only [bind_tc_ok] at actual
  let leftVal := core.convert.num.FromI128I64.from (entry left ⟨p.val, hp⟩)
  let rightVal := core.convert.num.FromI128I64.from (entry right ⟨q.val, hq⟩)
  let wideWeight := core.convert.num.FromI128I64.from weight
  obtain ⟨term, termCall, actual⟩ := bind_success (leftVal * rightVal) _ _ actual
  have termSpec := IScalar.mul_equiv leftVal rightVal
  rw [show IScalar.mul leftVal rightVal = ok term from termCall] at termSpec
  have termValue : term.val = (entry left ⟨p.val, hp⟩).val * (entry right ⟨q.val, hq⟩).val := by
    simpa only [leftVal, rightVal, core.convert.num.FromI128I64.from_val_eq] using termSpec.2.2.1
  extract_step (NavierVerticalEnstrophySource.core.option.Option.ok_or
    (I128.checked_mul term wideWeight) ()) as weighted, weightedCall at actual excluding notError
  have weightedSpec := I128.checked_mul_bv_spec term wideWeight
  rw [show core.num.checked_mul_IScalar term wideWeight = some weighted from checked_option _ _ weightedCall] at weightedSpec
  have weightedValue : weighted.val = depthTerm left right pair.val := by
    have value := weightedSpec.2.2.1
    rw [termValue, show wideWeight.val = weight.val from core.convert.num.FromI128I64.from_val_eq weight,
      weightValue] at value
    have inside : pair.val / 9 < 9 := by omega
    have indexP : (⟨p.val, hp⟩ : Power) = ⟨pair.val / 9, inside⟩ := Fin.ext pValue
    have indexQ : (⟨q.val, hq⟩ : Power) = ⟨pair.val % 9, Nat.mod_lt _ (by decide)⟩ := Fin.ext qValue
    with_unfolding_all rw [indexP, indexQ] at value
    rw [depthTerm, dif_pos inside]
    exact value.trans (congrArg₂
      (fun a b : ℤ => a * b * scaledMoment ⟨pair.val / 9, inside⟩ ⟨pair.val % 9, Nat.mod_lt _ (by decide)⟩)
      (congrArg (fun t : Fin (9#usize).val => (entry left t).val) indexP)
      (congrArg (fun t : Fin (9#usize).val => (entry right t).val) indexQ))
  extract_step (NavierVerticalEnstrophySource.core.option.Option.ok_or
    (I128.checked_add integral weighted) ()) as next, nextCall at actual excluding notError
  have nextSpec := I128.checked_add_bv_spec integral weighted
  rw [show core.num.checked_add_IScalar integral weighted = some next from checked_option _ _ nextCall] at nextSpec
  obtain ⟨cursor, cursorCall, cursorValue⟩ := next_usize pair active
  rw [cursorCall, bind_tc_ok] at actual
  exact ⟨next, cursor, (Result.ok.inj actual).symm, cursorValue, nextSpec.2.2.1.trans (by rw [weightedValue])⟩

private theorem integrate_product_prefix (left right : Shape) (output : I64)
    (actual : kernel.integrate_product left right = ok (.Ok output)) :
    output.val = ∑ pair ∈ Finset.range 81, depthTerm left right pair := by
  unfold kernel.integrate_product kernel.integrate_product_loop at actual
  refine LoopFacts.successful
    (body := fun (integral, pair) => kernel.integrate_product_loop.body left right integral pair)
    (invariant := fun (integral, pair) => pair.val ≤ 81 ∧
      integral.val = ∑ cursor ∈ Finset.range pair.val, depthTerm left right cursor)
    (measure := fun state => 81 - state.2.val)
    (post := fun result => match result with
      | .Err _ => True
      | .Ok value => value.val = ∑ cursor ∈ Finset.range 81, depthTerm left right cursor)
    ?_ ?_ _ (by simp) _ actual
  · rintro ⟨integral, pair⟩ ⟨next, cursor⟩ ⟨bounded, accumulated⟩ called
    by_cases active : pair.val < 81
    · obtain ⟨next', cursor', same, advance, value⟩ :=
        product_active left right integral pair active (.cont (next, cursor)) (by intro error; simp) called
      cases same
      change (cursor.val ≤ 81 ∧ next.val = ∑ cursor ∈ Finset.range cursor.val, depthTerm left right cursor) ∧
        81 - cursor.val < 81 - pair.val
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [advance, Finset.sum_range_succ, value, accumulated]
    · simp only [kernel.integrate_product_loop.body, powers_call, pair_count_call, bind_tc_ok,
        if_neg (show ¬pair < 81#usize from active)] at called
      obtain ⟨_, _, impossible⟩ := bind_success _ _ _ called
      cases impossible
  · rintro ⟨integral, pair⟩ result ⟨bounded, accumulated⟩ called
    cases result with
    | Err _ => trivial
    | Ok value =>
      by_cases active : pair.val < 81
      · obtain ⟨_, _, impossible, _, _⟩ :=
          product_active left right integral pair active (.done (.Ok value)) (by intro error; simp) called
        cases impossible
      · simp only [kernel.integrate_product_loop.body, powers_call, pair_count_call, bind_tc_ok,
          if_neg (show ¬pair < 81#usize from active)] at called
        obtain ⟨answer, narrow, same⟩ := bind_success _ _ _ called
        cases same
        change value.val = ∑ cursor ∈ Finset.range 81, depthTerm left right cursor
        rw [narrow_successful _ _ narrow, accumulated, show pair.val = 81 by omega]

private theorem sum_blocks {α : Type} [AddCommMonoid α] (count : ℕ) (term : ℕ → ℕ → α) :
    (∑ pair ∈ Finset.range (count * 9), term (pair / 9) (pair % 9)) =
      ∑ row ∈ Finset.range count, ∑ column ∈ Finset.range 9, term row column := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro column inside
    have bound := Finset.mem_range.mp inside
    simp [Nat.add_comm (count * 9) column, Nat.add_mul_div_right, Nat.div_eq_of_lt bound, Nat.mod_eq_of_lt bound]

theorem integrate_product_successful (left right : Shape) (output : I64)
    (actual : kernel.integrate_product left right = ok (.Ok output)) :
    output.val = ∑ p : Power, ∑ q : Power, (entry left p).val * (entry right q).val * scaledMoment p q := by
  rw [integrate_product_prefix left right output actual]
  let term : ℕ → ℕ → ℤ := fun p q => if hp : p < 9 then if hq : q < 9 then
    (entry left ⟨p, hp⟩).val * (entry right ⟨q, hq⟩).val * scaledMoment ⟨p, hp⟩ ⟨q, hq⟩ else 0 else 0
  have leftEq : (∑ pair ∈ Finset.range 81, depthTerm left right pair) =
      ∑ pair ∈ Finset.range (9 * 9), term (pair / 9) (pair % 9) := by
    apply Finset.sum_congr rfl
    intro pair inside
    have bound := Finset.mem_range.mp inside
    simp only [depthTerm, term, dif_pos (show pair / 9 < 9 by omega), dif_pos (Nat.mod_lt _ (by decide : 0 < 9))]
    rfl
  rw [leftEq, sum_blocks, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro p insideP
  have hp := Finset.mem_range.mp insideP
  simp only [term, dif_pos hp]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q insideQ
  simp only [dif_pos (Finset.mem_range.mp insideQ)]
  rfl

def GramMeaning (order : Usize) (gram : Gram) : Prop :=
  ∀ i j : Fin 8, i.val < order.val → j.val < order.val → (entry (entry gram i) j).val = gramNumerator i j

private abbrev GramState := ShapeTable × Gram × Usize × Usize

private def gramProgress : GramState → Prop := fun (shapes, gram, i, j) =>
  j.val ≤ i.val ∧
  (∀ a : Fin 8, a.val < i.val ∨ (a.val = i.val ∧ 0 < j.val) → ShapeMeaning a (entry shapes a)) ∧
  (∀ a b : Fin 8, max a.val b.val < i.val ∨ (max a.val b.val = i.val ∧ min a.val b.val < j.val) →
    (entry (entry gram a) b).val = gramNumerator a b)

private def gramMeasure : GramState → ℕ := fun (_, _, i, j) => 9 * (8 - i.val) + (8 - j.val)

private theorem index_mut_call {α : Type} {count : Usize} (values : Array α count)
    (index : Usize) (bound : index.val < count.val) :
    Array.index_mut_usize values index = ok (entry values ⟨index.val, bound⟩, values.set index) := by
  simp only [Array.index_mut_usize, entry_call values index bound, bind_tc_ok]

private def put (gram : Gram) (i j : Usize) (hi : i.val < 8) (value : I64) : Gram :=
  gram.set i ((entry gram ⟨i.val, hi⟩).set j value)

private theorem put_entry (gram : Gram) (i j : Usize) (hi : i.val < 8) (value : I64) (a b : Fin 8) :
    entry (entry (put gram i j hi value) a) b =
      if a.val = i.val ∧ b.val = j.val then value else entry (entry gram a) b := by
  unfold put
  rw [entry_set]
  by_cases same : a.val = i.val
  · have index : a = ⟨i.val, hi⟩ := Fin.ext same
    simp only [index, if_true, entry_set, true_and]
    rfl
  · simp [same]

private theorem gram_advanced (shapes ready : ShapeTable) (gram : Gram) (i j next column : Usize) (value : I64)
    (hi : i.val < 8) (hj : j.val < 8) (progress : gramProgress (shapes, gram, i, j))
    (complete : ∀ a : Fin 8, a.val ≤ i.val → ShapeMeaning a (entry ready a))
    (entryValue : value.val = gramNumerator ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (advance : (j.val = i.val ∧ next.val = i.val + 1 ∧ column.val = 0) ∨
      (j.val < i.val ∧ next.val = i.val ∧ column.val = j.val + 1)) :
    let updated := put (put gram i j hi value) j i hj value
    gramProgress (ready, updated, next, column) ∧ gramMeasure (ready, updated, next, column) <
      gramMeasure (shapes, gram, i, j) := by
  obtain ⟨ordered, _, previous⟩ := progress
  dsimp only [gramProgress, gramMeasure]
  refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
  · intro a built
    apply complete
    omega
  · intro a b integrated
    rw [put_entry, put_entry]
    by_cases reversed : a.val = j.val ∧ b.val = i.val
    · have indexA : a = (⟨j.val, hj⟩ : Fin 8) := Fin.ext reversed.1
      have indexB : b = (⟨i.val, hi⟩ : Fin 8) := Fin.ext reversed.2
      rw [if_pos reversed, entryValue, indexA, indexB, gramNumerator_comm]
    · rw [if_neg reversed]
      by_cases chosen : a.val = i.val ∧ b.val = j.val
      · have indexA : a = (⟨i.val, hi⟩ : Fin 8) := Fin.ext chosen.1
        have indexB : b = (⟨j.val, hj⟩ : Fin 8) := Fin.ext chosen.2
        rw [if_pos chosen, entryValue, indexA, indexB]
      · rw [if_neg chosen]
        apply previous
        omega

private theorem gram_active (order : Usize) (shapes : ShapeTable) (gram : Gram) (i j : Usize)
    (bounded : order.val ≤ 8) (active : i.val < order.val) (progress : gramProgress (shapes, gram, i, j))
    (flow : ControlFlow GramState (Calc Gram)) (notError : ∀ error, flow ≠ .done (.Err error))
    (actual : kernel.gram_matrix_loop.body order shapes gram i j = ok flow) :
    ∃ next, flow = .cont next ∧ gramProgress next ∧ gramMeasure next < gramMeasure (shapes, gram, i, j) := by
  have ordered := progress.1
  have knownShapes := progress.2.1
  have hi : i.val < (8#usize).val := by change i.val < 8; omega
  have hj : j.val < (8#usize).val := by change j.val < 8; omega
  unfold kernel.gram_matrix_loop.body at actual
  rw [if_pos (show i < order from active)] at actual
  by_cases first : j = 0#usize
  all_goals first
    | rw [if_pos first] at actual
      extract_step (kernel.shape i) as shape, shapeCall at actual excluding notError
      let ready := shapes.set i shape
      have complete (a : Fin 8) (inside : a.val ≤ i.val) : ShapeMeaning a (entry ready a) := by
        rw [show entry ready a = if a.val = i.val then shape else entry shapes a from entry_set _ _ _ _]
        split_ifs with same
        · have index : a = (⟨i.val, hi⟩ : Fin 8) := Fin.ext same
          rw [index]
          exact shape_successful i hi shape shapeCall
        · exact knownShapes a (Or.inl (by omega))
      rw [update_call shapes i hi shape, bind_tc_ok] at actual
    | rw [if_neg first] at actual
      let ready := shapes
      have complete (a : Fin 8) (inside : a.val ≤ i.val) : ShapeMeaning a (entry ready a) := by
        have nonzero : 0 < j.val := by scalar_tac
        exact knownShapes a (by omega)
  all_goals
    rw [entry_call ready i hi, bind_tc_ok, entry_call ready j hj, bind_tc_ok] at actual
    extract_step (kernel.integrate_product (entry ready ⟨i.val, hi⟩) (entry ready ⟨j.val, hj⟩))
      as value, productCall at actual excluding notError
    have entryValue : value.val = gramNumerator ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
      rw [integrate_product_successful _ _ _ productCall]
      have left := complete ⟨i.val, hi⟩ le_rfl
      have right := complete ⟨j.val, hj⟩ ordered
      unfold ShapeMeaning at left right
      unfold gramNumerator
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      exact congrArg₂ (fun a b : ℤ => a * b * scaledMoment p q) (left p) (right q)
    let stored := put gram i j hi value
    let finish (updated : Gram) : Result (ControlFlow GramState (Calc Gram)) :=
      if j = i then do
        let next ← i + 1#usize
        ok (.cont (ready, updated, next, 0#usize))
      else do
        let column ← j + 1#usize
        ok (.cont (ready, updated, i, column))
    simp only [entry_call gram i hi, index_mut_call gram i hi, bind_tc_ok] at actual
    change (do
      let newRow ← Array.update (entry gram ⟨i.val, hi⟩) j value
      let _ ← Array.index_usize (gram.set i newRow) j
      let (row, back) ← Array.index_mut_usize (gram.set i newRow) j
      let (_, rowBack) ← Array.index_mut_usize row i
      finish (back (rowBack value))) = ok flow at actual
    rw [update_call (entry gram ⟨i.val, hi⟩) j hj value, bind_tc_ok] at actual
    change (do
      let _ ← Array.index_usize stored j
      let (row, back) ← Array.index_mut_usize stored j
      let (_, rowBack) ← Array.index_mut_usize row i
      finish (back (rowBack value))) = ok flow at actual
    simp only [entry_call stored j hj, index_mut_call stored j hj, bind_tc_ok] at actual
    change (do
      let (_, rowBack) ← Array.index_mut_usize (entry stored ⟨j.val, hj⟩) i
      finish (stored.set j (rowBack value))) = ok flow at actual
    rw [index_mut_call (entry stored ⟨j.val, hj⟩) i hi, bind_tc_ok] at actual
    change finish (put stored j i hj value) = ok flow at actual
    unfold finish at actual
    by_cases diagonal : j = i
    · obtain ⟨next, nextCall, nextValue⟩ := next_usize i (by omega)
      simp only [if_pos diagonal, nextCall, bind_tc_ok] at actual
      have advance : j.val = i.val ∧ next.val = i.val + 1 ∧ (0#usize).val = 0 :=
        ⟨congrArg UScalar.val diagonal, nextValue, rfl⟩
      exact ⟨_, (Result.ok.inj actual).symm, gram_advanced shapes ready gram i j next 0#usize value hi hj
        progress complete entryValue (Or.inl advance)⟩
    · obtain ⟨column, columnCall, columnValue⟩ := next_usize j (by omega)
      simp only [if_neg diagonal, columnCall, bind_tc_ok] at actual
      have less : j.val < i.val := by scalar_tac
      exact ⟨_, (Result.ok.inj actual).symm, gram_advanced shapes ready gram i j i column value hi hj
        progress complete entryValue (Or.inr ⟨less, rfl, columnValue⟩)⟩

theorem gram_matrix_successful (order : Usize) (bounded : order.val ≤ 8) (gram : Gram)
    (actual : kernel.gram_matrix order = ok (.Ok gram)) : GramMeaning order gram := by
  unfold kernel.gram_matrix kernel.gram_matrix_loop at actual
  refine LoopFacts.successful
    (body := fun (shapes, gram, i, j) => kernel.gram_matrix_loop.body order shapes gram i j)
    (invariant := gramProgress) (measure := gramMeasure)
    (post := fun result => match result with | .Err _ => True | .Ok gram => GramMeaning order gram)
    ?_ ?_ _ ?_ _ actual
  · rintro ⟨shapes, gram, i, j⟩ next progress called
    by_cases active : i.val < order.val
    · obtain ⟨state, same, advanced, decreased⟩ := gram_active order shapes gram i j bounded active progress
        (.cont next) (by intro error; simp) called
      cases same
      exact ⟨advanced, decreased⟩
    · simp only [kernel.gram_matrix_loop.body, if_neg (show ¬i < order from active)] at called
      cases called
  · rintro ⟨shapes, gram, i, j⟩ result progress called
    cases result with
    | Err _ => trivial
    | Ok output =>
      by_cases active : i.val < order.val
      · obtain ⟨_, impossible, _, _⟩ := gram_active order shapes gram i j bounded active progress
          (.done (.Ok output)) (by intro error; simp) called
        cases impossible
      · simp only [kernel.gram_matrix_loop.body, if_neg (show ¬i < order from active)] at called
        cases called
        intro a b ha hb
        apply progress.2.2 a b
        omega
  · simp [gramProgress]

/-- info: 'Navier.FreeSurfaceResponseVerticalEnstrophy.Source.shape_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shape_successful

/-- info: 'Navier.FreeSurfaceResponseVerticalEnstrophy.Source.integrate_product_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integrate_product_successful

/-- info: 'Navier.FreeSurfaceResponseVerticalEnstrophy.Source.gram_matrix_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gram_matrix_successful

end Navier.FreeSurfaceResponseVerticalEnstrophy.Source
