import Navier.FreeSurfaceResponseResidualSource.ClockTripleAdmission

/-! Actual signed summation and row evaluation through the immutable v6 loop
bodies. Reference validity is obtained from the executed admission call; it is
never an availability or fit premise of the complete evaluator. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ClockTripleAssembly

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open ClockWordTransport ClockLoopTransport ClockTripleTransport ClockTripleAdmission

private theorem bind_success {A B : Type} {input : Result A} {next : A → Result B}
    {returned : B} (called : (input >>= next) = ok returned) :
    ∃ value, input = ok value ∧ next value = ok returned := by
  cases input <;> simp_all

def stateMap (state : reference.triple.SignedSum × Usize) :
    NavierArithmeticSource.reference.triple.SignedSum × Usize := (toSum state.1, state.2)

set_option backward.isDefEq.respectTransparency false in
theorem body_call (state : reference.triple.Admitted) (bounded : state.count.val ≤ 17)
    (sum : reference.triple.SignedSum) (index : Usize) (_within : index.val ≤ state.count.val) :
    mapResult (mapFlow stateMap (mapCore id toError))
      (reference.triple.Admitted.sum_loop.body state sum index) =
        NavierArithmeticSource.reference.triple.Admitted.sum_loop.body (toAdmitted state) (toSum sum) index := by
  unfold reference.triple.Admitted.sum_loop.body NavierArithmeticSource.reference.triple.Admitted.sum_loop.body
  simp only [toAdmitted]
  by_cases active : index < state.count
  · simp only [if_pos active]
    refine bind_transfer toDecoded _ (array_call toDecoded state.terms index (by scalar_tac)) ?_
    intro decoded
    refine bind_transfer (fun returned => (mapCore id toError returned.1, toSum returned.2)) _
      (term_call sum decoded) ?_
    rintro ⟨returned, updated⟩
    cases returned with
    | Err _ => rfl
    | Ok _ =>
      change mapResult (mapFlow stateMap (mapCore id toError))
        (do let advanced ← index + 1#usize; ok (.cont (updated, advanced))) =
          (do let advanced ← index + 1#usize; ok (.cont (toSum updated, advanced)))
      refine bind_transfer id _ (map_id _) ?_
      intro advanced
      rfl
  · simp only [if_neg active]
    refine bind_transfer id _ (by rw [finish_call, map_id]) ?_
    intro returned
    rfl

theorem body_progress (state : reference.triple.Admitted) (_bounded : state.count.val ≤ 17)
    (sum : reference.triple.SignedSum) (index : Usize) (_within : index.val ≤ state.count.val)
    (next : reference.triple.SignedSum × Usize)
    (called : reference.triple.Admitted.sum_loop.body state sum index = ok (.cont next)) :
    next.2.val ≤ state.count.val ∧ state.count.val-next.2.val < state.count.val-index.val := by
  unfold reference.triple.Admitted.sum_loop.body at called
  by_cases active : index < state.count
  · rw [if_pos active] at called
    obtain ⟨decoded, _, continued⟩ := bind_success called
    obtain ⟨⟨returned, updated⟩, _, continued⟩ := bind_success continued
    cases returned with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
      cases continued
    | Ok _ =>
      change ((do let advanced ← index + 1#usize; ok (.cont (updated, advanced))) :
        Result (ControlFlow (reference.triple.SignedSum × Usize)
          (core.result.Result (Bool × reference.Register 99#usize) reference.triple.Error))) =
            ok (.cont next) at continued
      obtain ⟨advanced, advanced_call, final⟩ := bind_success continued
      have arithmetic := Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
      rw [advanced_call, spec_ok] at arithmetic
      have pair_eq := ControlFlow.cont.inj (Result.ok.inj final)
      have advanced_value : next.2.val = index.val+1 := by
        rw [← pair_eq]
        scalar_tac
      constructor <;> scalar_tac
  · rw [if_neg active] at called
    obtain ⟨returned, _, final⟩ := bind_success called
    cases final

/-- This simulation premise is a proved reference source call, discharged by
sum_spec below; it is not exported as a clock availability assumption. -/
theorem loop_return (state : reference.triple.Admitted) (bounded : state.count.val ≤ 17)
    (initial : reference.triple.SignedSum)
    (returned : core.result.Result (Bool × reference.Register 99#usize) NavierArithmeticSource.reference.triple.Error)
    (reference_call : NavierArithmeticSource.reference.triple.Admitted.sum_loop
      (toAdmitted state) (toSum initial) 0#usize = ok returned) :
    reference.triple.Admitted.sum_loop state initial 0#usize
      ⦃ output => mapCore id toError output = returned ⦄ := by
  unfold NavierArithmeticSource.reference.triple.Admitted.sum_loop at reference_call
  unfold reference.triple.Admitted.sum_loop
  exact simulate stateMap (mapCore id toError)
    (fun (sum, index) => reference.triple.Admitted.sum_loop.body state sum index)
    (fun (sum, index) => NavierArithmeticSource.reference.triple.Admitted.sum_loop.body
      (toAdmitted state) sum index)
    (fun current => current.2.val ≤ state.count.val)
    (fun current => state.count.val-current.2.val)
    (fun (sum, index) within => body_call state bounded sum index within)
    (fun (sum, index) next within call => body_progress state bounded sum index within next call)
    (initial, 0#usize) (by simp) returned reference_call

def emptySum : reference.triple.SignedSum :=
  ⟨⟨Array.repeat 99#usize 0#u64⟩, ⟨Array.repeat 99#usize 0#u64⟩⟩

theorem sum_call (state : reference.triple.Admitted)
    (valid : Navier.SourceProofs.Arithmetic.TripleRow.StateValid (toAdmitted state)) :
    mapResult (mapCore id toError) (reference.triple.Admitted.sum state) =
      NavierArithmeticSource.reference.triple.Admitted.sum (toAdmitted state) := by
  obtain ⟨returned, called, _⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.TripleRow.sum_spec (toAdmitted state) valid)
  have as_loop : NavierArithmeticSource.reference.triple.Admitted.sum_loop
      (toAdmitted state) (toSum emptySum) 0#usize = ok returned := called
  have bounded : state.count.val ≤ 17 := valid.1
  obtain ⟨output, actual_call, same⟩ := spec_imp_exists (loop_return state bounded emptySum returned as_loop)
  change mapResult (mapCore id toError)
    (reference.triple.Admitted.sum_loop state emptySum 0#usize) = _
  rw [actual_call, called]
  simpa only [mapResult, bind_tc_ok] using congrArg Result.ok same

set_option backward.isDefEq.respectTransparency false in
/-- No caller domain premise: the actual raw evaluator supplies the decoded
state invariant before the source summation transport is used. -/
theorem evaluate_call (terms : Slice reference.triple.Term) :
    mapResult (mapCore toRow toError) (reference.triple.evaluate terms) =
      NavierArithmeticSource.reference.triple.evaluate (toTerms terms) := by
  obtain ⟨admitted, admitted_call, admitted_meaning⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.TripleAdmission.admit_spec (toTerms terms))
  have mapped := admit_call terms
  rw [admitted_call] at mapped
  obtain ⟨admission, source_admission, same⟩ := map_success _ _ _ mapped
  rw [← same] at admitted_call admitted_meaning
  unfold reference.triple.evaluate NavierArithmeticSource.reference.triple.evaluate
  rw [source_admission, admitted_call]
  simp only [bind_tc_ok]
  cases admission with
  | Err _ => rfl
  | Ok state =>
    have valid := Navier.SourceProofs.Arithmetic.TripleRow.decoded_input_valid
      (toTerms terms) (toAdmitted state) admitted_meaning
    obtain ⟨returned, sum_reference, _⟩ := spec_imp_exists
      (Navier.SourceProofs.Arithmetic.TripleRow.sum_spec (toAdmitted state) valid)
    have sum_mapped := sum_call state valid
    rw [sum_reference] at sum_mapped
    obtain ⟨output, sum_source, sum_same⟩ := map_success _ _ _ sum_mapped
    rw [← sum_same] at sum_reference
    simp only [mapCore, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    rw [sum_source, sum_reference]
    cases output with
    | Err _ => rfl
    | Ok pair => cases pair; rfl

def Meaning (terms : Slice reference.triple.Term)
    (returned : core.result.Result reference.triple.Row reference.triple.Error) : Prop :=
  match returned with
  | .Ok row =>
    Navier.SourceProofs.Arithmetic.TripleAdmission.InputAdmitted (toTerms terms) ∧
    (toRow row).terms = toTerms terms ∧
    Navier.SourceProofs.Arithmetic.denote row.numerator =
      (Navier.SourceProofs.Arithmetic.TripleRow.wordValue (toTerms terms)).natAbs ∧
    (if row.negative then -(Navier.SourceProofs.Arithmetic.denote row.numerator : ℤ)
      else Navier.SourceProofs.Arithmetic.denote row.numerator) =
        Navier.SourceProofs.Arithmetic.TripleRow.wordValue (toTerms terms) ∧
    row.negative = decide (Navier.SourceProofs.Arithmetic.TripleRow.wordValue (toTerms terms) < 0) ∧
    Navier.SourceProofs.Arithmetic.denote row.numerator < 2^6299
  | .Err _ => ¬Navier.SourceProofs.Arithmetic.TripleAdmission.InputAdmitted (toTerms terms)

theorem evaluate_spec (terms : Slice reference.triple.Term) :
    reference.triple.evaluate terms ⦃ returned => Meaning terms returned ⦄ := by
  obtain ⟨reference, reference_call, meaning⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.TripleRow.evaluate_spec (toTerms terms))
  rw [← evaluate_call] at reference_call
  obtain ⟨returned, called, same⟩ := map_success _ _ _ reference_call
  rw [called, spec_ok]
  rw [← same] at meaning
  cases returned <;> exact meaning

theorem capacity_excluded (terms : Slice reference.triple.Term) :
    reference.triple.evaluate terms ≠ ok (.Err .Capacity) := by
  intro called
  have mapped := evaluate_call terms
  rw [called] at mapped
  exact Navier.SourceProofs.Arithmetic.TripleRow.evaluate_capacity_excluded
    (toTerms terms) mapped.symm

end
end Navier.FreeSurfaceResponseResidualSource.ClockTripleAssembly
