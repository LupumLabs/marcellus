import Navier.FreeSurfaceResponseResidualSource.ClockTripleTransport

/-! The actual residual triple-admission traversal is transported through its
bounded emitted loop to the checked reference decoder. Raw words, errors and
decoded storage remain source-linked; no finiteness premise is required. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ClockTripleAdmission

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open ClockWordTransport ClockLoopTransport ClockTripleTransport

private theorem bind_success {A B : Type} {input : Result A} {next : A → Result B}
    {returned : B} (called : (input >>= next) = ok returned) :
    ∃ value, input = ok value ∧ next value = ok returned := by
  cases input <;> simp_all

theorem terms_length (terms : Slice reference.triple.Term) :
    (toTerms terms).val.length = terms.val.length := by simp only [toTerms, mapSlice, List.length_map]

theorem terms_count (terms : Slice reference.triple.Term) : Slice.len (toTerms terms) = Slice.len terms := by
  apply UScalar.eq_imp
  simp only [Slice.len_val, terms_length]

theorem slice_call (terms : Slice reference.triple.Term) (index : Usize)
    (inside : index.val < terms.val.length) :
    mapResult toTerm (Slice.index_usize terms index) = Slice.index_usize (toTerms terms) index := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Slice.index_usize_spec terms index (by simpa only [Slice.length] using inside))
  obtain ⟨converted, converted_call, converted_value⟩ := spec_imp_exists
    (Slice.index_usize_spec (toTerms terms) index (by
      simpa only [Slice.length, terms_length] using inside))
  rw [called, converted_call]
  simp only [mapResult, bind_tc_ok]
  congr 1
  rw [same, converted_value]
  simp only [toTerms, mapSlice, List.getElem_map]

theorem update_call {A B : Type} {N : Usize} (f : A → B) (values : Array A N)
    (index : Usize) (value : A) (inside : index.val < N.val) :
    mapResult (mapArray f) (Array.update values index value) =
      Array.update (mapArray f values) index (f value) := by
  obtain ⟨updated, called, same⟩ := spec_imp_exists
    (Array.update_spec values index value (by simpa using inside))
  obtain ⟨converted, converted_call, converted_value⟩ := spec_imp_exists
    (Array.update_spec (mapArray f values) index (f value) (by simpa using inside))
  subst updated
  subst converted
  rw [called, converted_call]
  simp only [mapResult, bind_tc_ok, map_set]

def stateMap (state : Array reference.triple.Decoded 17#usize × Usize) :
    Array NavierArithmeticSource.reference.triple.Decoded 17#usize × Usize :=
  (mapArray toDecoded state.1, state.2)

set_option backward.isDefEq.respectTransparency false in
theorem body_call (terms : Slice reference.triple.Term) (bounded : terms.val.length ≤ 17)
    (decoded : Array reference.triple.Decoded 17#usize) (index : Usize)
    (_within : index.val ≤ terms.val.length) :
    mapResult (mapFlow stateMap (mapCore toAdmitted toError))
      (reference.triple.admit_loop.body terms (Slice.len terms) decoded index) =
        NavierArithmeticSource.reference.triple.admit_loop.body
          (toTerms terms) (Slice.len terms) (mapArray toDecoded decoded) index := by
  unfold reference.triple.admit_loop.body NavierArithmeticSource.reference.triple.admit_loop.body
  by_cases active : index < Slice.len terms
  · simp only [if_pos active]
    have inside : index.val < terms.val.length := by scalar_tac
    refine bind_transfer toTerm _ (slice_call terms index inside) ?_
    intro raw
    refine bind_transfer (mapCore toDecoded toError) _ (decode_call raw index) ?_
    intro returned
    cases returned with
    | Err _ => rfl
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, mapCore]
      refine bind_transfer (mapArray toDecoded) _
        (update_call toDecoded decoded index value (by scalar_tac)) ?_
      intro updated
      refine bind_transfer id _ (map_id _) ?_
      intro advanced
      rfl
  · simp only [if_neg active]
    rfl

theorem body_progress (terms : Slice reference.triple.Term) (_bounded : terms.val.length ≤ 17)
    (decoded : Array reference.triple.Decoded 17#usize) (index : Usize)
    (_within : index.val ≤ terms.val.length)
    (next : Array reference.triple.Decoded 17#usize × Usize)
    (called : reference.triple.admit_loop.body terms (Slice.len terms) decoded index = ok (.cont next)) :
    next.2.val ≤ terms.val.length ∧ terms.val.length-next.2.val < terms.val.length-index.val := by
  unfold reference.triple.admit_loop.body at called
  by_cases active : index < Slice.len terms
  · rw [if_pos active] at called
    have inside : index.val < terms.val.length := by scalar_tac
    obtain ⟨raw, _, continued⟩ := bind_success called
    obtain ⟨returned, _, continued⟩ := bind_success continued
    cases returned with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
      cases continued
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
      obtain ⟨updated, _, continued⟩ := bind_success continued
      obtain ⟨advanced, advanced_call, final⟩ := bind_success continued
      have arithmetic := Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
      rw [advanced_call, spec_ok] at arithmetic
      have pair_eq := ControlFlow.cont.inj (Result.ok.inj final)
      have advanced_value : next.2.val = index.val+1 := by
        rw [← pair_eq]
        scalar_tac
      constructor <;> omega
  · rw [if_neg active] at called
    cases called

/-- Exact source-call transport for the bounded decoder traversal. -/
theorem loop_call (terms : Slice reference.triple.Term) (bounded : terms.val.length ≤ 17)
    (initial : Array reference.triple.Decoded 17#usize) :
    mapResult (mapCore toAdmitted toError)
      (reference.triple.admit_loop terms (Slice.len terms) initial 0#usize) =
        NavierArithmeticSource.reference.triple.admit_loop
          (toTerms terms) (Slice.len terms) (mapArray toDecoded initial) 0#usize := by
  obtain ⟨returned, reference_call, _⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.TripleAdmission.admit_loop_spec (toTerms terms)
      (by simpa only [terms_length] using bounded) (mapArray toDecoded initial))
  rw [terms_count] at reference_call
  unfold NavierArithmeticSource.reference.triple.admit_loop at reference_call
  have actual := simulate stateMap (mapCore toAdmitted toError)
    (fun (decoded, index) => reference.triple.admit_loop.body terms (Slice.len terms) decoded index)
    (fun (decoded, index) => NavierArithmeticSource.reference.triple.admit_loop.body
      (toTerms terms) (Slice.len terms) decoded index)
    (fun state => state.2.val ≤ terms.val.length)
    (fun state => terms.val.length-state.2.val)
    (fun (decoded, index) within => body_call terms bounded decoded index within)
    (fun (decoded, index) next within call => body_progress terms bounded decoded index within next call)
    (initial, 0#usize) (by simp) returned reference_call
  obtain ⟨value, actual_call, same⟩ := spec_imp_exists actual
  unfold reference.triple.admit_loop NavierArithmeticSource.reference.triple.admit_loop
  rw [actual_call, reference_call]
  simpa only [mapResult, bind_tc_ok] using congrArg Result.ok same

theorem zero_decoded : toDecoded reference.triple.Decoded.ZERO =
    NavierArithmeticSource.reference.triple.Decoded.ZERO := by
  simp [toDecoded, mapArray, reference.triple.Decoded.ZERO,
    NavierArithmeticSource.reference.triple.Decoded.ZERO,
    binary64.Finite.ZERO, NavierArithmeticSource.binary64.Finite.ZERO,
    toFinite, toMagnitude, Array.repeat]

theorem initial_storage : mapArray toDecoded (Array.repeat 17#usize reference.triple.Decoded.ZERO) =
    Array.repeat 17#usize NavierArithmeticSource.reference.triple.Decoded.ZERO := by
  apply Subtype.ext
  simp only [mapArray, Array.repeat, List.map_replicate, zero_decoded]

/-- The complete actual admission call, including both refusal constructors,
commutes with the checked reference call for arbitrary raw words. -/
theorem admit_call (terms : Slice reference.triple.Term) :
    mapResult (mapCore toAdmitted toError) (reference.triple.admit terms) =
      NavierArithmeticSource.reference.triple.admit (toTerms terms) := by
  unfold reference.triple.admit NavierArithmeticSource.reference.triple.admit
  rw [terms_count]
  by_cases large : Slice.len terms > 17#usize
  · simp only [if_pos large]
    rfl
  · simp only [if_neg large]
    have bounded : terms.val.length ≤ 17 := by scalar_tac
    rw [loop_call terms bounded, initial_storage]

end
end Navier.FreeSurfaceResponseResidualSource.ClockTripleAdmission
