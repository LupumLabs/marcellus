import Navier.FreeSurfaceResponseResidualSource.ClockLoopTransport

/-! Exact calls of the residual model's distinct triple-row types are linked
to the checked reference arithmetic. No arithmetic result or capacity bound is
postulated by these transport equations. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.ClockTripleTransport

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open ClockWordTransport ClockLoopTransport

def mapCore {A B E F : Type} (valueMap : A → B) (errorMap : E → F) :
    core.result.Result A E → core.result.Result B F
  | .Ok value => .Ok (valueMap value)
  | .Err error => .Err (errorMap error)

def toError : reference.triple.Error → NavierArithmeticSource.reference.triple.Error
  | .TermCount count => .TermCount count
  | .Nonfinite term factor => .Nonfinite term factor
  | .Capacity => .Capacity

def toTerm (value : reference.triple.Term) : NavierArithmeticSource.reference.triple.Term :=
  ⟨value.factors, value.subtract⟩

def toTerms (values : Slice reference.triple.Term) : Slice NavierArithmeticSource.reference.triple.Term :=
  mapSlice toTerm values

def toDecoded (value : reference.triple.Decoded) : NavierArithmeticSource.reference.triple.Decoded :=
  ⟨mapArray toFinite value.factors, value.subtract⟩

def toAdmitted (value : reference.triple.Admitted) : NavierArithmeticSource.reference.triple.Admitted :=
  ⟨value.count, mapArray toDecoded value.terms⟩

def toSum (value : reference.triple.SignedSum) : NavierArithmeticSource.reference.triple.SignedSum :=
  ⟨value.positive, value.negative⟩

def toRow (value : reference.triple.Row) : NavierArithmeticSource.reference.triple.Row :=
  ⟨toTerms value.terms, value.negative, value.numerator⟩

theorem bind_transfer {A B C D : Type} (f : A → C) (g : B → D)
    {source : Result A} {target : Result C}
    {sourceNext : A → Result B} {targetNext : C → Result D}
    (input_call : mapResult f source = target)
    (next_call : ∀ value, mapResult g (sourceNext value) = targetNext (f value)) :
    mapResult g (source >>= sourceNext) = (target >>= targetNext) := by
  rw [← input_call]
  cases source with
  | fail _ => rfl
  | div => rfl
  | ok value => exact next_call value

theorem array_call {A B : Type} {N : Usize} (f : A → B) (values : Array A N)
    (index : Usize) (inside : index.val < N.val) :
    mapResult f (Array.index_usize values index) =
      Array.index_usize (mapArray f values) index := by
  rw [read_call values index inside, read_call (mapArray f values) index inside]
  simp only [mapResult, bind_tc_ok, map_read]

theorem finite_to_call (word : U64) :
    mapResult (Option.map toFinite) (binary64.Finite.from_bits word) =
      NavierArithmeticSource.binary64.Finite.from_bits word := by
  rw [ClockWordTransport.finite_call, map_comp]
  have inverse : Option.map toFinite ∘ Option.map fromFinite = id := by
    funext value
    cases value <;> simp only [Function.comp_apply, Option.map_none, Option.map_some, finite_roundtrip_old, id_eq]
  rw [inverse, map_id]

theorem finite_call (word : U64) (term factor : Usize) :
    mapResult (mapCore toFinite toError) (reference.triple.finite word term factor) =
      NavierArithmeticSource.reference.triple.finite word term factor := by
  unfold reference.triple.finite NavierArithmeticSource.reference.triple.finite
  refine bind_transfer (Option.map toFinite) _ (finite_to_call word) ?_
  intro result
  cases result <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem decode_call (raw : reference.triple.Term) (index : Usize) :
    mapResult (mapCore toDecoded toError) (reference.triple.decode raw index) =
      NavierArithmeticSource.reference.triple.decode (toTerm raw) index := by
  unfold reference.triple.decode NavierArithmeticSource.reference.triple.decode
  simp only [toTerm]
  refine bind_transfer id _ (map_id _) ?_
  intro first
  refine bind_transfer (mapCore toFinite toError) _ (finite_call first index 0#usize) ?_
  intro first_result
  cases first_result with
  | Err error => rfl
  | Ok first =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, mapCore]
    refine bind_transfer id _ (map_id _) ?_
    intro second
    refine bind_transfer (mapCore toFinite toError) _ (finite_call second index 1#usize) ?_
    intro second_result
    cases second_result with
    | Err error => rfl
    | Ok second =>
      simp only [bind_tc_ok, mapCore]
      refine bind_transfer id _ (map_id _) ?_
      intro third
      refine bind_transfer (mapCore toFinite toError) _ (finite_call third index 2#usize) ?_
      intro third_result
      cases third_result <;> rfl

theorem add_call (target value : reference.Register 99#usize) :
    mapResult (fun returned => (mapCore id toError returned.1, returned.2))
      (reference.triple.add target value) =
        NavierArithmeticSource.reference.triple.add target value := by
  obtain ⟨⟨carry, output⟩, called, _⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.overflowing_add_spec target value)
  unfold reference.triple.add NavierArithmeticSource.reference.triple.add
  have source_call : reference.Register.overflowing_add target value = ok (carry, output) := called
  simp only [source_call, called, bind_tc_ok]
  cases carry <;> rfl

theorem finish_call (sum : reference.triple.SignedSum) :
    reference.triple.SignedSum.finish sum =
      NavierArithmeticSource.reference.triple.SignedSum.finish (toSum sum) := by
  unfold reference.triple.SignedSum.finish NavierArithmeticSource.reference.triple.SignedSum.finish toSum
  simp only [ClockWordTransport.compare_call, ClockWordTransport.subtract_call]
  unfold reference.Register.ZERO NavierArithmeticSource.reference.Register.ZERO
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem term_call (sum : reference.triple.SignedSum) (term : reference.triple.Decoded) :
    mapResult (fun returned => (mapCore id toError returned.1, toSum returned.2))
      (reference.triple.SignedSum.term sum term) =
        NavierArithmeticSource.reference.triple.SignedSum.term (toSum sum) (toDecoded term) := by
  unfold reference.triple.SignedSum.term NavierArithmeticSource.reference.triple.SignedSum.term
  simp only [toDecoded, toSum]
  refine bind_transfer toFinite _ (array_call toFinite term.factors 0#usize (by decide)) ?_
  intro first
  refine bind_transfer toMagnitude _ (by rfl) ?_
  intro first_magnitude
  refine bind_transfer toFinite _ (array_call toFinite term.factors 1#usize (by decide)) ?_
  intro second
  refine bind_transfer toMagnitude _ (by rfl) ?_
  intro second_magnitude
  refine bind_transfer toFinite _ (array_call toFinite term.factors 2#usize (by decide)) ?_
  intro third
  refine bind_transfer toMagnitude _ (by rfl) ?_
  intro third_magnitude
  refine bind_transfer id _ (by rw [ClockWordTransport.product_call, map_id]) ?_
  intro product
  refine bind_transfer id _ (by rfl) ?_
  intro first_negative
  refine bind_transfer id _ (by rfl) ?_
  intro second_negative
  refine bind_transfer id _ (by rfl) ?_
  intro third_negative
  simp only [id_eq]
  split_ifs
  · refine bind_transfer (fun returned => (mapCore id toError returned.1, returned.2)) _
      (add_call sum.negative product) ?_
    rintro ⟨returned, output⟩
    rfl
  · refine bind_transfer (fun returned => (mapCore id toError returned.1, returned.2)) _
      (add_call sum.positive product) ?_
    rintro ⟨returned, output⟩
    rfl

end
end Navier.FreeSurfaceResponseResidualSource.ClockTripleTransport
