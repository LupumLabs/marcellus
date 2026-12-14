import Navier.Stokes3MixedLookupCapture.Funs

/-! The emitted terminal shifted-row lookup on the strictly sorted catalogue. -/

open Aeneas Aeneas.Std WP Result
open NavierStokes3MixedLookupCapture.cartesian.stokes3.certificate
open NavierStokes3MixedLookupCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3MixedLookupCapture

set_option autoImplicit false

abbrev Key := Array I64 3#usize
abbrev Word := I128 × U8
abbrev LookupReply := core.result.Result Word CertificateRefusal

def outputKey (o : mixed.Output) : List Int := arrayKey o.physical

def sortedUnique (outputs : Slice mixed.Output) : Prop :=
  outputs.val.Pairwise (fun a b => outputKey a < outputKey b)

private theorem unique_key {outputs : Slice mixed.Output} (sorted : sortedUnique outputs)
    {a b : mixed.Output} (ha : a ∈ outputs.val) (hb : b ∈ outputs.val) (same : outputKey a = outputKey b) :
    a = b := by
  obtain ⟨i, hi, ai⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, bj⟩ := List.getElem_of_mem hb
  rcases lt_trichotomy i j with lt | eq | gt
  · have order := List.pairwise_iff_getElem.mp sorted i j hi hj lt
    rw [ai, bj, same] at order
    exact (lt_irrefl _ order).elim
  · subst j
    exact ai.symm.trans bj
  · have order := List.pairwise_iff_getElem.mp sorted j i hj hi gt
    rw [ai, bj, same] at order
    exact (lt_irrefl _ order).elim

/-- The lookup's exact return, allowing the caller to distinguish missing and
unfilled with an output-catalogue membership witness. -/
theorem lookup_returns (outputs : Slice mixed.Output) (key : Key) (sorted : sortedUnique outputs) :
    ∃ result, mixed.lookup_output outputs key = ok result ∧
      (match result with
      | .Ok pair => ∃ out ∈ outputs.val, outputKey out = arrayKey key ∧ out.word = some pair
      | .Err refusal => refusal = .ReferenceMismatch ∧
          ∀ out ∈ outputs.val, outputKey out = arrayKey key → out.word = none) := by
  let getKey :=
    mixed.lookup_output.closure.Insts.CoreOpsFunctionFnMutTupleSharedOutputArrayI643
  let order := Array.Insts.CoreCmpOrd 3#usize core.cmp.OrdI64
  let probe (x : mixed.Output) := order.cmp x.physical key
  have exactProbe (x : mixed.Output) : probe x = ok (orderAt (outputKey x) (arrayKey key)) := by
    exact array_compare x.physical key
  have pure (f : mixed.lookup_output.closure) (o : mixed.Output) :
      getKey.call_mut f o = ok (o.physical, f) := rfl
  obtain ⟨index, search, found⟩ := searchBy_returns outputs outputKey (arrayKey key) probe exactProbe sorted
  have searchReturn : core.slice.Slice.binary_search_by_key getKey order outputs key () = ok index :=
    (binary_search_pure getKey order outputs key () mixed.Output.physical pure).trans search
  cases index with
  | Ok index =>
    obtain ⟨present, matching_key⟩ := found
    obtain ⟨out, read, value⟩ := spec_imp_exists (Slice.index_usize_spec outputs index present)
    have mem : out ∈ outputs.val := value ▸ List.getElem_mem present
    have same : outputKey out = arrayKey key := value ▸ matching_key
    have emitted :
        mixed.lookup_output outputs key =
          core.option.Option.ok_or out.word CertificateRefusal.ReferenceMismatch := by
      unfold mixed.lookup_output
      change (do
        let r ← core.slice.Slice.binary_search_by_key getKey order outputs key ()
        let r1 ← core.result.Result.map_err
          mixed.lookup_output.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeCertificateRefusal r ()
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | .Continue val =>
          let o ← Slice.index_usize outputs val
          core.option.Option.ok_or o.word CertificateRefusal.ReferenceMismatch
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Word (core.convert.FromSame CertificateRefusal) residual) = _
      simp only [searchReturn, bind_tc_ok, core.result.Result.map_err,
        NavierFreeSurfaceResponsePiecewiseChargeSource.core.result.Result.map_err,
        core.result.Result.Insts.CoreOpsTry.branch, read]
    cases word : out.word with
    | none =>
      refine ⟨.Err .ReferenceMismatch, by rw [emitted, word]; rfl, rfl, ?_⟩
      intro row member matchKey
      have eq := unique_key sorted member mem (matchKey.trans same.symm)
      exact eq ▸ word
    | some pair =>
      refine ⟨.Ok pair, by rw [emitted, word]; rfl, out, mem, same, word⟩
  | Err index =>
    obtain ⟨_, less, greater⟩ := found
    have absent : ∀ o ∈ outputs.val, outputKey o ≠ arrayKey key := by
      intro o mem equal
      obtain ⟨i, within, same⟩ := List.getElem_of_mem mem
      have eq := congrArg outputKey same |>.trans equal
      by_cases before : i < index.val
      · exact (less i within before).ne eq
      · exact (greater i within (Nat.le_of_not_lt before)).ne' eq
    have emitted : mixed.lookup_output outputs key = ok (.Err .ReferenceMismatch) := by
      unfold mixed.lookup_output
      change (do
        let r ← core.slice.Slice.binary_search_by_key getKey order outputs key ()
        let r1 ← core.result.Result.map_err
          mixed.lookup_output.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeCertificateRefusal r ()
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | .Continue val =>
          let o ← Slice.index_usize outputs val
          core.option.Option.ok_or o.word CertificateRefusal.ReferenceMismatch
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Word (core.convert.FromSame CertificateRefusal) residual) = _
      rw [searchReturn]
      rfl
    exact ⟨.Err .ReferenceMismatch, emitted, rfl, fun o mem eq => (absent o mem eq).elim⟩

/-- A filled exact key is consumed verbatim from the ordered catalogue. -/
theorem lookup_ok_iff (outputs : Slice mixed.Output) (key : Key) (sorted : sortedUnique outputs)
    (word : Word) :
    mixed.lookup_output outputs key = ok (.Ok word) ↔
      ∃ out ∈ outputs.val, outputKey out = arrayKey key ∧ out.word = some word := by
  obtain ⟨reply, call, exactReply⟩ := lookup_returns outputs key sorted
  cases reply with
  | Ok observed =>
    obtain ⟨out, mem, same, bytes⟩ := exactReply
    rw [call]
    constructor
    · rintro ⟨rfl⟩
      exact ⟨out, mem, same, bytes⟩
    · rintro ⟨row, member, matching, wanted⟩
      have eq := unique_key sorted member mem (matching.trans same.symm)
      rw [eq, bytes] at wanted
      cases wanted
      rfl
  | Err err =>
    rw [call]
    constructor
    · intro h
      cases h
    · rintro ⟨out, mem, same, bytes⟩
      rw [exactReply.2 out mem same] at bytes
      cases bytes

/-- Missing and unfilled keys both take the original ReferenceMismatch branch.
The opposite branch contains exactly the original stored pair. -/
theorem lookup_refuses_iff (outputs : Slice mixed.Output) (key : Key) (sorted : sortedUnique outputs) :
    mixed.lookup_output outputs key = ok (.Err .ReferenceMismatch) ↔
      (∀ out ∈ outputs.val, outputKey out = arrayKey key → out.word = none) := by
  obtain ⟨reply, call, exactReply⟩ := lookup_returns outputs key sorted
  cases reply with
  | Ok observed =>
    obtain ⟨out, mem, same, bytes⟩ := exactReply
    rw [call]
    constructor
    · intro h
      cases h
    · intro none
      rw [none out mem same] at bytes
      cases bytes
  | Err err =>
    obtain ⟨rfl, all⟩ := exactReply
    exact ⟨fun _ => all, fun _ => call⟩

end NavierStokes3MixedLookupCapture

/-- info: 'NavierStokes3MixedLookupCapture.lookup_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedLookupCapture.lookup_ok_iff

/-- info: 'NavierStokes3MixedLookupCapture.lookup_refuses_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedLookupCapture.lookup_refuses_iff
