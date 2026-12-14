import Navier.Stokes3FrameInitCapture.FrameValues

/-! Original-index provenance for the successful paired catalogue prefix. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation
open Navier.Stokes3ViscosityProducerCapture (bind_successful)

namespace Navier.Stokes3FrameInitCapture.CatalogueRows

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Modes := Slice PhaseFrequency.Modes
abbrev Terminal := Slice ModeTrace.Amplitudes
abbrev Supports := alloc.vec.Vec PhaseFrequency.Frequencies
abbrev Values := alloc.vec.Vec ModeTrace.Values
abbrev NegClosure := row.frame_catalogue_rows.closure

def count (modes : Modes) (terminal : Terminal) : Nat := min modes.val.length terminal.val.length

def modeAt (modes : Modes) (terminal : Terminal) (i : Fin (count modes terminal)) : PhaseFrequency.Modes :=
  modes.val[i.val]'(i.isLt.trans_le (Nat.min_le_left _ _))

def terminalAt (modes : Modes) (terminal : Terminal) (i : Fin (count modes terminal)) : ModeTrace.Amplitudes :=
  terminal.val[i.val]'(i.isLt.trans_le (Nat.min_le_right _ _))

def RawZero (b : ModeTrace.Amplitudes) : Prop := ∀ j : Fin 3,
  (Frequency.coordinate b j).lo.mantissa.val = 0 ∧ (Frequency.coordinate b j).hi.mantissa.val = 0

instance (b : ModeTrace.Amplitudes) : Decidable (RawZero b) := by unfold RawZero; infer_instance

def negateLabel (l : PhaseFrequency.Frequencies) : Result PhaseFrequency.Frequencies :=
  core.array.Array.map row.frame_catalogue_rows.closure.Insts.CoreOpsFunctionFnMutTupleI64I64 l ()

structure Pair (modes : Modes) (terminal : Terminal) (matrix : PhaseFrequency.Matrix) (phase : PhaseTurn.Phase) where
  index : Fin (count modes terminal)
  lattice : PhaseFrequency.Frequencies
  negative : PhaseFrequency.Frequencies
  value : ModeTrace.Values
  conjugate : ModeTrace.Values
  active : ¬RawZero (terminalAt modes terminal index)
  called : row.frame_mode (modeAt modes terminal index) (terminalAt modes terminal index) matrix phase =
    ok (.Ok (lattice, value, conjugate))
  mapped : negateLabel lattice = ok negative
  negativeValue : ∀ j : Fin 3, (Frequency.coordinate negative j).val = -(Frequency.coordinate lattice j).val

inductive PairedPrefix (modes : Modes) (terminal : Terminal) (matrix : PhaseFrequency.Matrix)
    (phase : PhaseTurn.Phase) (normal : Bool) : Nat → List PhaseFrequency.Frequencies → List ModeTrace.Values → Prop
  | nil : PairedPrefix modes terminal matrix phase normal 0 [] []
  | skip {k fs vs} (prior : PairedPrefix modes terminal matrix phase normal k fs vs)
      (inside : k < count modes terminal)
      (skipped : normal = false ∨ RawZero (terminalAt modes terminal ⟨k, inside⟩)) :
      PairedPrefix modes terminal matrix phase normal (k+1) fs vs
  | emit {k fs vs} (prior : PairedPrefix modes terminal matrix phase normal k fs vs)
      (isNormal : normal = true) (pair : Pair modes terminal matrix phase) (same : pair.index.val = k) :
      PairedPrefix modes terminal matrix phase normal (k+1)
        (fs ++ [pair.lattice, pair.negative]) (vs ++ [pair.value, pair.conjugate])

def supportList {modes terminal matrix phase} (pairs : List (Pair modes terminal matrix phase)) :=
  pairs.flatMap (fun p => [p.lattice, p.negative])
def valueList {modes terminal matrix phase} (pairs : List (Pair modes terminal matrix phase)) :=
  pairs.flatMap (fun p => [p.value, p.conjugate])

theorem PairedPrefix.pairs {modes terminal matrix phase normal k fs vs}
    (trace : PairedPrefix modes terminal matrix phase normal k fs vs) :
    ∃ entries : List (Pair modes terminal matrix phase), fs = supportList entries ∧ vs = valueList entries ∧
      List.Pairwise (fun a b => a.index.val < b.index.val) entries ∧ ∀ p ∈ entries, p.index.val < k := by
  induction trace with
  | nil => exact ⟨[], rfl, rfl, .nil, by simp⟩
  | @skip k fs vs prior inside skipped ih =>
      obtain ⟨entries, f, v, ordered, bounded⟩ := ih
      exact ⟨entries, f, v, ordered, fun p member => (bounded p member).trans (by omega)⟩
  | @emit k fs vs prior isNormal pair same ih =>
      obtain ⟨entries, f, v, ordered, bounded⟩ := ih
      refine ⟨entries ++ [pair], ?_, ?_, ?_, ?_⟩
      · simp only [supportList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [f]
        rfl
      · simp only [valueList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [v]
        rfl
      · apply List.pairwise_append.mpr
        refine ⟨ordered, by simp, ?_⟩
        intro a member b singleton
        simp only [List.mem_singleton] at singleton
        subst b
        rw [same]
        exact bounded a member
      · intro p member
        rcases List.mem_append.mp member with old | last
        · exact (bounded p old).trans (by omega)
        · simp only [List.mem_singleton] at last
          subst p
          omega

theorem PairedPrefix.alignment {modes terminal matrix phase normal k fs vs}
    (trace : PairedPrefix modes terminal matrix phase normal k fs vs) :
    ∃ n, fs.length = 2*n ∧ vs.length = 2*n ∧ n ≤ k := by
  induction trace with
  | nil => exact ⟨0, rfl, rfl, Nat.zero_le _⟩
  | skip prior inside skipped ih => obtain ⟨n, f, v, bound⟩ := ih; exact ⟨n, f, v, by omega⟩
  | emit prior isNormal pair same ih =>
      obtain ⟨n, f, v, bound⟩ := ih
      exact ⟨n+1, by simp [f]; omega, by simp [v]; omega, by omega⟩

theorem raw_zero_members (b : ModeTrace.Amplitudes) (beta : Fin 3 → ℝ)
    (zero : RawZero b) (members : FrameValues.Members b beta) : ∀ j, beta j = 0 := by
  intro j
  have member := members j
  have lo := (zero j).1
  have hi := (zero j).2
  unfold FixedEnclosure.rawContains FixedEnclosure.dyadicValue at member
  rw [lo, hi] at member
  norm_num at member
  exact le_antisymm member.2 member.1

namespace Internal

abbrev State := Bool × Supports × Values × Usize
abbrev Reply := core.result.Result (Supports × Values) cartesian.stokes3.certificate.CertificateRefusal

def advance (normal : Bool) (fs : Supports) (vs : Values) (index : Usize) : Result (ControlFlow State Reply) := do
  let next ← index + 1#usize
  ok (.cont (normal, fs, vs, next))

def emit (m : PhaseFrequency.Modes) (b : ModeTrace.Amplitudes) (matrix : PhaseFrequency.Matrix)
    (phase : PhaseTurn.Phase) (fs : Supports) (vs : Values) (index : Usize) : Result (ControlFlow State Reply) := do
  let reply ← row.frame_mode m b matrix phase
  let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
  match flow with
  | .Continue payload =>
    let (l,v,c) := payload
    do
    let fs1 ← alloc.vec.Vec.push fs l
    let vs1 ← alloc.vec.Vec.push vs v
    let negative ← negateLabel l
    let fs2 ← alloc.vec.Vec.push fs1 negative
    let vs2 ← alloc.vec.Vec.push vs1 c
    advance true fs2 vs2 index
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Supports × Values) (core.convert.FromSame cartesian.stokes3.certificate.CertificateRefusal) residual
    ok (.done error)

theorem push_successful {T : Type} (input : alloc.vec.Vec T) (value : T) (out : alloc.vec.Vec T)
    (called : alloc.vec.Vec.push input value = ok out) : out.val = input.val ++ [value] := by
  unfold alloc.vec.Vec.push at called
  dsimp only at called
  split at called
  · cases called
    simp
  · cases called

theorem neg_successful (input out : I64) (called : -.input = ok out) : out.val = -input.val := by
  have meaning := IScalar.tryMk_eq .I64 (-input.val)
  change IScalar.tryMk .I64 (-input.val) = ok out at called
  rw [called] at meaning
  exact meaning.1

theorem negative_trace (xs ys : List I64) (initial final : NegClosure)
    (trace : Collections.Trace
      row.frame_catalogue_rows.closure.Insts.CoreOpsFunctionFnMutTupleI64I64.call_mut xs initial ys final) :
    ys.map IScalar.val = xs.map (fun x => -x.val) := by
  induction trace with
  | nil => rfl
  | @cons x xs initial next final y ys call tail ih =>
      unfold row.frame_catalogue_rows.closure.Insts.CoreOpsFunctionFnMutTupleI64I64.call_mut at call
      obtain ⟨negative, negCall, done⟩ := bind_successful _ _ _ call
      have same : (negative, initial) = (y, next) := Result.ok.inj done
      have first : negative = y := congrArg Prod.fst same
      have value : y.val = -x.val := first ▸ neg_successful x negative negCall
      simp only [List.map_cons, value, ih]

theorem negative_label_successful (input out : PhaseFrequency.Frequencies)
    (called : negateLabel input = ok out) :
    ∀ j : Fin 3, (Frequency.coordinate out j).val = -(Frequency.coordinate input j).val := by
  obtain ⟨final, trace⟩ := Collections.array_map_successful
    row.frame_catalogue_rows.closure.Insts.CoreOpsFunctionFnMutTupleI64I64 input () out called
  have values := negative_trace input.val out.val () final trace
  intro j
  have outBound : j.val < out.val.length := by rw [out.length_eq]; exact j.isLt
  have inputBound : j.val < input.val.length := by rw [input.length_eq]; exact j.isLt
  have atIndex := congrArg (fun xs : List Int => xs[j.val]?) values
  simp only [List.getElem?_map, List.getElem?_eq_getElem outBound, List.getElem?_eq_getElem inputBound, Option.map_some] at atIndex
  exact Option.some.inj atIndex

theorem read_mode (modes : Modes) (terminal : Terminal) (index : Usize) (inside : index.val < count modes terminal) :
    Slice.index_usize modes index = ok (modeAt modes terminal ⟨index.val, inside⟩) := by
  have bound : index.val < modes.length := inside.trans_le (Nat.min_le_left _ _)
  obtain ⟨out, called, same⟩ := spec_imp_exists (Slice.index_usize_spec modes index bound)
  exact called.trans (congrArg ok same)

theorem read_terminal (modes : Modes) (terminal : Terminal) (index : Usize) (inside : index.val < count modes terminal) :
    Slice.index_usize terminal index = ok (terminalAt modes terminal ⟨index.val, inside⟩) := by
  have bound : index.val < terminal.length := inside.trans_le (Nat.min_le_right _ _)
  obtain ⟨out, called, same⟩ := spec_imp_exists (Slice.index_usize_spec terminal index bound)
  exact called.trans (congrArg ok same)

theorem raw_zero_iff (b : ModeTrace.Amplitudes) : RawZero b ↔
    (Frequency.coordinate b 0).lo.mantissa = 0#i128 ∧ (Frequency.coordinate b 0).hi.mantissa = 0#i128 ∧
    (Frequency.coordinate b 1).lo.mantissa = 0#i128 ∧ (Frequency.coordinate b 1).hi.mantissa = 0#i128 ∧
    (Frequency.coordinate b 2).lo.mantissa = 0#i128 ∧ (Frequency.coordinate b 2).hi.mantissa = 0#i128 := by
  constructor
  · intro h
    exact ⟨IScalar.eq_of_val_eq (h 0).1, IScalar.eq_of_val_eq (h 0).2,
      IScalar.eq_of_val_eq (h 1).1, IScalar.eq_of_val_eq (h 1).2,
      IScalar.eq_of_val_eq (h 2).1, IScalar.eq_of_val_eq (h 2).2⟩
  · rintro ⟨a,b',c,d,e,f⟩ j
    fin_cases j
    · exact ⟨congrArg IScalar.val a, congrArg IScalar.val b'⟩
    · exact ⟨congrArg IScalar.val c, congrArg IScalar.val d⟩
    · exact ⟨congrArg IScalar.val e, congrArg IScalar.val f⟩

theorem body_inside (modes : Modes) (terminal : Terminal) (matrix : PhaseFrequency.Matrix)
    (phase : PhaseTurn.Phase) (limit index : Usize) (normal : Bool) (fs : Supports) (vs : Values)
    (limitValue : limit.val = count modes terminal) (inside : index.val < count modes terminal) :
    row.frame_catalogue_rows_loop.body modes terminal matrix phase limit normal fs vs index =
      if normal then
        if RawZero (terminalAt modes terminal ⟨index.val, inside⟩) then advance true fs vs index
        else emit (modeAt modes terminal ⟨index.val, inside⟩) (terminalAt modes terminal ⟨index.val, inside⟩) matrix phase fs vs index
      else advance false fs vs index := by
  have more : index < limit := by simpa only [UScalar.lt_equiv, limitValue] using inside
  unfold row.frame_catalogue_rows_loop.body
  rw [if_pos more]
  cases normal with
  | false => rfl
  | true =>
    simp only [reduceIte, read_mode modes terminal index inside,
      read_terminal modes terminal index inside, bind_tc_ok,
      PhaseFrequency.Internal.index_zero, PhaseFrequency.Internal.index_one, PhaseFrequency.Internal.index_two,
      cartesian.stokes3.certificate.dyadic.Enclosure.lower,
      cartesian.stokes3.certificate.dyadic.Enclosure.upper,
      cartesian.stokes3.certificate.dyadic.Dyadic.is_zero, decide_eq_true_eq]
    simp only [raw_zero_iff]
    simp only [← ite_and]
    rfl

theorem body_done (modes : Modes) (terminal : Terminal) (matrix : PhaseFrequency.Matrix)
    (phase : PhaseTurn.Phase) (limit index : Usize) (normal : Bool) (fs : Supports) (vs : Values)
    (exhausted : ¬ index < limit) :
    row.frame_catalogue_rows_loop.body modes terminal matrix phase limit normal fs vs index = ok (.done (.Ok (fs,vs))) := by
  simp only [row.frame_catalogue_rows_loop.body, if_neg exhausted]

theorem increment_returns (modes : Modes) (terminal : Terminal) (index : Usize)
    (inside : index.val < count modes terminal) : ∃ next,
    index + 1#usize = ok next ∧ next.val = index.val + 1 := by
  obtain ⟨next, called, value⟩ := spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize) (by
    have limit := Slice.length_ineq modes
    have before := inside.trans_le (Nat.min_le_left modes.val.length terminal.val.length)
    change index.val + 1 ≤ Usize.max
    omega))
  exact ⟨next, called, by simpa using value⟩

theorem body_progress (modes : Modes) (terminal : Terminal) (matrix : PhaseFrequency.Matrix)
    (phase : PhaseTurn.Phase) (limit index : Usize) (normal : Bool) (fs : Supports) (vs : Values)
    (limitValue : limit.val = count modes terminal) (inside : index.val < count modes terminal)
    (priorTrace : PairedPrefix modes terminal matrix phase normal index.val fs.val vs.val)
    (flow : ControlFlow State Reply)
    (called : row.frame_catalogue_rows_loop.body modes terminal matrix phase limit normal fs vs index = ok flow) :
    (∃ error, flow = .done (.Err error)) ∨ ∃ fs' vs' next,
      flow = .cont (normal,fs',vs',next) ∧ next.val = index.val+1 ∧
      PairedPrefix modes terminal matrix phase normal next.val fs'.val vs'.val := by
  obtain ⟨next, nextCall, nextValue⟩ := increment_returns modes terminal index inside
  rw [body_inside modes terminal matrix phase limit index normal fs vs limitValue inside] at called
  cases normal with
  | false =>
    change advance false fs vs index = ok flow at called
    rw [advance, nextCall, bind_tc_ok] at called
    exact Or.inr ⟨fs,vs,next,(Result.ok.inj called).symm,nextValue,
      by rw [nextValue]; exact .skip priorTrace inside (Or.inl rfl)⟩
  | true =>
    change (if RawZero (terminalAt modes terminal ⟨index.val,inside⟩) then advance true fs vs index else
      emit (modeAt modes terminal ⟨index.val,inside⟩) (terminalAt modes terminal ⟨index.val,inside⟩) matrix phase fs vs index) = ok flow at called
    by_cases zero : RawZero (terminalAt modes terminal ⟨index.val,inside⟩)
    · rw [if_pos zero, advance, nextCall, bind_tc_ok] at called
      exact Or.inr ⟨fs,vs,next,(Result.ok.inj called).symm,nextValue,
        by rw [nextValue]; exact .skip priorTrace inside (Or.inr zero)⟩
    · rw [if_neg zero] at called
      unfold emit at called
      obtain ⟨reply, modeCall, rest⟩ := bind_successful _ _ _ called
      cases reply with
      | Err error =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok] at rest
          exact Or.inl ⟨error,(Result.ok.inj rest).symm⟩
      | Ok payload =>
          rcases payload with ⟨l,v,c⟩
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
          obtain ⟨fs1, firstSupport, rest⟩ := bind_successful _ _ _ rest
          obtain ⟨vs1, firstValue, rest⟩ := bind_successful _ _ _ rest
          obtain ⟨negative, mapCall, rest⟩ := bind_successful _ _ _ rest
          obtain ⟨fs2, secondSupport, rest⟩ := bind_successful _ _ _ rest
          obtain ⟨vs2, secondValue, rest⟩ := bind_successful _ _ _ rest
          rw [advance, nextCall, bind_tc_ok] at rest
          let pair : Pair modes terminal matrix phase := ⟨⟨index.val,inside⟩,l,negative,v,c,zero,modeCall,mapCall,
            negative_label_successful l negative mapCall⟩
          have f1 := push_successful fs l fs1 firstSupport
          have v1 := push_successful vs v vs1 firstValue
          have f2 := push_successful fs1 negative fs2 secondSupport
          have v2 := push_successful vs1 c vs2 secondValue
          refine Or.inr ⟨fs2,vs2,next,(Result.ok.inj rest).symm,nextValue,?_⟩
          rw [nextValue,f2,v2,f1,v1,List.append_assoc,List.append_assoc]
          exact PairedPrefix.emit priorTrace rfl pair rfl

theorem loop_successful (modes : Modes) (terminal : Terminal) (matrix : PhaseFrequency.Matrix)
    (phase : PhaseTurn.Phase) (limit index : Usize) (normal : Bool) (fs : Supports) (vs : Values)
    (limitValue : limit.val = count modes terminal) (bounded : index.val ≤ count modes terminal)
    (priorTrace : PairedPrefix modes terminal matrix phase normal index.val fs.val vs.val)
    (outF : Supports) (outV : Values)
    (called : row.frame_catalogue_rows_loop modes terminal matrix phase normal fs vs limit index = ok (.Ok (outF,outV))) :
    PairedPrefix modes terminal matrix phase normal (count modes terminal) outF.val outV.val := by
  unfold row.frame_catalogue_rows_loop at called
  rw [loop] at called
  dsimp only at called
  cases bodyCall : row.frame_catalogue_rows_loop.body modes terminal matrix phase limit normal fs vs index with
  | fail error => simp only [bodyCall] at called; cases called
  | div => simp only [bodyCall] at called; cases called
  | ok flow =>
    rw [bodyCall] at called
    by_cases inside : index.val < count modes terminal
    · rcases body_progress modes terminal matrix phase limit index normal fs vs limitValue inside priorTrace flow bodyCall with stopped | continued
      · obtain ⟨error,same⟩ := stopped
        rw [same] at called
        cases called
      · obtain ⟨nextF,nextV,next,same,value,nextPrefix⟩ := continued
        rw [same] at called
        change row.frame_catalogue_rows_loop modes terminal matrix phase normal nextF nextV limit next = ok (.Ok (outF,outV)) at called
        exact loop_successful modes terminal matrix phase limit next normal nextF nextV limitValue (by omega)
          nextPrefix outF outV called
    · have last : index.val = count modes terminal := by omega
      have exhausted : ¬ index < limit := by simpa only [UScalar.lt_equiv,limitValue] using inside
      have same : flow = .done (.Ok (fs,vs)) := Result.ok.inj
        (bodyCall.symm.trans (body_done modes terminal matrix phase limit index normal fs vs exhausted))
      rw [same] at called
      have outputs : (fs,vs) = (outF,outV) := core.result.Result.Ok.inj (Result.ok.inj called)
      cases outputs
      simpa only [last] using priorTrace
termination_by count modes terminal - index.val

theorem count_returns (modes : Modes) (terminal : Terminal) : ∃ out,
    Aeneas.Std.core.cmp.Ord.min.trait_default Aeneas.Std.core.cmp.OrdUsize modes.len terminal.len = ok out ∧
      out.val = count modes terminal := by
  obtain ⟨out,called,value⟩ := spec_imp_exists
    (Aeneas.Std.core.cmp.Ord.min.trait_default_Usize.spec modes.len terminal.len)
  exact ⟨out,called,by simpa [count] using congrArg UScalar.val value⟩

theorem support_length {modes terminal matrix phase} (entries : List (Pair modes terminal matrix phase)) :
    (supportList entries).length = 2 * entries.length := by
  induction entries with
  | nil => rfl
  | cons p ps ih => simp only [supportList,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *; omega

theorem value_length {modes terminal matrix phase} (entries : List (Pair modes terminal matrix phase)) :
    (valueList entries).length = 2 * entries.length := by
  induction entries with
  | nil => rfl
  | cons p ps ih => simp only [valueList,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *; omega

theorem pair_index {modes terminal matrix phase} (entries : List (Pair modes terminal matrix phase))
    (j : Nat) (inside : j < entries.length) :
    (supportList entries)[2*j]? = some entries[j].lattice ∧
    (supportList entries)[2*j+1]? = some entries[j].negative ∧
    (valueList entries)[2*j]? = some entries[j].value ∧
    (valueList entries)[2*j+1]? = some entries[j].conjugate := by
  induction entries generalizing j with
  | nil => simp only [List.length_nil] at inside; omega
  | cons p ps ih =>
    cases j with
    | zero => simp [supportList,valueList]
    | succ j =>
      have bound : j < ps.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using inside
      exact ih j bound

end Internal

theorem PairedPrefix.indexed {modes terminal matrix phase normal k fs vs}
    (trace : PairedPrefix modes terminal matrix phase normal k fs vs)
    (j : Nat) (inside : j < fs.length / 2) :
    ∃ pair : Pair modes terminal matrix phase,
      fs[2*j]? = some pair.lattice ∧ fs[2*j+1]? = some pair.negative ∧
      vs[2*j]? = some pair.value ∧ vs[2*j+1]? = some pair.conjugate := by
  obtain ⟨entries,f,v,_,_⟩ := trace.pairs
  have length : fs.length = 2*entries.length := by rw [f,Internal.support_length]
  have bound : j < entries.length := by omega
  refine ⟨entries[j],?_⟩
  rw [f,v]
  exact Internal.pair_index entries j bound

theorem successful (modes : Modes) (terminal : Terminal) (matrix : PhaseFrequency.Matrix)
    (phase : PhaseTurn.Phase) (normal : Bool) (fs : Supports) (vs : Values)
    (called : row.frame_catalogue_rows modes terminal matrix phase normal = ok (.Ok (fs,vs))) :
    PairedPrefix modes terminal matrix phase normal (count modes terminal) fs.val vs.val := by
  obtain ⟨limit,limitCall,limitValue⟩ := Internal.count_returns modes terminal
  unfold row.frame_catalogue_rows at called
  dsimp only at called
  rw [limitCall,bind_tc_ok] at called
  exact Internal.loop_successful modes terminal matrix phase limit 0#usize normal _ _ limitValue (Nat.zero_le _) .nil fs vs called

end Navier.Stokes3FrameInitCapture.CatalogueRows

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.PairedPrefix.pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.PairedPrefix.pairs

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.PairedPrefix.alignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.PairedPrefix.alignment

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.raw_zero_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.raw_zero_members

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.push_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.push_successful

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.neg_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.neg_successful

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.negative_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.negative_trace

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.negative_label_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.negative_label_successful

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.read_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.read_mode

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.read_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.read_terminal

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.raw_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.raw_zero_iff

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.body_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.body_inside

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.body_done

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.increment_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.increment_returns

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.body_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.body_progress

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.loop_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.loop_successful

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.count_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.count_returns

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.support_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.support_length

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.value_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.value_length

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.pair_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.Internal.pair_index

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.PairedPrefix.indexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.PairedPrefix.indexed

/-- info: 'Navier.Stokes3FrameInitCapture.CatalogueRows.successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.CatalogueRows.successful
