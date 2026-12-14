import Navier.Stokes3ReferenceTableCapture.Funs
import Navier.Stokes3ViscosityProducerCapture.Successful
import Mathlib.Tactic

/-! Actual component and nested row calls retain the original ragged table. -/

open Aeneas Aeneas.Std Result WP ControlFlow
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate
open Navier.Stokes3ViscosityProducerCapture (Rational bind_successful)

namespace Navier.Stokes3ReferenceTableCapture.Traversal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Input := Array Rational 3#usize
abbrev Output := Array dyadic.Enclosure 3#usize
abbrev Row := alloc.vec.Vec Input
abbrev OutputRow := alloc.vec.Vec Output
abbrev Table := alloc.vec.Vec Row
abbrev OutputTable := alloc.vec.Vec OutputRow

def coordinate {T : Type} (row : Array T 3#usize) (i : Fin 3) : T :=
  row.val[i.val]'(by rw [row.length_eq]; exact i.isLt)

def VectorCalls (input : Input) (out : Output) : Prop := ∀ i : Fin 3,
  dyadic.Enclosure.from_rational (coordinate input i)=ok (.Ok (coordinate out i))

def RowCalls (input : List Input) (out : List Output) : Prop := List.Forall₂ VectorCalls input out

def TableCalls (input : List Row) (out : List OutputRow) : Prop :=
  List.Forall₂ (fun r s => reference.enclose_row (alloc.vec.Vec.deref r)=ok (.Ok s) ∧ RowCalls r.val s.val) input out

namespace Internal

theorem read {T : Type} (row : Array T 3#usize) (index : Usize) (inside : index.val<3) :
    Array.index_usize row index=ok (coordinate row ⟨index.val,inside⟩) := by
  obtain ⟨out,called,value⟩ := spec_imp_exists (Array.index_usize_spec row index (by simpa using inside))
  exact called.trans (congrArg ok value)

theorem read_zero {T : Type} (row : Array T 3#usize) : Array.index_usize row 0#usize=ok (coordinate row 0) := read row _ (by decide)
theorem read_one {T : Type} (row : Array T 3#usize) : Array.index_usize row 1#usize=ok (coordinate row 1) := read row _ (by decide)
theorem read_two {T : Type} (row : Array T 3#usize) : Array.index_usize row 2#usize=ok (coordinate row 2) := read row _ (by decide)

theorem push_successful {T : Type} (input : alloc.vec.Vec T) (value : T) (out : alloc.vec.Vec T)
    (called : alloc.vec.Vec.push input value=ok out) : out.val=input.val++[value] := by
  unfold alloc.vec.Vec.push at called
  dsimp only at called
  split at called
  · cases called
    simp
  · cases called

theorem next_before {T : Type} (iter : core.slice.iter.Iter T) (inside : iter.i < iter.slice.val.length) :
    core.slice.iter.IteratorSliceIter.next iter=
      ok (some (iter.slice.val[iter.i]'inside),{iter with i:=iter.i+1}) := by
  unfold core.slice.iter.IteratorSliceIter.next
  have guard : iter.i < iter.slice.len.val := by simpa [Slice.len] using inside
  simp only [dif_pos guard]
  rfl

theorem next_done {T : Type} (iter : core.slice.iter.Iter T) (outside : ¬ (iter.i < iter.slice.val.length)) :
    core.slice.iter.IteratorSliceIter.next iter=ok (none,iter) := by
  unfold core.slice.iter.IteratorSliceIter.next
  have guard : ¬ (iter.i < iter.slice.len.val) := by simpa [Slice.len] using outside
  simp only [dif_neg guard]

def vector_step (z : Input) (iter1 : core.slice.iter.Iter Input) (out : OutputRow) :
    Result (ControlFlow (core.slice.iter.Iter Input × OutputRow)
      (core.result.Result OutputRow CertificateRefusal)) := do
    let cr ← Array.index_usize z 0#usize
    let r ← cartesian.stokes3.certificate.dyadic.Enclosure.from_rational cr
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let cr1 ← Array.index_usize z 1#usize
      let r1 ← cartesian.stokes3.certificate.dyadic.Enclosure.from_rational cr1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let cr2 ← Array.index_usize z 2#usize
        let r2 ←
          cartesian.stokes3.certificate.dyadic.Enclosure.from_rational cr2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let out1 ←
            alloc.vec.Vec.push out (Array.make 3#usize [ val, val1, val2 ] :
              Array cartesian.stokes3.certificate.dyadic.Enclosure 3#usize)
          ok (cont (iter1, out1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec (Array
              cartesian.stokes3.certificate.dyadic.Enclosure 3#usize))
              (core.convert.FromSame
              cartesian.stokes3.certificate.CertificateRefusal) residual
          ok (done r3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (Array
            cartesian.stokes3.certificate.dyadic.Enclosure 3#usize))
            (core.convert.FromSame
            cartesian.stokes3.certificate.CertificateRefusal) residual
        ok (done r2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Array cartesian.stokes3.certificate.dyadic.Enclosure
          3#usize)) (core.convert.FromSame
          cartesian.stokes3.certificate.CertificateRefusal) residual
      ok (done r1)

theorem body_inside (iter : core.slice.iter.Iter Input) (accumulated : OutputRow)
    (inside : iter.i < iter.slice.val.length) :
    reference.enclose_row_loop.body iter accumulated=
      vector_step (iter.slice.val[iter.i]'inside) {iter with i:=iter.i+1} accumulated := by
  unfold reference.enclose_row_loop.body
  rw [next_before iter inside,bind_tc_ok]
  rfl

theorem vector_successful (z : Input) (iter : core.slice.iter.Iter Input) (accumulated : OutputRow)
    (flow : ControlFlow (core.slice.iter.Iter Input × OutputRow) (core.result.Result OutputRow CertificateRefusal))
    (called : vector_step z iter accumulated=ok flow) :
    (∃ error,flow=.done (.Err error)) ∨ ∃ vector next,
      VectorCalls z vector ∧ next.val=accumulated.val++[vector] ∧ flow=.cont (iter,next) := by
  unfold vector_step at called
  rw [read_zero,bind_tc_ok] at called
  obtain ⟨first,firstCall,called⟩ := bind_successful _ _ _ called
  cases first with
  | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
      exact .inl ⟨error,(Result.ok.inj called).symm⟩
  | Ok lower =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at called
    rw [read_one,bind_tc_ok] at called
    obtain ⟨second,secondCall,called⟩ := bind_successful _ _ _ called
    cases second with
    | Err error =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
        exact .inl ⟨error,(Result.ok.inj called).symm⟩
    | Ok middle =>
      simp only [bind_tc_ok] at called
      rw [read_two,bind_tc_ok] at called
      obtain ⟨third,thirdCall,called⟩ := bind_successful _ _ _ called
      cases third with
      | Err error =>
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
          exact .inl ⟨error,(Result.ok.inj called).symm⟩
      | Ok upper =>
        simp only [bind_tc_ok] at called
        obtain ⟨next,pushCall,called⟩ := bind_successful _ _ _ called
        let vector : Output := Array.make 3#usize [lower,middle,upper]
        have values : VectorCalls z vector := by
          intro j
          fin_cases j
          · exact firstCall
          · exact secondCall
          · simpa [coordinate,vector,Array.make] using thirdCall
        exact .inr ⟨vector,next,values,push_successful accumulated vector next pushCall,(Result.ok.inj called).symm⟩

theorem row_loop (iter : core.slice.iter.Iter Input) (accumulated out : OutputRow)
    (called : reference.enclose_row_loop iter accumulated=ok (.Ok out)) : ∃ suffix,
    RowCalls (iter.slice.val.drop iter.i) suffix ∧ out.val=accumulated.val++suffix := by
  unfold reference.enclose_row_loop at called
  rw [loop] at called
  dsimp only at called
  cases actual : reference.enclose_row_loop.body iter accumulated with
  | fail error => simp only [actual] at called; cases called
  | div => simp only [actual] at called; cases called
  | ok flow =>
    rw [actual] at called
    by_cases inside : iter.i < iter.slice.val.length
    · rw [body_inside iter accumulated inside] at actual
      rcases vector_successful _ _ _ flow actual with stopped | continued
      · obtain ⟨error,same⟩ := stopped
        rw [same] at called
        cases called
      · obtain ⟨vector,next,values,appended,same⟩ := continued
        rw [same] at called
        change reference.enclose_row_loop {iter with i:=iter.i+1} next=ok (.Ok out) at called
        obtain ⟨suffix,trace,contents⟩ := row_loop {iter with i:=iter.i+1} next out called
        refine ⟨vector::suffix,?_,?_⟩
        · rw [List.drop_eq_getElem_cons inside]
          exact .cons values trace
        · rw [contents,appended,List.append_assoc]
          rfl
    · have ended : reference.enclose_row_loop.body iter accumulated=ok (.done (.Ok accumulated)) := by
        unfold reference.enclose_row_loop.body
        rw [next_done iter inside,bind_tc_ok]
        rfl
      have same : flow=.done (.Ok accumulated) := (Result.ok.inj (actual.symm.trans ended))
      rw [same] at called
      have outputs : accumulated=out := core.result.Result.Ok.inj (Result.ok.inj called)
      subst out
      refine ⟨[],?_,by simp⟩
      rw [List.drop_eq_nil_of_le (by omega)]
      exact .nil
termination_by iter.slice.val.length-iter.i

end Internal

theorem row_successful (input : Slice Input) (out : OutputRow)
    (called : reference.enclose_row input=ok (.Ok out)) : RowCalls input.val out.val := by
  change reference.enclose_row_loop ⟨input,0⟩ (alloc.vec.Vec.new _)=ok (.Ok out) at called
  obtain ⟨suffix,trace,contents⟩ := Internal.row_loop ⟨input,0⟩ (alloc.vec.Vec.new _) out called
  simpa only [List.drop_zero,alloc.vec.Vec.new,List.nil_append] using contents ▸ trace

namespace Internal

def table_step (row : Row) (iter1 : core.slice.iter.Iter Row) (out : OutputTable) :
    Result (ControlFlow (core.slice.iter.Iter Row × OutputTable)
      (core.result.Result OutputTable CertificateRefusal)) := do
  let r ← reference.enclose_row (alloc.vec.Vec.deref row)
  let flow ← core.result.Result.Insts.CoreOpsTry.branch r
  match flow with
  | .Continue converted =>
      let next ← alloc.vec.Vec.push out converted
      ok (.cont (iter1,next))
  | .Break residual =>
      let r ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        OutputTable (core.convert.FromSame CertificateRefusal) residual
      ok (.done r)

theorem table_body_inside (iter : core.slice.iter.Iter Row) (accumulated : OutputTable)
    (inside : iter.i < iter.slice.val.length) :
    reference.enclose_loop.body iter accumulated=
      table_step (iter.slice.val[iter.i]'inside) {iter with i:=iter.i+1} accumulated := by
  unfold reference.enclose_loop.body
  rw [next_before iter inside,bind_tc_ok]
  rfl

theorem table_step_successful (row : Row) (iter : core.slice.iter.Iter Row) (accumulated : OutputTable)
    (flow : ControlFlow (core.slice.iter.Iter Row × OutputTable) (core.result.Result OutputTable CertificateRefusal))
    (called : table_step row iter accumulated=ok flow) :
    (∃ error,flow=.done (.Err error)) ∨ ∃ converted next,
      reference.enclose_row (alloc.vec.Vec.deref row)=ok (.Ok converted) ∧
      RowCalls row.val converted.val ∧ next.val=accumulated.val++[converted] ∧ flow=.cont (iter,next) := by
  unfold table_step at called
  obtain ⟨reply,rowCall,called⟩ := bind_successful _ _ _ called
  cases reply with
  | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at called
      exact .inl ⟨error,(Result.ok.inj called).symm⟩
  | Ok converted =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at called
      obtain ⟨next,pushCall,called⟩ := bind_successful _ _ _ called
      exact .inr ⟨converted,next,rowCall,row_successful _ _ rowCall,
        push_successful accumulated converted next pushCall,(Result.ok.inj called).symm⟩

theorem table_loop (iter : core.slice.iter.Iter Row) (accumulated out : OutputTable)
    (called : reference.enclose_loop iter accumulated=ok (.Ok out)) : ∃ suffix,
    TableCalls (iter.slice.val.drop iter.i) suffix ∧ out.val=accumulated.val++suffix := by
  unfold reference.enclose_loop at called
  rw [loop] at called
  dsimp only at called
  cases actual : reference.enclose_loop.body iter accumulated with
  | fail error => simp only [actual] at called; cases called
  | div => simp only [actual] at called; cases called
  | ok flow =>
    rw [actual] at called
    by_cases inside : iter.i < iter.slice.val.length
    · rw [table_body_inside iter accumulated inside] at actual
      rcases table_step_successful _ _ _ flow actual with stopped | continued
      · obtain ⟨error,same⟩ := stopped
        rw [same] at called
        cases called
      · obtain ⟨converted,next,rowCall,rowTrace,appended,same⟩ := continued
        rw [same] at called
        change reference.enclose_loop {iter with i:=iter.i+1} next=ok (.Ok out) at called
        obtain ⟨suffix,trace,contents⟩ := table_loop {iter with i:=iter.i+1} next out called
        refine ⟨converted::suffix,?_,?_⟩
        · rw [List.drop_eq_getElem_cons inside]
          exact .cons ⟨rowCall,rowTrace⟩ trace
        · rw [contents,appended,List.append_assoc]
          rfl
    · have ended : reference.enclose_loop.body iter accumulated=ok (.done (.Ok accumulated)) := by
        unfold reference.enclose_loop.body
        rw [next_done iter inside,bind_tc_ok]
        rfl
      have same : flow=.done (.Ok accumulated) := (Result.ok.inj (actual.symm.trans ended))
      rw [same] at called
      have outputs : accumulated=out := core.result.Result.Ok.inj (Result.ok.inj called)
      subst out
      refine ⟨[],?_,by simp⟩
      rw [List.drop_eq_nil_of_le (by omega)]
      exact .nil
termination_by iter.slice.val.length-iter.i

end Internal

theorem table_successful (input : Slice Row) (out : OutputTable)
    (called : reference.enclose input=ok (.Ok out)) : TableCalls input.val out.val := by
  change reference.enclose_loop ⟨input,0⟩ (alloc.vec.Vec.new _)=ok (.Ok out) at called
  obtain ⟨suffix,trace,contents⟩ := Internal.table_loop ⟨input,0⟩ (alloc.vec.Vec.new _) out called
  simpa only [List.drop_zero,alloc.vec.Vec.new,List.nil_append] using contents ▸ trace

theorem row_length (input : Slice Input) (out : OutputRow)
    (called : reference.enclose_row input=ok (.Ok out)) : out.val.length=input.val.length :=
  (row_successful input out called).length_eq.symm

private theorem shape_of_trace {input : List Row} {out : List OutputRow}
    (trace : TableCalls input out) : out.map (fun row => row.val.length)=input.map (fun row => row.val.length) := by
  induction trace with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons]
      rw [head.2.length_eq,ih]

theorem table_shape (input : Slice Row) (out : OutputTable)
    (called : reference.enclose input=ok (.Ok out)) :
    out.val.map (fun row => row.val.length)=input.val.map (fun row => row.val.length) :=
  shape_of_trace (table_successful input out called)

theorem row_indexed (input : Slice Input) (out : OutputRow)
    (called : reference.enclose_row input=ok (.Ok out)) (index : Nat) (inside : index < input.val.length) :
    VectorCalls (input.val[index]'inside) (out.val[index]'(by rw [row_length input out called];exact inside)) :=
  (row_successful input out called).get inside _

theorem table_indexed (input : Slice Row) (out : OutputTable)
    (called : reference.enclose input=ok (.Ok out)) (index : Nat) (inside : index < input.val.length) :
    ∃ row, out.val[index]?=some row ∧
      reference.enclose_row (alloc.vec.Vec.deref (input.val[index]'inside))=ok (.Ok row) ∧
      RowCalls (input.val[index]'inside).val row.val := by
  have trace := table_successful input out called
  have bound : index < out.val.length := by rw [←trace.length_eq] ;exact inside
  refine ⟨out.val[index]'bound,by simp,?_⟩
  exact trace.get inside bound

end Navier.Stokes3ReferenceTableCapture.Traversal
