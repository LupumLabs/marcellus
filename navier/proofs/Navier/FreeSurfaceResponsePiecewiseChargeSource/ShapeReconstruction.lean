import Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldResults
import Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps

/-! Exact mesh primitives and inherited prefix meanings for emitted shapes.
The final source evaluator must discharge every local prefix invariant from
its actual zero initialization and successor calls. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction

open WordMeaning ReconstructionInterface FieldCalls
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge
open Navier.FreeSurface.PiecewisePolynomial

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

def PrefixesMeaning (b : BlockData) (fractional : U32) (n : ℕ) (prefixes : kernel.Prefixes) : Prop :=
  ∀ t,timeRational prefixes.w t=shapeDenominator fractional*cumulative (increments (b.V t)) n ∧
    timeRational prefixes.integral_w t=shapeDenominator fractional*cumulative (increments (b.W t)) n ∧
    timeRational prefixes.zeta t=shapeDenominator fractional*cumulative (increments (b.Z t)) n

def TotalsMeaning (b : BlockData) (fractional : U32) (totals : kernel.Totals) : Prop :=
  ∀ t,timeRational totals.w_top t=shapeDenominator fractional*cumulative (increments (b.V t)) 9 ∧
    timeRational totals.integral_w t=shapeDenominator fractional*cumulative (increments (b.W t)) 9 ∧
    timeRational totals.integral_zeta t=shapeDenominator fractional*cumulative (increments (b.Z t)) 9

def ShapesMeaning (b : BlockData) (fractional : U32) (e : Fin 9) (shapes : kernel.ElementShapes) : Prop :=
  ∀ t,tensorPolynomial shapes.v t=Polynomial.C (shapeDenominator fractional)*(b.V t e) ∧
    tensorPolynomial shapes.w t=Polynomial.C (shapeDenominator fractional)*(b.W t e) ∧
    tensorPolynomial shapes.tail_w t=Polynomial.C (shapeDenominator fractional)*(tailPieces (b.W t) e) ∧
    tensorPolynomial shapes.zeta t=Polynomial.C (shapeDenominator fractional)*(b.Z t e) ∧
    tensorPolynomial shapes.tail_z t=Polynomial.C (shapeDenominator fractional)*(tailPieces (b.Z t) e) ∧
    tensorPolynomial shapes.b t=Polynomial.C (shapeDenominator fractional)*(b.rotation t e) ∧
    tensorPolynomial shapes.zb t=Polynomial.C (shapeDenominator fractional)*(b.ZB t e)

def zeroPrefixes : kernel.Prefixes :=
  { w := timeValueZero, integral_w := timeValueZero, zeta := timeValueZero }

theorem prefix_zero (b : BlockData) (fractional : U32) : PrefixesMeaning b fractional 0 zeroPrefixes := by
  intro t
  simp only [zeroPrefixes,row_zero_meaning ArithmeticFacts.verified,Navier.FreeSurface.PiecewisePolynomial.prefix_zero,mul_zero,and_self]

theorem prefix_row_zero (b : BlockData) (fractional : U32) (value : TimeValues)
    (actual : polynomial.row_zero=ok value) :
    PrefixesMeaning b fractional 0 { w := value, integral_w := value, zeta := value } := by
  rw [row_zero_call] at actual
  cases actual
  exact prefix_zero b fractional

theorem cumulative_full (f : Fin 9 → ℚ) (n : ℕ) (full : 9 ≤ n) : cumulative f n=∑ e,f e := by
  apply Finset.sum_congr rfl
  intro e _
  exact if_pos (by have := e.isLt; omega)

theorem polynomial_derivative_left_unique (p q : Polynomial ℚ)
    (derivative : p.derivative=q.derivative) (left : p.eval 0=q.eval 0) : p=q := by
  apply Polynomial.ext
  intro n
  cases n with
  | zero => simpa only [Polynomial.coeff_zero_eq_eval_zero] using left
  | succ n =>
    have coefficients := congrArg (fun r : Polynomial ℚ => r.coeff n) derivative
    simp only [Polynomial.coeff_derivative] at coefficients
    have nonzero : ((n : ℚ)+1)≠0 := by positivity
    exact mul_right_cancel₀ nonzero coefficients

theorem primitive_shape (ctx : Context) (value out : Raw) (element : Usize) (he : element.val < 9)
    (prefixValues : TimeValues) (next : Context) (p : Fin 3 → Pieces) (C : ℚ)
    (input : ∀ t,tensorPolynomial value t=Polynomial.C C*(p t ⟨element.val,he⟩))
    (prefixMeaning : ∀ t,timeRational prefixValues t=C*cumulative (increments (p t)) element.val)
    (actual : polynomial.primitive ctx value element prefixValues=ok (.Ok out,next)) :
    ∀ t,tensorPolynomial out t=Polynomial.C C*(forwardPieces (p t) ⟨element.val,he⟩) := by
  intro t
  obtain ⟨_,derivative,left⟩ := PolynomialOps.Verified.primitive_t9 ctx value out element he prefixValues next actual t
  apply polynomial_derivative_left_unique
  · rw [derivative,input t]
    simp only [Polynomial.derivative_C_mul,forwardPieces,primitive_derivative]
    ring
  · rw [left,prefixMeaning t]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,forwardPieces,primitive_left]

theorem primitive_top_step (ctx : Context) (value out : Raw) (element : Usize) (he : element.val < 9)
    (prefixValues topValues : TimeValues) (middle next : Context) (p : Fin 3 → Pieces) (C : ℚ)
    (input : ∀ t,tensorPolynomial value t=Polynomial.C C*(p t ⟨element.val,he⟩))
    (prefixMeaning : ∀ t,timeRational prefixValues t=C*cumulative (increments (p t)) element.val)
    (actual : polynomial.primitive ctx value element prefixValues=ok (.Ok out,middle))
    (topCall : polynomial.top middle out=ok (.Ok topValues,next)) :
    ∀ t,timeRational topValues t=C*cumulative (increments (p t)) (element.val+1) := by
  have shapes := primitive_shape ctx value out element he prefixValues middle p C input prefixMeaning actual
  have topMeaning := PolynomialOps.Verified.top middle out topValues next topCall
  intro t
  rw [topMeaning t,shapes t]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,forwardPieces,primitive_right]
  rw [Navier.FreeSurface.PiecewisePolynomial.prefix_step (increments (p t)) ⟨element.val,he⟩]
  rfl

theorem tail_shape (ctx : Context) (value out : Raw) (totals : TimeValues) (next : Context)
    (p : Fin 3 → Pieces) (C : ℚ) (e : Fin 9)
    (input : ∀ t,tensorPolynomial value t=Polynomial.C C*(forwardPieces (p t) e))
    (total : ∀ t,timeRational totals t=C*cumulative (increments (p t)) 9)
    (actual : polynomial.tail ctx value totals=ok (.Ok out,next)) :
    ∀ t,tensorPolynomial out t=Polynomial.C C*(tailPieces (p t) e) := by
  have meaning := PolynomialOps.Verified.tail ctx value out totals next actual
  intro t
  rw [meaning t,input t,total t,cumulative_full _ 9 (by decide)]
  simp only [tailPieces,constants,Pi.sub_apply,map_mul,mul_sub]


theorem field_block (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase element : Usize) (hm : mode.val < 3) (hp : phase.val < 2) (he : element.val < 9)
    (fractional : U32) (hF : fractional.val ≤ 256) (transverse correction : Bool) (out : Raw) (next : Context)
    (actual : polynomial.field ctx packet dual (ShapeCalls.selection mode phase element transverse correction) fractional=
      ok (.Ok out,next)) :
    ∀ t,tensorPolynomial out t=Polynomial.C (shapeDenominator fractional)*
      ((if correction then if transverse then ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩).ZB
        else ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩).Z
      else if transverse then ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩).rotation
        else ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩).V) t ⟨element.val,he⟩) := by
  intro t
  have result := FieldResults.field_successful ctx out packet dual
    (ShapeCalls.selection mode phase element transverse correction) hm hp he fractional hF next actual t
  cases transverse <;> cases correction <;> exact result

theorem reconstruct_element_step (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (position : kernel.ElementPosition) (hm : position.mode.val < 3) (hp : position.phase.val < 2)
    (he : position.element.val < 9) (hF : position.fractional.val ≤ 256)
    (totals : kernel.Totals) (prefixes : kernel.Prefixes) (shapes : kernel.ElementShapes)
    (next : Context) (after : kernel.Prefixes)
    (totalsMeaning : TotalsMeaning ((OriginalWords.cellData packet dual).block ⟨position.mode.val,hm⟩ ⟨position.phase.val,hp⟩)
      position.fractional totals)
    (prefixMeaning : PrefixesMeaning ((OriginalWords.cellData packet dual).block ⟨position.mode.val,hm⟩ ⟨position.phase.val,hp⟩)
      position.fractional position.element.val prefixes)
    (actual : kernel.reconstruct_element ctx packet dual position totals prefixes=ok (.Ok shapes,next,after)) :
    ShapesMeaning ((OriginalWords.cellData packet dual).block ⟨position.mode.val,hm⟩ ⟨position.phase.val,hp⟩)
      position.fractional ⟨position.element.val,he⟩ shapes ∧
    PrefixesMeaning ((OriginalWords.cellData packet dual).block ⟨position.mode.val,hm⟩ ⟨position.phase.val,hp⟩)
      position.fractional (position.element.val+1) after := by
  obtain ⟨calls⟩ := ShapeCalls.reconstruct_element_calls ctx packet dual position totals prefixes shapes next after actual
  let block := (OriginalWords.cellData packet dual).block ⟨position.mode.val,hm⟩ ⟨position.phase.val,hp⟩
  let C := shapeDenominator position.fractional
  have v := field_block _ packet dual _ _ _ hm hp he _ hF false false _ _ calls.fieldV
  have w := primitive_shape _ _ _ _ he _ _ block.V C v (fun t => (prefixMeaning t).1) calls.primitiveV
  have wtop := primitive_top_step _ _ _ _ he _ _ _ _ block.V C v (fun t => (prefixMeaning t).1)
    calls.primitiveV calls.topW
  have iw := primitive_shape _ _ _ _ he _ _ block.W C w (fun t => (prefixMeaning t).2.1) calls.primitiveW
  have iwtop := primitive_top_step _ _ _ _ he _ _ _ _ block.W C w (fun t => (prefixMeaning t).2.1)
    calls.primitiveW calls.topIW
  have tailw := tail_shape _ _ _ _ _ block.W C ⟨position.element.val,he⟩ iw
    (fun t => (totalsMeaning t).2.1) calls.tailW
  have z := field_block _ packet dual _ _ _ hm hp he _ hF false true _ _ calls.fieldZ
  have iz := primitive_shape _ _ _ _ he _ _ block.Z C z (fun t => (prefixMeaning t).2.2) calls.primitiveZ
  have ztop := primitive_top_step _ _ _ _ he _ _ _ _ block.Z C z (fun t => (prefixMeaning t).2.2)
    calls.primitiveZ calls.topIZ
  have tailz := tail_shape _ _ _ _ _ block.Z C ⟨position.element.val,he⟩ iz
    (fun t => (totalsMeaning t).2.2) calls.tailZ
  have b := field_block _ packet dual _ _ _ hm hp he _ hF true false _ _ calls.fieldB
  have zb := field_block _ packet dual _ _ _ hm hp he _ hF true true _ _ calls.fieldZB
  exact ⟨fun t => ⟨v t,w t,tailw t,z t,tailz t,b t,zb t⟩,
    fun t => ⟨wtop t,iwtop t,ztop t⟩⟩


theorem totals_prefix_step (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (hm : mode.val < 3) (hp : phase.val < 2) (fractional : U32) (hF : fractional.val ≤ 256)
    (wp integralW integralZ : TimeValues) (e : Usize) (next : Context) (nextWP nextIW nextIZ : TimeValues) (advanced : Usize)
    (prefixMeaning : PrefixesMeaning ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩)
      fractional e.val { w := wp,integral_w := integralW,zeta := integralZ })
    (actual : kernel.totals_loop.body packet dual mode phase fractional ctx wp integralW integralZ e=
      ok (.cont (next,nextWP,nextIW,nextIZ,advanced))) :
    e.val < 9 ∧ advanced.val=e.val+1 ∧
    PrefixesMeaning ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩)
      fractional advanced.val { w := nextWP,integral_w := nextIW,zeta := nextIZ } := by
  obtain ⟨calls⟩ := ShapeCalls.totals_body_calls ctx packet dual mode phase fractional wp integralW integralZ e _ actual
  have advanceLaw := UScalar.add_equiv e 1#usize
  rw [calls.advance] at advanceLaw
  have advancedValue : advanced.val=e.val+1 := by simpa using advanceLaw.2.1
  let block := (OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩
  let C := shapeDenominator fractional
  have v := field_block _ packet dual _ _ _ hm hp calls.inside _ hF false false _ _ calls.fieldV
  have w := primitive_shape _ _ _ _ calls.inside _ _ block.V C v (fun t => (prefixMeaning t).1) calls.primitiveV
  have wtop := primitive_top_step _ _ _ _ calls.inside _ _ _ _ block.V C v (fun t => (prefixMeaning t).1)
    calls.primitiveV calls.topW
  have iwtop := primitive_top_step _ _ _ _ calls.inside _ _ _ _ block.W C w (fun t => (prefixMeaning t).2.1)
    calls.primitiveW calls.topIW
  have z := field_block _ packet dual _ _ _ hm hp calls.inside _ hF false true _ _ calls.fieldZ
  have ztop := primitive_top_step _ _ _ _ calls.inside _ _ _ _ block.Z C z (fun t => (prefixMeaning t).2.2)
    calls.primitiveZ calls.topIZ
  refine ⟨calls.inside,advancedValue,?_⟩
  rw [advancedValue]
  exact fun t => ⟨wtop t,iwtop t,ztop t⟩

theorem totals_loop_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (hm : mode.val < 3) (hp : phase.val < 2) (fractional : U32) (hF : fractional.val ≤ 256)
    (wp integralW integralZ : TimeValues) (e : Usize) (he : e.val ≤ 9) (output : kernel.Totals) (next : Context)
    (prefixMeaning : PrefixesMeaning ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩)
      fractional e.val { w := wp,integral_w := integralW,zeta := integralZ })
    (actual : kernel.totals_loop ctx packet dual mode phase fractional wp integralW integralZ e=ok (.Ok output,next)) :
    TotalsMeaning ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩) fractional output := by
  let block := (OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩
  let inv := fun state : ShapeCalls.TotalsState => state.2.2.2.2.val ≤ 9 ∧
    PrefixesMeaning block fractional state.2.2.2.2.val
      { w := state.2.1,integral_w := state.2.2.1,zeta := state.2.2.2.1 }
  let post := fun result : ShapeCalls.TotalsResult => ∀ output next,result=(.Ok output,next) →
    TotalsMeaning block fractional output
  have checked : post (.Ok output,next) := LoopFacts.successful
    (fun (context,wp,iw,iz,index) => kernel.totals_loop.body packet dual mode phase fractional context wp iw iz index)
    inv (fun state => 9-state.2.2.2.2.val) post
    (by
      rintro ⟨context,wp,iw,iz,index⟩ ⟨context1,wp1,iw1,iz1,index1⟩ ⟨upper,meaning⟩ called
      have ⟨inside,advanced,meaning1⟩ := totals_prefix_step context packet dual mode phase hm hp fractional hF
        wp iw iz index context1 wp1 iw1 iz1 index1 meaning called
      refine ⟨⟨?_,meaning1⟩,?_⟩
      · change index1.val ≤ 9
        omega
      · change 9-index1.val < 9-index.val
        omega)
    (by
      rintro ⟨context,wp,iw,iz,index⟩ result ⟨upper,meaning⟩ called output after success
      have finished := ShapeCalls.totals_body_calls context packet dual mode phase fractional wp iw iz index (.done result) called
      obtain ⟨lower,same⟩ := finished output after success
      change index.val ≤ 9 at upper
      have indexValue : index.val=9 := by omega
      subst output
      intro t
      have equations := meaning t
      simpa only [indexValue] using equations)
    (ctx,wp,integralW,integralZ,e) ⟨he,prefixMeaning⟩ (.Ok output,next) actual
  exact checked output next rfl

theorem totals_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (hm : mode.val < 3) (hp : phase.val < 2) (fractional : U32) (hF : fractional.val ≤ 256)
    (output : kernel.Totals) (next : Context)
    (actual : kernel.totals ctx packet dual mode phase fractional=ok (.Ok output,next)) :
    TotalsMeaning ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩) fractional output := by
  unfold kernel.totals at actual
  rw [row_zero_call,bind_tc_ok] at actual
  exact totals_loop_successful ctx packet dual mode phase hm hp fractional hF _ _ _ 0#usize (by decide)
    output next (prefix_zero _ _) actual


theorem totals_spatial_meanings (b : BlockData) (fractional : U32) (totals : kernel.Totals)
    (meaning : TotalsMeaning b fractional totals) (t : Fin 3) :
    timeRational totals.w_top t=shapeDenominator fractional*(b.W t ⟨8,by decide⟩).eval 1 ∧
    timeRational totals.integral_w t=shapeDenominator fractional*∑ e,increments (b.W t) e ∧
    timeRational totals.integral_zeta t=shapeDenominator fractional*∑ e,increments (b.Z t) e := by
  refine ⟨?_,?_,?_⟩
  · rw [(meaning t).1,BlockData.W,forwardPieces,primitive_right,
      Navier.FreeSurface.PiecewisePolynomial.prefix_step (increments (b.V t)) ⟨8,by decide⟩]
    rfl
  · rw [(meaning t).2.1,cumulative_full _ 9 (by decide)]
  · rw [(meaning t).2.2,cumulative_full _ 9 (by decide)]

/-- A prefix trace contains only actual zero and successful reconstruction
calls. It supplies no polynomial or physical identity as an assumption. -/
inductive PrefixTrace (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (fractional : U32) (totals : kernel.Totals) : ℕ → kernel.Prefixes → Prop
  | zero (value : TimeValues) (actual : polynomial.row_zero=ok value) :
    PrefixTrace packet dual mode phase fractional totals 0 { w := value,integral_w := value,zeta := value }
  | step (ctx : Context) (element : Usize) (inside : element.val < 9)
      (before : kernel.Prefixes) (shapes : kernel.ElementShapes) (next : Context) (after : kernel.Prefixes)
      (prior : PrefixTrace packet dual mode phase fractional totals element.val before)
      (actual : kernel.reconstruct_element ctx packet dual { mode,phase,fractional,element } totals before=
        ok (.Ok shapes,next,after)) :
    PrefixTrace packet dual mode phase fractional totals (element.val+1) after

theorem prefix_trace_meaning (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (hm : mode.val < 3) (hp : phase.val < 2) (fractional : U32) (hF : fractional.val ≤ 256)
    (totals : kernel.Totals)
    (totalsMeaning : TotalsMeaning ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩) fractional totals)
    (n : ℕ) (prefixes : kernel.Prefixes) (trace : PrefixTrace packet dual mode phase fractional totals n prefixes) :
    PrefixesMeaning ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩) fractional n prefixes := by
  induction trace with
  | zero value actual => exact prefix_row_zero _ fractional value actual
  | step ctx element inside before shapes next after prior actual meaning =>
    exact (reconstruct_element_step ctx packet dual { mode,phase,fractional,element } hm hp inside hF
      totals before shapes next after totalsMeaning meaning actual).2

theorem reconstruct_element_successful (totalsContext ctx : Context)
    (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (position : kernel.ElementPosition) (hm : position.mode.val < 3) (hp : position.phase.val < 2)
    (he : position.element.val < 9) (hF : position.fractional.val ≤ 256)
    (totals : kernel.Totals) (afterTotals : Context) (prefixes : kernel.Prefixes)
    (shapes : kernel.ElementShapes) (next : Context) (after : kernel.Prefixes)
    (actualTotals : kernel.totals totalsContext packet dual position.mode position.phase position.fractional=
      ok (.Ok totals,afterTotals))
    (trace : PrefixTrace packet dual position.mode position.phase position.fractional totals position.element.val prefixes)
    (actual : kernel.reconstruct_element ctx packet dual position totals prefixes=ok (.Ok shapes,next,after)) :
    ShapesMeaning ((OriginalWords.cellData packet dual).block ⟨position.mode.val,hm⟩ ⟨position.phase.val,hp⟩)
      position.fractional ⟨position.element.val,he⟩ shapes ∧
    PrefixesMeaning ((OriginalWords.cellData packet dual).block ⟨position.mode.val,hm⟩ ⟨position.phase.val,hp⟩)
      position.fractional (position.element.val+1) after := by
  have totalsMeaning := totals_successful totalsContext packet dual position.mode position.phase hm hp
    position.fractional hF totals afterTotals actualTotals
  have prefixMeaning := prefix_trace_meaning packet dual position.mode position.phase hm hp position.fractional hF
    totals totalsMeaning position.element.val prefixes trace
  exact reconstruct_element_step ctx packet dual position hm hp he hF totals prefixes shapes next after
    totalsMeaning prefixMeaning actual

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction.prefix_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction.prefix_zero

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction.totals_prefix_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction.totals_prefix_step

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction.totals_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction.totals_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction.reconstruct_element_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction.reconstruct_element_step

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction.prefix_trace_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction.prefix_trace_meaning

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction.reconstruct_element_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeReconstruction.reconstruct_element_successful
