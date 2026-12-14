import Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls

/-! Physical meanings of original height and endpoint-load words. The affine
time coordinate is theta; the spatial polynomial uses each element's local
coordinate to represent global depth r. No duration is inferred from a clock. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction

open WordMeaning ReconstructionInterface LoadCalls
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def rawS (cell : CellData) (mode : Fin 3) (phase : Fin 2) (side : Fin 2) : ℚ :=
  (if phase=0 then -1 else 1)*
    ((waveX mode : ℚ)*cell.endpointLoad side mode 1 (otherPhase phase)+
      (waveY mode : ℚ)*cell.endpointLoad side mode 2 (otherPhase phase))

def rawT (cell : CellData) (mode : Fin 3) (phase : Fin 2) (side : Fin 2) : ℚ :=
  -(waveY mode : ℚ)*cell.endpointLoad side mode 1 phase+
    (waveX mode : ℚ)*cell.endpointLoad side mode 2 phase

def longitudinalScale (cell : CellData) (mode : Fin 3) : ℚ :=
  cell.parameters 5/((parameterScales cell.parameters mode).q2*cell.parameters 0)

theorem block_S (cell : CellData) (mode : Fin 3) (phase side : Fin 2) :
    (cell.block mode phase).S side=longitudinalScale cell mode*rawS cell mode phase side := by
  simp only [CellData.block,CellData.longitudinal,longitudinalScale,rawS,div_eq_mul_inv]
  ring

theorem block_gt (cell : CellData) (mode : Fin 3) (phase side : Fin 2) :
    (cell.block mode phase).gt side=cell.parameters 5*rawT cell mode phase side := by
  simp only [CellData.block,CellData.transverseLoad,rawT]
  ring

theorem affine_linear (a b : Fin 2 → ℚ) (A B : ℚ) (time : Fin 3) :
    A*affinePowers a time+B*affinePowers b time=
      affinePowers (fun side => A*a side+B*b side) time := by
  fin_cases time <;> norm_num [affinePowers]
  ring

theorem block_S_powers (cell : CellData) (mode : Fin 3) (phase : Fin 2) (time : Fin 3) :
    affinePowers (cell.block mode phase).S time=
      longitudinalScale cell mode*affinePowers (rawS cell mode phase) time := by
  have same := funext (block_S cell mode phase)
  rw [same]
  fin_cases time <;> norm_num [affinePowers]
  ring

theorem block_gt_powers (cell : CellData) (mode : Fin 3) (phase : Fin 2) (time : Fin 3) :
    affinePowers (cell.block mode phase).gt time=
      cell.parameters 5*affinePowers (rawT cell mode phase) time := by
  have same := funext (block_gt cell mode phase)
  rw [same]
  fin_cases time <;> norm_num [affinePowers]
  ring

/-- This polynomial maps the local element coordinate to the global depth r. -/
def localCoordinate (element : Fin 9) : Polynomial ℚ :=
  Polynomial.C ((nodesQ32 element.castSucc : ℚ)/2^32)+
    Polynomial.X*Polynomial.C ((ChartMoments.widthWord element : ℚ)/2^32)

theorem local_coordinate_analytic (element : Fin 9) :
    localCoordinate element=Polynomial.C (t9.left element)+Polynomial.X*Polynomial.C (width element) := by
  rw [localCoordinate,ChartMoments.width_word]
  rfl

theorem local_coordinate_eval (element : Fin 9) (s : ℚ) :
    (localCoordinate element).eval s=t9.left element+s*width element := by
  rw [local_coordinate_analytic]
  simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]

theorem height_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (hm : mode.val<3) (hp : phase.val<2) (fractional : U32) (hF : fractional.val≤256)
    (output : TimeValues) (next : Context)
    (actual : kernel.height ctx packet mode phase fractional=ok (.Ok output,next)) :
    ∀ time,timeRational output time=shapeDenominator fractional*
      scalarPowers (fun node => ((OriginalWords.cellData packet dual).states node).height
        ⟨mode.val,hm⟩ ⟨phase.val,hp⟩) time :=
  LoadCalls.height_successful ctx packet dual mode phase hm hp fractional hF output next actual

theorem load_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase component : Usize) (hm : mode.val<3) (hp : phase.val<2) (hc : component.val<3)
    (fractional : U32) (hF : fractional.val≤256) (output : TimeValues) (next : Context)
    (actual : kernel.load ctx packet mode phase component fractional=ok (.Ok output,next)) :
    ∀ time,timeRational output time=shapeDenominator fractional*
      affinePowers (fun side => (OriginalWords.cellData packet dual).endpointLoad side
        ⟨mode.val,hm⟩ ⟨component.val,hc⟩ ⟨phase.val,hp⟩) time :=
  LoadCalls.load_successful ctx packet dual mode phase component hm hp hc fractional hF output next actual

theorem longitudinal_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (hm : mode.val<3) (hp : phase.val<2)
    (fractional : U32) (hF : fractional.val≤256) (output : TimeValues) (next : Context)
    (actual : kernel.vector_load ctx packet mode phase false fractional=ok (.Ok output,next)) :
    ∀ time,timeRational output time=shapeDenominator fractional*
      affinePowers (rawS (OriginalWords.cellData packet dual) ⟨mode.val,hm⟩ ⟨phase.val,hp⟩) time := by
  have same : vectorEndpoint (OriginalWords.cellData packet dual) ⟨mode.val,hm⟩ ⟨phase.val,hp⟩ false=
      rawS (OriginalWords.cellData packet dual) ⟨mode.val,hm⟩ ⟨phase.val,hp⟩ := by
    funext side
    by_cases zero : (⟨phase.val,hp⟩ : Fin 2)=0 <;> simp [vectorEndpoint,rawS,zero]
  simpa only [same] using LoadCalls.vector_load_successful ctx packet dual mode phase hm hp false fractional hF output next actual

theorem transverse_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (hm : mode.val<3) (hp : phase.val<2)
    (fractional : U32) (hF : fractional.val≤256) (output : TimeValues) (next : Context)
    (actual : kernel.vector_load ctx packet mode phase true fractional=ok (.Ok output,next)) :
    ∀ time,timeRational output time=shapeDenominator fractional*
      affinePowers (rawT (OriginalWords.cellData packet dual) ⟨mode.val,hm⟩ ⟨phase.val,hp⟩) time := by
  have same : vectorEndpoint (OriginalWords.cellData packet dual) ⟨mode.val,hm⟩ ⟨phase.val,hp⟩ true=
      rawT (OriginalWords.cellData packet dual) ⟨mode.val,hm⟩ ⟨phase.val,hp⟩ := by
    funext side
    simp only [vectorEndpoint,rawT,if_true]
  simpa only [same] using LoadCalls.vector_load_successful ctx packet dual mode phase hm hp true fractional hF output next actual

theorem longitudinal_block_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (hm : mode.val<3) (hp : phase.val<2)
    (fractional : U32) (hF : fractional.val≤256) (output : TimeValues) (next : Context)
    (actual : kernel.vector_load ctx packet mode phase false fractional=ok (.Ok output,next)) (time : Fin 3) :
    longitudinalScale (OriginalWords.cellData packet dual) ⟨mode.val,hm⟩*timeRational output time=
      shapeDenominator fractional*affinePowers ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩).S time := by
  rw [longitudinal_successful ctx packet dual mode phase hm hp fractional hF output next actual time,block_S_powers]
  ring

theorem transverse_block_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (hm : mode.val<3) (hp : phase.val<2)
    (fractional : U32) (hF : fractional.val≤256) (output : TimeValues) (next : Context)
    (actual : kernel.vector_load ctx packet mode phase true fractional=ok (.Ok output,next)) (time : Fin 3) :
    (OriginalWords.cellData packet dual).parameters 5*timeRational output time=
      shapeDenominator fractional*affinePowers ((OriginalWords.cellData packet dual).block ⟨mode.val,hm⟩ ⟨phase.val,hp⟩).gt time := by
  rw [transverse_successful ctx packet dual mode phase hm hp fractional hF output next actual time,block_gt_powers]
  ring

/-- Exact division by Q32 precedes both node/width products in the checker. -/
theorem times_one_minus_r_successful (ctx : Context) (input : TimeValues)
    (element : Usize) (he : element.val<9) (output : Raw) (next : Context)
    (actual : kernel.times_one_minus_r ctx input element=ok (.Ok output,next)) (time : Fin 3) :
    tensorPolynomial output time=Polynomial.C (timeRational input time)*(1-localCoordinate ⟨element.val,he⟩) := by
  rw [LoadCalls.times_one_minus_r_successful ctx input element he output next actual time]
  unfold localCoordinate
  have constant : timeRational input time*((2 : ℚ)^32-(nodesQ32 (⟨element.val,he⟩ : Fin 9).castSucc : ℚ))/(2 : ℚ)^32=
      timeRational input time-timeRational input time*((nodesQ32 (⟨element.val,he⟩ : Fin 9).castSucc : ℚ)/(2 : ℚ)^32) := by ring
  have slope : -timeRational input time*(ChartMoments.widthWord ⟨element.val,he⟩ : ℚ)/(2 : ℚ)^32=
      -(timeRational input time*((ChartMoments.widthWord ⟨element.val,he⟩ : ℚ)/(2 : ℚ)^32)) := by ring
  rw [constant,slope]
  simp only [map_sub,map_mul,map_neg]
  ring

/-- Evaluation uses a local coordinate s; left+width*s is the global depth r. -/
theorem times_one_minus_r_global (ctx : Context) (input : TimeValues)
    (element : Usize) (he : element.val<9) (output : Raw) (next : Context)
    (actual : kernel.times_one_minus_r ctx input element=ok (.Ok output,next)) (time : Fin 3) (s : ℚ) :
    (tensorPolynomial output time).eval s=timeRational input time*
      (1-(t9.left ⟨element.val,he⟩+s*width ⟨element.val,he⟩)) := by
  rw [times_one_minus_r_successful ctx input element he output next actual time]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_one,local_coordinate_eval]

theorem tail_constant_one (element : Fin 9) :
    tailPieces (constants 1) element=1-localCoordinate element := by
  have increment : ∀ e,increments (constants 1) e=width e := by
    intro e
    simp only [increments,constants,Navier.Semantics.FreeSurfacePolynomialDenotation.moment_C,mul_one]
  have total : (∑ e : Fin 9,increments (constants 1) e)=1 := by
    simp only [increment]
    norm_num [Fin.sum_univ_succ,width,Navier.FreeSurface.PiecewisePolynomial.Mesh.width,Navier.FreeSurface.PiecewisePolynomial.Mesh.left,
      Navier.FreeSurface.PiecewisePolynomial.Mesh.right,Navier.FreeSurface.PiecewisePolynomial.Mesh.node,t9,nodesQ32]
  have initialValue : Navier.FreeSurface.PiecewisePolynomial.cumulative (increments (constants 1)) element.val=t9.left element := by
    simp only [Navier.FreeSurface.PiecewisePolynomial.cumulative,increment]
    fin_cases element <;>
      norm_num [Fin.sum_univ_succ,width,Navier.FreeSurface.PiecewisePolynomial.Mesh.width,Navier.FreeSurface.PiecewisePolynomial.Mesh.left,
        Navier.FreeSurface.PiecewisePolynomial.Mesh.right,Navier.FreeSurface.PiecewisePolynomial.Mesh.node,t9,nodesQ32]
  change Polynomial.C (∑ e : Fin 9,increments (constants 1) e)-
    Navier.FreeSurface.PiecewisePolynomial.primitive (width element)
      (Navier.FreeSurface.PiecewisePolynomial.cumulative (increments (constants 1)) element.val) (Polynomial.C 1)=_
  rw [total,initialValue,Navier.FreeSurface.PiecewisePolynomial.primitive,
    Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_C,local_coordinate_analytic]
  norm_num [Polynomial.monomial_one_one_eq_X]

theorem times_one_minus_r_tail (ctx : Context) (input : TimeValues)
    (element : Usize) (he : element.val<9) (output : Raw) (next : Context)
    (actual : kernel.times_one_minus_r ctx input element=ok (.Ok output,next)) (time : Fin 3) :
    tensorPolynomial output time=Polynomial.C (timeRational input time)*tailPieces (constants 1) ⟨element.val,he⟩ := by
  rw [tail_constant_one]
  exact times_one_minus_r_successful ctx input element he output next actual time

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.height_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.height_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.load_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.load_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.longitudinal_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.longitudinal_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.transverse_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.transverse_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.longitudinal_block_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.longitudinal_block_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.transverse_block_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.transverse_block_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.times_one_minus_r_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.times_one_minus_r_global

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.times_one_minus_r_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadReconstruction.times_one_minus_r_tail
