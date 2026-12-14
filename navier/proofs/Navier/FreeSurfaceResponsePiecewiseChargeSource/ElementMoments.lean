import Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges
import Navier.FreeSurface.PiecewiseCharge.Degrees
import Navier.FreeSurface.PiecewiseCharge.MomentBridge

/-! Exact coefficient support and complete signed moments of the actual T9
block fields. All public packet contacts discharge the finite-degree bounds. -/
open Aeneas Aeneas.Std
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments
open ReconstructionInterface FluxInterface ElementCharges
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

theorem flux_degree (b : BlockData) (component : Fin 4) (time : Fin 3) : HasDegree 9 (blockFlux b component time) := by
  fin_cases component
  · exact b.alpha_degree time
  · exact (b.beta_degree time).mono (by decide)
  · exact (b.fluxA_degree time).mono (by decide)
  · exact (b.fluxB_degree time).mono (by decide)

theorem flux_coefficient_support (b : BlockData) (component : Fin 4) (time : Fin 3) (e : Fin 9)
    (degree : ℕ) (outside : 10 ≤ degree) : (blockFlux b component time e).coeff degree=0 := by
  have bound := flux_degree b component time e
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem element_square_sum (p : Fin 3 → Pieces) (degree : ∀ time,HasDegree 9 (p time)) :
    (∑ e,elementSquare p e)=timeProductMoment p p := by
  rw [MomentBridge.actual_diagonal_moment p degree]
  simp only [elementSquare,TensorMoments.diagonal_square_eq_signed]
  rfl

theorem block_flux_sum (b : BlockData) (component : Fin 4) :
    (∑ e,elementSquare (blockFlux b component) e)=timeProductMoment (blockFlux b component) (blockFlux b component) :=
  element_square_sum _ (flux_degree b component)

theorem block_flux_moment (b : BlockData) (component : Fin 4) :
    (∑ e,elementSquare (blockFlux b component) e)=ChartAlgebra.blockMoments b component := by
  rw [block_flux_sum]
  fin_cases component <;> rfl

theorem sum_degree (p : Fin 3 → Pieces) (degree : ∀ time,HasDegree 9 (p time)) : HasDegree 9 (∑ time,p time) := by
  intro e
  rw [Finset.sum_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro time _
  exact degree time e

theorem endpoint_degree (p : Fin 3 → Pieces) (degree : ∀ time,HasDegree 9 (p time)) (time : Fin 3) :
    HasDegree 9 (endpointField p time) := by
  by_cases same : time=0
  · rw [endpointField,if_pos same]
    exact sum_degree p degree
  · rw [endpointField,if_neg same]
    exact HasDegree.zero 9

theorem product_zero_left (p : Pieces) : productMoment 0 p=0 := by
  simp [productMoment,Navier.Semantics.FreeSurfacePolynomialDenotation.moment_zero]

theorem product_zero_right (p : Pieces) : productMoment p 0=0 := by
  simp [productMoment,Navier.Semantics.FreeSurfacePolynomialDenotation.moment_zero]

theorem endpoint_time_moment (p : Fin 3 → Pieces) :
    timeProductMoment (endpointField p) (endpointField p)=productMoment (endpointField p 0) (endpointField p 0) := by
  simp [timeProductMoment,endpointField,Fin.sum_univ_succ,product_zero_left,product_zero_right]

theorem endpoint_square_sum (p : Fin 3 → Pieces) (degree : ∀ time,HasDegree 9 (p time)) :
    (∑ e,endpointSquare p e)=productMoment (endpointField p 0) (endpointField p 0) := by
  change (∑ e,elementSquare (endpointField p) e)=_
  rw [element_square_sum _ (endpoint_degree p degree),endpoint_time_moment]

def endpointSpatial (b : BlockData) (component : Fin 3) : Pieces :=
  ChartAlgebra.row3 (forwardPieces (primalLocal (b.v 2))) (primalLocal (b.v 2)) (primalLocal (b.B 2)) component

theorem endpoint_value (b : BlockData) (component : Fin 3) :
    endpointField (ChartAlgebra.row3 b.W b.V b.rotation component) 0=endpointSpatial b component := by
  obtain ⟨w,v,B⟩ := FluxCharges.endpoint_stage2_fields b
  fin_cases component
  · exact w
  · exact v
  · exact B

theorem endpoint_field_degree (b : BlockData) (component : Fin 3) (time : Fin 3) :
    HasDegree 9 (ChartAlgebra.row3 b.W b.V b.rotation component time) := by
  fin_cases component
  · exact (b.W_degree time).mono (by decide)
  · exact (b.V_degree time).mono (by decide)
  · exact (b.rotation_degree time).mono (by decide)

theorem endpoint_coefficient_support (b : BlockData) (component : Fin 3) (time : Fin 3) (e : Fin 9)
    (degree : ℕ) (outside : 10 ≤ degree) :
    (endpointField (ChartAlgebra.row3 b.W b.V b.rotation component) time e).coeff degree=0 := by
  have bound := endpoint_degree _ (endpoint_field_degree b component) time e
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem block_endpoint_sum (b : BlockData) (component : Fin 3) :
    (∑ e,endpointSquare (ChartAlgebra.row3 b.W b.V b.rotation component) e)=
      productMoment (endpointSpatial b component) (endpointSpatial b component) := by
  rw [endpoint_square_sum _ (endpoint_field_degree b component),endpoint_value]

theorem endpoint_spatial_moment (b : BlockData) (component : Fin 3) :
    productMoment (endpointSpatial b component) (endpointSpatial b component)=
      ChartAlgebra.endpointMoments (b.v 2) (b.B 2) (b.eta 2) ⟨component.val,by omega⟩ := by
  fin_cases component <;> rfl

theorem block_endpoint_moment (b : BlockData) (component : Fin 3) :
    (∑ e,endpointSquare (ChartAlgebra.row3 b.W b.V b.rotation component) e)=
      ChartAlgebra.endpointMoments (b.v 2) (b.B 2) (b.eta 2) ⟨component.val,by omega⟩ := by
  rw [block_endpoint_sum,endpoint_spatial_moment]

theorem original_flux_sum (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (component : Fin 4) :
    let b := originalBlock packet dual mode phase
    (∑ e,elementSquare (blockFlux b component) e)=timeProductMoment (blockFlux b component) (blockFlux b component) :=
  block_flux_sum _ component

theorem original_flux_moment (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (component : Fin 4) :
    let b := originalBlock packet dual mode phase
    (∑ e,elementSquare (blockFlux b component) e)=ChartAlgebra.blockMoments b component := block_flux_moment _ component

theorem original_endpoint_sum (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (component : Fin 3) :
    let b := originalBlock packet dual mode phase
    (∑ e,endpointSquare (ChartAlgebra.row3 b.W b.V b.rotation component) e)=
      productMoment (endpointSpatial b component) (endpointSpatial b component) := block_endpoint_sum _ component

theorem original_endpoint_moment (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (component : Fin 3) :
    let b := originalBlock packet dual mode phase
    (∑ e,endpointSquare (ChartAlgebra.row3 b.W b.V b.rotation component) e)=
      ChartAlgebra.endpointMoments (b.v 2) (b.B 2) (b.eta 2) ⟨component.val,by omega⟩ := block_endpoint_moment _ component


theorem original_flux_support (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (component : Fin 4) (time : Fin 3) (e : Fin 9)
    (degree : ℕ) (outside : 10 ≤ degree) :
    (blockFlux (originalBlock packet dual mode phase) component time e).coeff degree=0 :=
  flux_coefficient_support _ component time e degree outside

theorem original_endpoint_support (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (component : Fin 3) (time : Fin 3) (e : Fin 9)
    (degree : ℕ) (outside : 10 ≤ degree) :
    let b := originalBlock packet dual mode phase
    (endpointField (ChartAlgebra.row3 b.W b.V b.rotation component) time e).coeff degree=0 :=
  endpoint_coefficient_support _ component time e degree outside

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementMoments
