import Navier.FreeSurfaceResponse.Basis
import Navier.FreeSurfaceResponse.Parameters

/-! The finite polynomial family is inserted into the accepted modal
carrier. Transverse coefficients multiply a potential: its form coordinate is
the physical wave number times the derivative of that potential. -/

namespace Navier.FreeSurfaceResponse

open Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceModeFamily
open FreeSurfaceModeStateSpace FreeSurfaceModeTraction
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def modalData (p : Parameters) (k : Frequency) (w transversePotential : Profile) : Data :=
  WithLp.toLp 2 ![w.secondL2, p.waveNumber k • transversePotential.secondL2]

def modalScalar (p : Parameters) (k : Frequency) (w transversePotential : Profile) : ScalarV p.semanticPoint k :=
  strainCoordinates p.semanticPoint k (modalData p k w transversePotential)

def modalVelocity (p : Parameters) (k : Frequency) (w transversePotential : Fin 2 → Profile) : V p.semanticPoint k :=
  WithLp.toLp 2 (fun phase => modalScalar p k (w phase) (transversePotential phase))

def poloidalMass (p : Parameters) (k : Frequency) (w v : Profile) : ℝ :=
  (p.physical.1.density*p.physical.1.depth) * inner ℝ w.valueL2 v.valueL2 +
    (p.physical.1.density/(p.waveSquare k*p.physical.1.depth)) * inner ℝ w.slopeL2 v.slopeL2

def transverseMass (p : Parameters) (k : Frequency) (w v : Profile) : ℝ :=
  (p.physical.1.density*p.physical.1.depth*p.waveSquare k) * inner ℝ w.slopeL2 v.slopeL2

def poloidalStrain (p : Parameters) (k : Frequency) (w v : Profile) : ℝ :=
  (4*p.physical.1.viscosity/p.physical.1.depth) * inner ℝ w.slopeL2 v.slopeL2 +
    (p.physical.1.viscosity/(p.waveSquare k*p.physical.1.depth^3)) *
      inner ℝ (w.secondL2+(p.waveSquare k*p.physical.1.depth^2) • w.valueL2)
        (v.secondL2+(p.waveSquare k*p.physical.1.depth^2) • v.valueL2)

def transverseStrain (p : Parameters) (k : Frequency) (w v : Profile) : ℝ :=
  (p.physical.1.viscosity*p.waveSquare k/p.physical.1.depth) * inner ℝ w.secondL2 v.secondL2 +
    (p.physical.1.viscosity*p.physical.1.depth*p.waveSquare k^2) * inner ℝ w.slopeL2 v.slopeL2

theorem scalar_mass (p : Parameters) (k : Frequency) (w t v s : Profile) :
    inner ℝ (scalarInclusion p.semanticPoint k (modalScalar p k w t))
      (scalarInclusion p.semanticPoint k (modalScalar p k v s)) =
      poloidalMass p k w v + transverseMass p k t s := by
  rw [modalScalar, modalScalar, scalarInclusion_coordinates, scalarInclusion_coordinates]
  change inner ℝ (massMap p.semanticPoint k (FreeSurfaceHilbert.primitiveData (modalData p k w t)))
    (massMap p.semanticPoint k (FreeSurfaceHilbert.primitiveData (modalData p k v s))) = _
  rw [massMap_inner]
  simp only [modalData, FreeSurfaceHilbert.primitiveData_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, K_second, K_slope,
    real_inner_smul_left, inner_smul_right]
  rw [p.coefficient_adapter k |>.1, p.coefficient_adapter k |>.2.1]
  dsimp [poloidalMass, transverseMass]
  rw [← p.waveNumber_sq k]
  ring

theorem scalar_strain (p : Parameters) (k : Frequency) (w t v s : Profile) :
    inner ℝ (modalScalar p k w t) (modalScalar p k v s) =
      poloidalStrain p k w v + transverseStrain p k t s := by
  change inner ℝ (strainMap p.semanticPoint k (modalData p k w t))
    (strainMap p.semanticPoint k (modalData p k v s)) = _
  rw [strainMap_inner]
  simp only [modalData, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_smul, K_second, K_slope, real_inner_smul_left, inner_smul_right]
  have relative : (FreeSurfaceModeFamily.waveNumber k * p.semanticPoint.1.depth)^2 =
      p.waveSquare k*p.physical.1.depth^2 := by
    simp only [Parameters.semanticPoint, Parameters.waveSquare, mul_pow, waveNumber_sq]
    ring
  rw [relative]
  have four : 4*p.semanticPoint.1.viscosity/p.semanticPoint.1.depth =
      4*p.physical.1.viscosity/p.physical.1.depth := by
    have h := (p.coefficient_adapter k).2.2.1
    calc _ = 4*(p.semanticPoint.1.viscosity/p.semanticPoint.1.depth) := by ring
         _ = _ := by rw [h]; ring
  rw [four, p.coefficient_adapter k |>.2.2.2.1,
    p.coefficient_adapter k |>.2.2.1, p.coefficient_adapter k |>.2.2.2.2.1]
  dsimp [poloidalStrain, transverseStrain]
  rw [← p.waveNumber_sq k]
  ring

theorem normal_trace (p : Parameters) (k : Frequency) (w t : Fin 2 → Profile) (phase : Fin 2) :
    normalVelocityTrace p.semanticPoint k (modalVelocity p k w t) phase = (w phase).top := by
  rw [normalVelocityTrace_apply]
  change trace (K ((strainCoordinates p.semanticPoint k).symm
    (strainCoordinates p.semanticPoint k (modalData p k (w phase) (t phase))) 0)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change trace (K (w phase).secondL2) = _
  rw [K_second, trace_primitive, primitive_slope_eq_value _ (by norm_num)]
  rfl

theorem longitudinal_trace (p : Parameters) (k : Frequency) (w t : Fin 2 → Profile) (phase : Fin 2) :
    longitudinalPotentialTrace p.semanticPoint k (modalVelocity p k w t) phase =
      (w phase).slope 1 / (p.waveNumber k*p.physical.1.depth) := by
  rw [longitudinalPotentialTrace_apply]
  change trace ((strainCoordinates p.semanticPoint k).symm
    (strainCoordinates p.semanticPoint k (modalData p k (w phase) (t phase))) 0) / _ = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change trace (w phase).secondL2 / _ = _
  rw [trace_primitive, primitive_second_eq_slope _ (by norm_num)]
  simp only [Parameters.semanticPoint, Parameters.waveNumber]
  congr 1
  ring

theorem transverse_trace (p : Parameters) (k : Frequency) (w t : Fin 2 → Profile) (phase : Fin 2) :
    transverseVelocityTrace p.semanticPoint k (modalVelocity p k w t) phase =
      p.waveNumber k * (t phase).slope 1 := by
  rw [transverseVelocityTrace_apply]
  change trace ((strainCoordinates p.semanticPoint k).symm
    (strainCoordinates p.semanticPoint k (modalData p k (w phase) (t phase))) 1) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  change trace (p.waveNumber k • (t phase).secondL2) = _
  rw [map_smul, trace_primitive, primitive_second_eq_slope _ (by norm_num)]
  rfl

theorem scalar_mass_nonnegative (p : Parameters) (k : Frequency) (w t : Profile) :
    0 ≤ poloidalMass p k w w + transverseMass p k t t := by
  rw [← scalar_mass]
  exact real_inner_self_nonneg

theorem scalar_strain_nonnegative (p : Parameters) (k : Frequency) (w t : Profile) :
    0 ≤ poloidalStrain p k w w + transverseStrain p k t t := by
  rw [← scalar_strain]
  exact real_inner_self_nonneg

theorem phase_convention (a : FreeSurfaceCellCertificate.PhaseVector) :
    phaseTurn a = FreeSurfaceHorizontalRealization.rotate a := phaseTurn_eq_rotate a

end
end Navier.FreeSurfaceResponse
