import Navier.FreeSurfaceResponse.Reconstruction
import Navier.FreeSurfaceResponse.Traction

/-! Exact exterior loads on the original physical slab. The normal component is
upward (`p_ref - p_ext`); gravity and capillarity remain in the coupled form.
Both Cartesian shear components retain both normalized real phases. Endpoint
decoding, owner custody and descriptor correspondence are source obligations. -/

namespace Navier.FreeSurfaceResponse.OriginalLoad

open Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction Reconstruction
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

structure Load where
  normal : PhaseVector
  shear : Fin 2 → PhaseVector

def affine (first last : Load) (theta : ℝ) : Load where
  normal := (1-theta) • first.normal + theta • last.normal
  shear := fun j => (1-theta) • first.shear j + theta • last.shear j

theorem affine_zero (first last : Load) : affine first last 0 = first := by
  cases first
  cases last
  simp [affine]

theorem affine_one (first last : Load) : affine first last 1 = last := by
  cases first
  cases last
  simp [affine]

def eulerNode : ℝ := 1
def radauNode (stage : Fin 2) : ℝ := if stage = 0 then 1/3 else 1
def eulerStage (first last : Load) : Load := affine first last eulerNode
def radauStage (first last : Load) (stage : Fin 2) : Load := affine first last (radauNode stage)

theorem eulerStage_eq (first last : Load) : eulerStage first last = last := by
  exact affine_one first last

theorem radauNode_zero : radauNode 0 = 1/3 := by norm_num [radauNode]
theorem radauNode_one : radauNode 1 = 1 := by norm_num [radauNode]

theorem radauStage_first_normal (first last : Load) :
    (radauStage first last 0).normal = (2/3 : ℝ) • first.normal + (1/3 : ℝ) • last.normal := by
  norm_num [radauStage, radauNode, affine]

theorem radauStage_first_shear (first last : Load) (j : Fin 2) :
    (radauStage first last 0).shear j = (2/3 : ℝ) • first.shear j + (1/3 : ℝ) • last.shear j := by
  norm_num [radauStage, radauNode, affine]

theorem radauStage_last (first last : Load) : radauStage first last 1 = last := by
  simpa only [radauStage, radauNode_one] using affine_one first last

/-- Cartesian shear is projected onto physical unit longitudinal/transverse
directions. No transformed floating parameter word enters this definition. -/
def physical (p : Parameters) (k : Frequency) (load : Load) : StrongDual ℝ (V p.semanticPoint k) :=
  tractionLoad p.semanticPoint k load.normal
    ((p.waveNumber k)⁻¹ • longitudinalShear p k load.shear)
    ((p.waveNumber k)⁻¹ • transverseShear p k load.shear)

theorem physical_apply (p : Parameters) (k : Frequency) (load : Load) (v : V p.semanticPoint k) :
    physical p k load v = inner ℝ load.normal (normalVelocityTrace p.semanticPoint k v) +
      inner ℝ ((p.waveNumber k)⁻¹ • longitudinalShear p k load.shear)
        (longitudinalVelocityTrace p.semanticPoint k v) +
      inner ℝ ((p.waveNumber k)⁻¹ • transverseShear p k load.shear)
        (transverseVelocityTrace p.semanticPoint k v) := rfl

theorem phaseVelocity_normal_trace (p : Parameters) (k : Frequency) (w t : Profile) (phase : Fin 2) :
    normalVelocityTrace p.semanticPoint k (phaseVelocity p k w t phase) = w.top • phaseUnit phase := by
  apply PiLp.ext
  intro other
  rw [normalVelocityTrace_apply]
  by_cases same : other = phase
  · subst other
    simp only [phaseVelocity, PiLp.toLp_apply, ite_true]
    rw [modalScalar, ContinuousLinearEquiv.symm_apply_apply]
    change trace (K w.secondL2) = _
    rw [K_second, trace_primitive, primitive_slope_eq_value w (by norm_num)]
    simp [phaseUnit, Profile.top]
  · simp [phaseVelocity, same, phaseUnit]

theorem phaseVelocity_longitudinal_trace (p : Parameters) (k : Frequency) (w t : Profile)
    (phase : Fin 2) :
    longitudinalPotentialTrace p.semanticPoint k (phaseVelocity p k w t phase) =
      (w.slope 1/(p.waveNumber k*p.physical.1.depth)) • phaseUnit phase := by
  apply PiLp.ext
  intro other
  rw [longitudinalPotentialTrace_apply]
  by_cases same : other = phase
  · subst other
    simp only [phaseVelocity, PiLp.toLp_apply, ite_true]
    rw [modalScalar, ContinuousLinearEquiv.symm_apply_apply]
    change trace w.secondL2 / _ = _
    rw [trace_primitive, primitive_second_eq_slope w (by norm_num)]
    simp [phaseUnit, Parameters.semanticPoint, Parameters.waveNumber, mul_assoc, mul_left_comm]
  · simp [phaseVelocity, same, phaseUnit]

theorem phaseVelocity_transverse_trace (p : Parameters) (k : Frequency) (w t : Profile)
    (phase : Fin 2) :
    transverseVelocityTrace p.semanticPoint k (phaseVelocity p k w t phase) =
      (p.waveNumber k*t.slope 1) • phaseUnit phase := by
  apply PiLp.ext
  intro other
  rw [transverseVelocityTrace_apply]
  by_cases same : other = phase
  · subst other
    simp only [phaseVelocity, PiLp.toLp_apply, ite_true]
    rw [modalScalar, ContinuousLinearEquiv.symm_apply_apply]
    change trace (p.waveNumber k • t.secondL2) = _
    rw [map_smul, trace_primitive, primitive_second_eq_slope t (by norm_num)]
    simp [phaseUnit]
  · simp [phaseVelocity, same, phaseUnit]

private theorem zero_top : zeroProfile.profile.top = 0 := by
  simp [zeroProfile, ClampedPolynomial.profile, Profile.top, realPolynomial]

private theorem zero_slope : zeroProfile.profile.slope 1 = 0 := by
  simp [zeroProfile, ClampedPolynomial.profile, realPolynomial]

private theorem phaseUnit_inner (a : PhaseVector) (phase : Fin 2) :
    inner ℝ (phaseUnit phase) a = a phase := by
  fin_cases phase <;> simp [phaseUnit, PiLp.inner_apply]

theorem poloidal_basis_action (p : Parameters) (k : Frequency) (load : Load)
    (shape : ClampedPolynomial) (phase : Fin 2) :
    physical p k load (phaseVelocity p k shape.profile zeroProfile.profile phase) =
      poloidalForce p k load.normal load.shear shape phase := by
  calc
    _ = inner ℝ (phaseUnit phase) (poloidalForce p k load.normal load.shear shape) := by
      rw [physical_apply, phaseVelocity_normal_trace, longitudinalVelocityTrace_apply,
        phaseVelocity_longitudinal_trace, phaseVelocity_transverse_trace]
      simpa only [zero_slope, mul_zero, zero_smul, inner_zero_right, add_zero] using
        (poloidal_force_work p k load.normal load.shear shape (phaseUnit phase)).symm
    _ = _ := phaseUnit_inner _ phase

theorem transverse_basis_action (p : Parameters) (k : Frequency) (load : Load)
    (potential : ClampedPolynomial) (phase : Fin 2) :
    physical p k load (phaseVelocity p k zeroProfile.profile potential.profile phase) =
      transverseForce p k load.shear potential phase := by
  calc
    _ = inner ℝ (phaseUnit phase) (transverseForce p k load.shear potential) := by
      rw [physical_apply, phaseVelocity_normal_trace, longitudinalVelocityTrace_apply,
        phaseVelocity_longitudinal_trace, phaseVelocity_transverse_trace]
      simpa only [zero_top, zero_slope, zero_div, zero_smul, map_zero,
        inner_zero_right, zero_add] using
        (transverse_force_work p k load.shear potential (phaseUnit phase)).symm
    _ = _ := phaseUnit_inner _ phase

theorem height_basis_action (p : Parameters) (k : Frequency) (load : Load) (eta : PhaseVector) :
    physical p k load (formVelocity p.semanticPoint k (encodeForm p.semanticPoint k 0 eta)) = 0 := by
  rw [encodeForm_velocity, map_zero]

theorem basisForm_action (p : Parameters) (k : Frequency) (load : Load)
    (row : Fin 17) (phase : Fin 2) :
    physical p k load (formVelocity p.semanticPoint k (basisForm p k row phase)) =
      if hp : row.val < 8 then poloidalForce p k load.normal load.shear (poloidal ⟨row.val, hp⟩) phase
      else if ht : row.val < 16 then
        transverseForce p k load.shear (transversePotential ⟨row.val-8, by omega⟩) phase
      else 0 := by
  unfold basisForm
  split_ifs
  · rw [encodeForm_velocity]
    exact poloidal_basis_action p k load _ phase
  · rw [encodeForm_velocity]
    exact transverse_basis_action p k load _ phase
  · exact height_basis_action p k load _

theorem affine_poloidal_basis_action (p : Parameters) (k : Frequency) (first last : Load)
    (theta : ℝ) (shape : ClampedPolynomial) (phase : Fin 2) :
    physical p k (affine first last theta) (phaseVelocity p k shape.profile zeroProfile.profile phase) =
      poloidalForce p k (affine first last theta).normal (affine first last theta).shear shape phase :=
  poloidal_basis_action p k (affine first last theta) shape phase

theorem affine_transverse_basis_action (p : Parameters) (k : Frequency) (first last : Load)
    (theta : ℝ) (potential : ClampedPolynomial) (phase : Fin 2) :
    physical p k (affine first last theta) (phaseVelocity p k zeroProfile.profile potential.profile phase) =
      transverseForce p k (affine first last theta).shear potential phase :=
  transverse_basis_action p k (affine first last theta) potential phase

end
end Navier.FreeSurfaceResponse.OriginalLoad
