import Navier.FreeSurfaceResponse.Work
import Navier.FreeSurfaceResponse.OriginalLoad

/-! Full modal residuals represented on unrestricted primitive tests. `g` is
the derivative of the transverse velocity shape χ, equivalently the second
derivative of its potential ζ. The field formulas use physical parameters.
No finite-dimensional test-space truncation is made. -/

namespace Navier.FreeSurfaceResponse.ResidualPath

open Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

abbrev PhaseL2 := PiLp 2 (fun _ : Fin 2 => L2)

def primitiveTest (p : Parameters) (k : Frequency) (f g : Fin 2 → L2) : V p.semanticPoint k :=
  modalVelocity p k (fun phase => ofSecond (f phase)) (fun phase => ofSecond (g phase))

/-- Every original modal form test is reached, including all vertical directions. -/
theorem primitiveTest_surjective (p : Parameters) (k : Frequency) (v : V p.semanticPoint k) :
    ∃ f g : Fin 2 → L2, primitiveTest p k f g = v := by
  let d := fun phase => (strainCoordinates p.semanticPoint k).symm (v phase)
  refine ⟨fun phase => d phase 0, fun phase => (p.waveNumber k)⁻¹ • d phase 1, ?_⟩
  apply PiLp.ext
  intro phase
  change strainCoordinates p.semanticPoint k _ = v phase
  rw [← (strainCoordinates p.semanticPoint k).apply_symm_apply (v phase)]
  congr 1
  apply PiLp.ext
  intro j
  fin_cases j
  · simp [modalData, ofSecond_second, d]
  · simp [modalData, ofSecond_second, smul_smul, (p.waveNumber_pos k).ne', d]

theorem adjoint_inner (a b : L2) : inner ℝ (Kstar a) b = inner ℝ a (K b) := by
  rw [real_inner_comm, ← Kstar_adjoint, real_inner_comm]

theorem one_inner (f : L2) : inner ℝ one f = trace f := rfl

theorem ofSecond_top (f : L2) : (ofSecond f).top = trace (K f) := by
  rw [trace_primitive]
  rfl

theorem ofSecond_top_slope (f : L2) : (ofSecond f).slope 1 = trace f := by
  rw [trace_primitive]
  rfl

/-- Physical longitudinal field, including both boundary tractions. The scalar
`turnedShear` is the selected phase of T(k·τ), with T(c,s)=(s,-c). -/
def poloidalField (p : Parameters) (k : Frequency) (w rate : Profile)
    (restoringMinusNormal turnedShear : ℝ) : L2 :=
  (p.physical.1.density*p.physical.1.depth) • Kstar (Kstar rate.valueL2) +
    (p.physical.1.density/(p.waveSquare k*p.physical.1.depth)) • Kstar rate.slopeL2 +
    (4*p.physical.1.viscosity/p.physical.1.depth) • Kstar w.slopeL2 +
    (p.physical.1.viscosity/(p.waveSquare k*p.physical.1.depth^3)) •
      ((w.secondL2+(p.waveSquare k*p.physical.1.depth^2) • w.valueL2) +
        (p.waveSquare k*p.physical.1.depth^2) •
          Kstar (Kstar (w.secondL2+(p.waveSquare k*p.physical.1.depth^2) • w.valueL2))) +
    restoringMinusNormal • Kstar one +
    (turnedShear/(p.waveSquare k*p.physical.1.depth)) • one

/-- Transverse field in the native velocity-shape coordinate χ=ζ′. -/
def transverseField (p : Parameters) (k : Frequency) (potential rate : Profile)
    (shear : ℝ) : L2 :=
  (p.physical.1.density*p.physical.1.depth*p.waveSquare k) • Kstar rate.slopeL2 +
    (p.physical.1.viscosity*p.waveSquare k/p.physical.1.depth) • potential.secondL2 +
    (p.physical.1.viscosity*p.physical.1.depth*p.waveSquare k^2) • Kstar potential.slopeL2 -
    shear • one

theorem poloidalField_apply (p : Parameters) (k : Frequency) (w rate : Profile)
    (z s : ℝ) (f : L2) :
    inner ℝ (poloidalField p k w rate z s) f =
      poloidalMass p k rate (ofSecond f) + poloidalStrain p k w (ofSecond f) +
        z*trace (K f) + (s/(p.waveSquare k*p.physical.1.depth))*trace f := by
  simp only [poloidalField, inner_add_left, real_inner_smul_left, adjoint_inner, one_inner,
    poloidalMass, poloidalStrain, ofSecond_value, ofSecond_slope, ofSecond_second,
    inner_add_right, inner_smul_right]
  ring

theorem transverseField_apply (p : Parameters) (k : Frequency) (potential rate : Profile)
    (s : ℝ) (g : L2) :
    inner ℝ (transverseField p k potential rate s) g =
      transverseMass p k rate (ofSecond g) + transverseStrain p k potential (ofSecond g) -
        s*trace g := by
  simp only [transverseField, inner_add_left, inner_sub_left, real_inner_smul_left,
    adjoint_inner, one_inner, transverseMass, transverseStrain, ofSecond_slope, ofSecond_second]
  ring

def phaseTrace (f : Fin 2 → L2) : PhaseVector := WithLp.toLp 2 (fun phase => trace (f phase))

theorem primitiveTest_normal (p : Parameters) (k : Frequency) (f g : Fin 2 → L2) :
    normalVelocityTrace p.semanticPoint k (primitiveTest p k f g) =
      phaseTrace (fun phase => K (f phase)) := by
  apply PiLp.ext
  intro phase
  exact (normal_trace p k _ _ phase).trans (ofSecond_top _)

theorem primitiveTest_longitudinal (p : Parameters) (k : Frequency) (f g : Fin 2 → L2) :
    longitudinalPotentialTrace p.semanticPoint k (primitiveTest p k f g) =
      (p.waveNumber k*p.physical.1.depth)⁻¹ • phaseTrace f := by
  apply PiLp.ext
  intro phase
  rw [show primitiveTest p k f g = modalVelocity p k _ _ from rfl, longitudinal_trace,
    ofSecond_top_slope]
  simp only [PiLp.smul_apply, phaseTrace, smul_eq_mul, div_eq_mul_inv]
  ring

theorem primitiveTest_transverse (p : Parameters) (k : Frequency) (f g : Fin 2 → L2) :
    transverseVelocityTrace p.semanticPoint k (primitiveTest p k f g) =
      p.waveNumber k • phaseTrace g := by
  apply PiLp.ext
  intro phase
  rw [show primitiveTest p k f g = modalVelocity p k _ _ from rfl, transverse_trace,
    ofSecond_top_slope]
  rfl

theorem primitiveTest_mass (p : Parameters) (k : Frequency)
    (w t : Fin 2 → Profile) (f g : Fin 2 → L2) :
    inner ℝ (inclusion p.semanticPoint k (modalVelocity p k w t))
      (inclusion p.semanticPoint k (primitiveTest p k f g)) =
      ∑ phase, (poloidalMass p k (w phase) (ofSecond (f phase)) +
        transverseMass p k (t phase) (ofSecond (g phase))) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro phase _
  exact scalar_mass p k _ _ _ _

theorem primitiveTest_strain (p : Parameters) (k : Frequency)
    (w t : Fin 2 → Profile) (f g : Fin 2 → L2) :
    inner ℝ (modalVelocity p k w t) (primitiveTest p k f g) =
      ∑ phase, (poloidalStrain p k (w phase) (ofSecond (f phase)) +
        transverseStrain p k (t phase) (ofSecond (g phase))) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro phase _
  exact scalar_strain p k _ _ _ _

theorem primitiveTest_load (p : Parameters) (k : Frequency) (load : OriginalLoad.Load)
    (f g : Fin 2 → L2) :
    OriginalLoad.physical p k load (primitiveTest p k f g) =
      ∑ phase, (load.normal phase*trace (K (f phase)) -
        (phaseTurn (longitudinalShear p k load.shear) phase /
          (p.waveSquare k*p.physical.1.depth))*trace (f phase) +
        transverseShear p k load.shear phase*trace (g phase)) := by
  rw [OriginalLoad.physical_apply, longitudinalVelocityTrace_apply,
    primitiveTest_normal, primitiveTest_longitudinal, primitiveTest_transverse,
    map_smul, real_inner_smul_left, inner_smul_right, real_inner_smul_left,
    inner_smul_right, phaseTurn_skew, ← p.waveNumber_sq k]
  simp only [PiLp.inner_apply, phaseTrace, Fin.sum_univ_two, Real.inner_apply]
  field_simp [(p.waveNumber_pos k).ne', p.physical.2.depth.ne']
  ring

def poloidalFields (p : Parameters) (k : Frequency) (w rate : Fin 2 → Profile)
    (eta : PhaseVector) (load : OriginalLoad.Load) : PhaseL2 :=
  WithLp.toLp 2 (fun phase => poloidalField p k (w phase) (rate phase)
    (p.restoring k*eta phase-load.normal phase)
    (phaseTurn (longitudinalShear p k load.shear) phase))

def transverseFields (p : Parameters) (k : Frequency) (potential rate : Fin 2 → Profile)
    (load : OriginalLoad.Load) : PhaseL2 :=
  WithLp.toLp 2 (fun phase => transverseField p k (potential phase) (rate phase)
    (transverseShear p k load.shear phase))

def kinematic (w : Fin 2 → Profile) (heightRate : PhaseVector) : PhaseVector :=
  heightRate-WithLp.toLp 2 (fun phase => (w phase).top)

/-- The represented functional is the original physical momentum equation,
including the cross-phase longitudinal shear, for every primitive test. -/
theorem momentum_representation (p : Parameters) (k : Frequency)
    (w potential rate potentialRate : Fin 2 → Profile) (eta : PhaseVector)
    (load : OriginalLoad.Load) (f g : Fin 2 → L2) :
    momentumResidual p.semanticPoint k
      (modalVelocity p k rate potentialRate) (modalVelocity p k w potential) eta
      (OriginalLoad.physical p k load) (primitiveTest p k f g) =
        inner ℝ (poloidalFields p k w rate eta load) (WithLp.toLp 2 f) +
          inner ℝ (transverseFields p k potential potentialRate load) (WithLp.toLp 2 g) := by
  rw [momentumResidual, primitiveTest_mass, primitiveTest_strain, primitiveTest_load,
    primitiveTest_normal, p.coefficient_adapter k |>.2.2.2.2.2]
  simp only [PiLp.inner_apply, poloidalFields, transverseFields, poloidalField_apply,
    transverseField_apply, phaseTrace, Fin.sum_univ_two, Real.inner_apply]
  ring

theorem kinematic_representation (p : Parameters) (k : Frequency)
    (w potential : Fin 2 → Profile) (heightRate : PhaseVector) :
    kinematicResidual p.semanticPoint k (modalVelocity p k w potential) heightRate =
      kinematic w heightRate := by
  unfold kinematicResidual kinematic
  congr 1
  apply PiLp.ext
  intro phase
  exact normal_trace p k w potential phase

/-- Full W* representation, with exactly one restoring factor on κ. Together
with `primitiveTest_surjective` and `encodeForm_decode`, this covers all W. -/
theorem full_representation (p : Parameters) (k : Frequency)
    (w potential rate potentialRate : Fin 2 → Profile)
    (heightRate eta xi : PhaseVector) (load : OriginalLoad.Load) (f g : Fin 2 → L2) :
    fullResidual p.semanticPoint k
      (encodeState p.semanticPoint k (inclusion p.semanticPoint k
        (modalVelocity p k rate potentialRate)) heightRate)
      (encodeForm p.semanticPoint k (modalVelocity p k w potential) eta)
      (OriginalLoad.physical p k load)
      (encodeForm p.semanticPoint k (primitiveTest p k f g) xi) =
        inner ℝ (poloidalFields p k w rate eta load) (WithLp.toLp 2 f) +
          inner ℝ (transverseFields p k potential potentialRate load) (WithLp.toLp 2 g) +
          p.restoring k*inner ℝ (kinematic w heightRate) xi := by
  rw [residual_split, momentum_representation, kinematic_representation,
    p.coefficient_adapter k |>.2.2.2.2.2]

end
end Navier.FreeSurfaceResponse.ResidualPath
