import Navier.FreeSurfaceResponse.Matrices
import Navier.FreeSurfaceResponse.Work

/-! A concrete finite coefficient chart inside the full test space.
Row residuals are tests of that same reconstructed state, and their work sum
is its actual full residual action. No supplied history or residual radius is
an input. Source correspondence must obtain these coefficients from the owner. -/

namespace Navier.FreeSurfaceResponse.Reconstruction

open Navier.Semantics FreeSurfaceVertical FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeStateSpace
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Eight poloidal, eight transverse and one height coordinate, each in two phases. -/
abbrev Coefficients := Fin 17 → Fin 2 → ℝ

def zeroProfile : ClampedPolynomial := ⟨0, by simp, by simp⟩
def phaseUnit (phase : Fin 2) : PhaseVector := WithLp.toLp 2 (Pi.single phase 1)

def phaseVelocity (p : Parameters) (k : Frequency) (w t : Profile) (phase : Fin 2) :
    V p.semanticPoint k := WithLp.toLp 2 (fun other =>
  if other = phase then modalScalar p k w t else 0)

def basisForm (p : Parameters) (k : Frequency) (row : Fin 17) (phase : Fin 2) : W p.semanticPoint k :=
  if hp : row.val < 8 then
    encodeForm p.semanticPoint k
      (phaseVelocity p k (poloidal ⟨row.val, hp⟩).profile zeroProfile.profile phase) 0
  else if ht : row.val < 16 then
    encodeForm p.semanticPoint k
      (phaseVelocity p k zeroProfile.profile
        (transversePotential ⟨row.val-8, by omega⟩).profile phase) 0
  else encodeForm p.semanticPoint k 0 (phaseUnit phase)

def active (poloidalCount transverseCount : ℕ) (row : Fin 17) : ℝ :=
  if row.val < 8 then (if row.val < poloidalCount then 1 else 0)
  else if row.val < 16 then (if row.val-8 < transverseCount then 1 else 0)
  else 1

def value (p : Parameters) (k : Frequency) (poloidalCount transverseCount : ℕ)
    (coefficients : Coefficients) : W p.semanticPoint k :=
  ∑ row, ∑ phase, (active poloidalCount transverseCount row*coefficients row phase) •
    basisForm p k row phase

def linear (p : Parameters) (k : Frequency) (poloidalCount transverseCount : ℕ) :
    Coefficients →ₗ[ℝ] W p.semanticPoint k where
  toFun := value p k poloidalCount transverseCount
  map_add' a b := by
    simp only [value, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp [value, Pi.smul_apply, Finset.smul_sum, smul_smul, mul_left_comm]

def rowWork (p : Parameters) (k : Frequency) (poloidalCount transverseCount : ℕ)
    (coefficients : Coefficients) (residual : StrongDual ℝ (W p.semanticPoint k)) : ℝ :=
  ∑ row, ∑ phase, active poloidalCount transverseCount row*coefficients row phase*
    residual (basisForm p k row phase)

theorem residual_work (p : Parameters) (k : Frequency) (poloidalCount transverseCount : ℕ)
    (coefficients : Coefficients) (residual : StrongDual ℝ (W p.semanticPoint k)) :
    residual (value p k poloidalCount transverseCount coefficients) =
      rowWork p k poloidalCount transverseCount coefficients residual := by
  simp only [value, rowWork, map_sum, map_smul, smul_eq_mul]

theorem euler_account (p : Parameters) (k : Frequency) (poloidalCount transverseCount : ℕ)
    (dt : ℝ) (nonzero : dt ≠ 0) (source endpoint : Coefficients)
    (load : StrongDual ℝ (V p.semanticPoint k)) :
    let old := stateInclusion p.semanticPoint k (value p k poloidalCount transverseCount source)
    let candidate := value p k poloidalCount transverseCount endpoint
    Temporal.energy (stateInclusion p.semanticPoint k candidate)-Temporal.energy old +
      ‖stateInclusion p.semanticPoint k candidate-old‖^2/2 +
        dt*‖formVelocity p.semanticPoint k candidate‖^2 =
      dt*load (formVelocity p.semanticPoint k candidate) +
        dt*rowWork p k poloidalCount transverseCount endpoint
          (fullResidual p.semanticPoint k (dt⁻¹ • (stateInclusion p.semanticPoint k candidate-old)) candidate load) := by
  simpa only [residual_work] using
    (Navier.FreeSurfaceResponse.euler_account p.semanticPoint k dt nonzero
      (stateInclusion p.semanticPoint k (value p k poloidalCount transverseCount source))
      (value p k poloidalCount transverseCount endpoint) load)

theorem radau_account (p : Parameters) (k : Frequency) (poloidalCount transverseCount : ℕ)
    (dt : ℝ) (nonzero : dt ≠ 0) (source : Coefficients) (stages : Fin 2 → Coefficients)
    (loads : Fin 2 → StrongDual ℝ (V p.semanticPoint k)) :
    let old := stateInclusion p.semanticPoint k (value p k poloidalCount transverseCount source)
    let candidate := fun stage => value p k poloidalCount transverseCount (stages stage)
    Temporal.energy (stateInclusion p.semanticPoint k (candidate 1))-Temporal.energy old +
      Temporal.radauLoss old (fun stage => stateInclusion p.semanticPoint k (candidate stage)) +
        dt*Temporal.weighted (fun stage => ‖formVelocity p.semanticPoint k (candidate stage)‖^2) =
      dt*Temporal.weighted (fun stage => loads stage (formVelocity p.semanticPoint k (candidate stage))) +
        dt*Temporal.weighted (fun stage => rowWork p k poloidalCount transverseCount (stages stage)
          (fullResidual p.semanticPoint k ((2*dt)⁻¹ • Temporal.numerator old
            (fun index => stateInclusion p.semanticPoint k (candidate index)) stage)
              (candidate stage) (loads stage))) := by
  simpa only [residual_work] using
    (Navier.FreeSurfaceResponse.radau_account p.semanticPoint k dt nonzero
      (stateInclusion p.semanticPoint k (value p k poloidalCount transverseCount source))
      (fun stage => value p k poloidalCount transverseCount (stages stage)) loads)

end
end Navier.FreeSurfaceResponse.Reconstruction
