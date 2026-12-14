import Navier.FreeSurfaceResponse.ResidualPolynomial
import Navier.FreeSurfaceResponse.Readout

/-! Whole-cell contraction in the accepted numerical W metric
`A(v,v)+K|ξ|²`, with a fixed reference-unit convention (equivalently after
nondimensionalization). The result is a squared W* residual charge, not an SI
energy charge. Original physical coefficients, duration and affine forcing
remain exact. No whole-history clock policy or horizontal tail is supplied. -/

namespace Navier.FreeSurfaceResponse.ResidualCharge

open Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction
open ResidualPath ResidualDualBound ResidualMoments
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def charge (p : Parameters) (k : Frequency) (dt : ℝ)
    (fp ft : Fin 3 → PhaseL2) (kap : Fin 3 → PhaseVector) : ℝ :=
  dt*(poloidalFactor p k*gram fp+transverseFactor p k*gram ft+p.restoring k*gram kap)

theorem charge_nonnegative (p : Parameters) (k : Frequency) (dt : ℝ) (positive : 0 ≤ dt)
    (fp ft : Fin 3 → PhaseL2) (kap : Fin 3 → PhaseVector) :
    0 ≤ charge p k dt fp ft kap := by
  have hp := (poloidalFactor_pos p k).le
  have ht := (transverseFactor_pos p k).le
  have hk := (p.restoring_pos k).le
  exact mul_nonneg positive (add_nonneg
    (add_nonneg (mul_nonneg hp (gram_nonnegative fp)) (mul_nonneg ht (gram_nonnegative ft)))
    (mul_nonneg hk (gram_nonnegative kap)))

theorem majorant_continuous (p : Parameters) (k : Frequency) (dt : ℝ)
    (fp ft : Fin 3 → PhaseL2) (kap : Fin 3 → PhaseVector) :
    Continuous (fun time : ℝ => majorant p k (path fp (time/dt))
      (path ft (time/dt)) (path kap (time/dt))) := by
  dsimp only [majorant, path]
  fun_prop

theorem majorant_integral (p : Parameters) (k : Frequency) (dt : ℝ) (positive : 0 < dt)
    (fp ft : Fin 3 → PhaseL2) (kap : Fin 3 → PhaseVector) :
    (∫ time in (0 : ℝ)..dt, majorant p k (path fp (time/dt))
      (path ft (time/dt)) (path kap (time/dt))) = charge p k dt fp ft kap := by
  unfold majorant
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  all_goals try exact Continuous.intervalIntegrable (by dsimp [path]; fun_prop) _ _
  simp only [intervalIntegral.integral_const_mul, physical_norm_square_integral dt positive]
  dsimp only [charge]
  ring

/-- Polynomiality of the actual linear physical equations is retained in
the full functional space, before taking any norm or sampling any test. -/
theorem fullResidual_path (p : Point) (k : Frequency)
    (rate : Fin 3 → X p k) (candidate : Fin 3 → W p k)
    (load : Fin 3 → StrongDual ℝ (V p k)) (theta : ℝ) :
    fullResidual p k (path rate theta) (path candidate theta) (path load theta) =
      path (fun i => fullResidual p k (rate i) (candidate i) (load i)) theta := by
  ext test
  simp only [fullResidual, path, map_sum, map_smul, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, sum_apply, smul_apply, smul_eq_mul]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem fullResidual_path_continuous (p : Point) (k : Frequency)
    (rate : Fin 3 → X p k) (candidate : Fin 3 → W p k)
    (load : Fin 3 → StrongDual ℝ (V p k)) :
    Continuous (fun theta : ℝ =>
      fullResidual p k (path rate theta) (path candidate theta) (path load theta)) := by
  simp_rw [fullResidual_path]
  exact path_continuous _

/-- A general integration step. In a successful source theorem, `fieldBound`
is discharged by `full_norm_square_le` and exact polynomial assembly, and
continuity by `fullResidual_path_continuous`; it is not caller authority. -/
theorem integrated_bound (p : Parameters) (k : Frequency) (dt : ℝ) (positive : 0 < dt)
    (residual : ℝ → StrongDual ℝ (W p.semanticPoint k))
    (continuousResidual : Continuous residual)
    (fp ft : Fin 3 → PhaseL2) (kap : Fin 3 → PhaseVector)
    (fieldBound : ∀ theta : ℝ, ‖residual theta‖^2 ≤
      majorant p k (path fp theta) (path ft theta) (path kap theta)) :
    (∫ time in (0 : ℝ)..dt, ‖residual (time/dt)‖^2) ≤ charge p k dt fp ft kap := by
  rw [← majorant_integral p k dt positive]
  apply intervalIntegral.integral_mono_on positive.le
  · exact Continuous.intervalIntegrable
      ((continuousResidual.comp (continuous_id.div_const dt)).norm.pow 2) _ _
  · exact (majorant_continuous p k dt fp ft kap).intervalIntegrable _ _
  · intro time _
    exact fieldBound (time/dt)

def physicalResidual (p : Parameters) (k : Frequency) (w potential rate potentialRate : Fin 2 → Profile)
    (heightRate eta : PhaseVector) (load : OriginalLoad.Load) : StrongDual ℝ (W p.semanticPoint k) :=
  fullResidual p.semanticPoint k
    (encodeState p.semanticPoint k (inclusion p.semanticPoint k
      (modalVelocity p k rate potentialRate)) heightRate)
    (encodeForm p.semanticPoint k (modalVelocity p k w potential) eta)
    (OriginalLoad.physical p k load)

/-- Polynomial linearity lifts the exact physical field representation to
every point of the cell. All three residual components are retained. -/
theorem physical_path_representation (p : Parameters) (k : Frequency)
    (w potential rate potentialRate : Fin 3 → Fin 2 → Profile)
    (heightRate eta : Fin 3 → PhaseVector) (load : Fin 3 → OriginalLoad.Load)
    (theta : ℝ) (f g : Fin 2 → L2) (xi : PhaseVector) :
    path (fun i => physicalResidual p k (w i) (potential i) (rate i) (potentialRate i)
      (heightRate i) (eta i) (load i)) theta
        (encodeForm p.semanticPoint k (primitiveTest p k f g) xi) =
      inner ℝ (path (fun i => poloidalFields p k (w i) (rate i) (eta i) (load i)) theta)
        (WithLp.toLp 2 f) +
      inner ℝ (path (fun i => transverseFields p k (potential i) (potentialRate i) (load i)) theta)
        (WithLp.toLp 2 g) +
      p.restoring k*inner ℝ (path (fun i => kinematic (w i) (heightRate i)) theta) xi := by
  simp only [path, sum_apply, smul_apply,
    physicalResidual, full_representation, sum_inner, real_inner_smul_left,
    Finset.sum_add_distrib, Finset.mul_sum, smul_eq_mul, mul_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Full all-test, all-time bound for exact polynomial physical equations.
BE/Radau and original affine-load coefficient reconstruction are subsequently
instantiated from the actual owner; no residual columns are submitted here. -/
theorem physical_path_integral_bound (p : Parameters) (k : Frequency)
    (dt : ℝ) (positive : 0 < dt)
    (w potential rate potentialRate : Fin 3 → Fin 2 → Profile)
    (heightRate eta : Fin 3 → PhaseVector) (load : Fin 3 → OriginalLoad.Load) :
    (∫ time in (0 : ℝ)..dt,
      ‖path (fun i => physicalResidual p k (w i) (potential i) (rate i) (potentialRate i)
        (heightRate i) (eta i) (load i)) (time/dt)‖^2) ≤
      charge p k dt
        (fun i => poloidalFields p k (w i) (rate i) (eta i) (load i))
        (fun i => transverseFields p k (potential i) (potentialRate i) (load i))
        (fun i => kinematic (w i) (heightRate i)) := by
  apply integrated_bound p k dt positive _ (path_continuous _) _ _ _
  intro theta
  apply norm_square_le_of_representation
  exact physical_path_representation p k w potential rate potentialRate heightRate eta load theta

/-- Sum over the exact source catalogue. Frequencies outside this prescribed
band and differences from an external force history are not hidden tails. -/
theorem physical_catalogue_integral_bound (p : Parameters) (dt : ℝ) (positive : 0 < dt)
    (w potential rate potentialRate : Fin 3 → Fin 3 → Fin 2 → Profile)
    (heightRate eta : Fin 3 → Fin 3 → PhaseVector)
    (load : Fin 3 → Fin 3 → OriginalLoad.Load) :
    (∫ time in (0 : ℝ)..dt, ∑ mode : Fin 3,
      ‖path (fun i => physicalResidual p (responseBand.frequency mode)
        (w mode i) (potential mode i) (rate mode i) (potentialRate mode i)
        (heightRate mode i) (eta mode i) (load mode i)) (time/dt)‖^2) ≤
      ∑ mode : Fin 3, charge p (responseBand.frequency mode) dt
        (fun i => poloidalFields p (responseBand.frequency mode)
          (w mode i) (rate mode i) (eta mode i) (load mode i))
        (fun i => transverseFields p (responseBand.frequency mode)
          (potential mode i) (potentialRate mode i) (load mode i))
        (fun i => kinematic (w mode i) (heightRate mode i)) := by
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_le_sum (fun mode _ => physical_path_integral_bound p
      (responseBand.frequency mode) dt positive (w mode) (potential mode)
      (rate mode) (potentialRate mode) (heightRate mode) (eta mode) (load mode))
  · intro mode _
    exact Continuous.intervalIntegrable
      (((path_continuous _).comp (continuous_id.div_const dt)).norm.pow 2) _ _

end
end Navier.FreeSurfaceResponse.ResidualCharge
