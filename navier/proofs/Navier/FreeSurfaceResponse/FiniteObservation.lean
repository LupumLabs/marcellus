import Navier.FreeSurfaceResponse.PhysicalScaling
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Original finite pressure and normal-stress observations.

The jets are derivatives of the actual reconstructed polynomial. Physical-time
acceleration is retained before the known finite equation eliminates it. Output
bounds use the explicit energy dual; no pointwise boundary law is inferred.
-/

namespace Navier.FreeSurfaceResponse.FiniteObservation

open Matrix FiniteErrorTransport
open Navier.Semantics FreeSurfaceVertical FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeTraction Reconstruction
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def polynomial {n : ℕ} (W : Velocity n) : Polynomial ℝ :=
  ∑ i, W i • realPolynomial (IntegratedLegendre.basis n i).polynomial

def slope (n : ℕ) (r : ℝ) : Velocity n := fun i =>
  (realPolynomial (IntegratedLegendre.basis n i).polynomial).derivative.eval r

def third (n : ℕ) (r : ℝ) : Velocity n := fun i =>
  (realPolynomial (IntegratedLegendre.basis n i).polynomial).derivative.derivative.derivative.eval r

theorem polynomial_value {n : ℕ} (W : Velocity n) (r : ℝ) :
    (polynomial W).eval r = ∑ i, W i * (IntegratedLegendre.basis n i).profile.value r := by
  simp [polynomial, ClampedPolynomial.profile, Polynomial.eval_finsetSum]

theorem polynomial_slope {n : ℕ} (W : Velocity n) (r : ℝ) :
    (polynomial W).derivative.eval r = slope n r ⬝ᵥ W := by
  simp [polynomial, slope, dotProduct, Polynomial.eval_finsetSum, mul_comm]

theorem polynomial_third {n : ℕ} (W : Velocity n) (r : ℝ) :
    (polynomial W).derivative.derivative.derivative.eval r = third n r ⬝ᵥ W := by
  simp [polynomial, third, dotProduct, Polynomial.eval_finsetSum, mul_comm]

theorem polynomial_value_derivative {n : ℕ} (W : Velocity n) (r : ℝ) :
    HasDerivAt (fun s => (polynomial W).eval s) (slope n r ⬝ᵥ W) r := by
  rw [← polynomial_slope]
  exact (polynomial W).hasDerivAt r

theorem polynomial_second_derivative {n : ℕ} (W : Velocity n) (r : ℝ) :
    HasDerivAt (fun s => (polynomial W).derivative.derivative.eval s)
      (third n r ⬝ᵥ W) r := by
  rw [← polynomial_third]
  exact (polynomial W).derivative.derivative.hasDerivAt r

def row {n : ℕ} (ell : State n) : State n →ₗ[ℝ] ℝ where
  toFun x := ell ⬝ᵥ x
  map_add' x y := dotProduct_add ell x y
  map_smul' a x := by simp [dotProduct_smul, smul_eq_mul]

def slopeCoefficients (n : ℕ) (r : ℝ) : State n := Sum.elim (slope n r) (fun _ => 0)
def thirdCoefficients (n : ℕ) (r : ℝ) : State n := Sum.elim (third n r) (fun _ => 0)

def slopeRow (n : ℕ) (r : ℝ) : State n →ₗ[ℝ] ℝ := row (slopeCoefficients n r)
def thirdRow (n : ℕ) (r : ℝ) : State n →ₗ[ℝ] ℝ := row (thirdCoefficients n r)

theorem slopeRow_eq {n : ℕ} (r : ℝ) (x : State n) :
    slopeRow n r x = (polynomial (x ∘ Sum.inl)).derivative.eval r := by
  rw [polynomial_slope]
  simp [slopeRow, row, slopeCoefficients, dotProduct, Fintype.sum_sum_type]

theorem thirdRow_eq {n : ℕ} (r : ℝ) (x : State n) :
    thirdRow n r x = (polynomial (x ∘ Sum.inl)).derivative.derivative.derivative.eval r := by
  rw [polynomial_third]
  simp [thirdRow, row, thirdCoefficients, dotProduct, Fintype.sum_sum_type]

private theorem slopeRow_scale {n : ℕ} (p : Parameters) (k : Frequency)
    (r : ℝ) (x : State n) :
    slopeRow n r (PhysicalScaling.scale p k x) =
      PhysicalScaling.velocityScale p * slopeRow n r x := by
  simp [slopeRow, row, slopeCoefficients, PhysicalScaling.scale, dotProduct,
    Fintype.sum_sum_type, Finset.mul_sum, mul_left_comm]

private theorem thirdRow_scale {n : ℕ} (p : Parameters) (k : Frequency)
    (r : ℝ) (x : State n) :
    thirdRow n r (PhysicalScaling.scale p k x) =
      PhysicalScaling.velocityScale p * thirdRow n r x := by
  simp [thirdRow, row, thirdCoefficients, PhysicalScaling.scale, dotProduct,
    Fintype.sum_sum_type, Finset.mul_sum, mul_left_comm]

def pressureCoefficients (p : Parameters) (k : Frequency) (n : ℕ) (r : ℝ) : State n :=
  (FiniteGram.relativeSquare p k)⁻¹ • thirdCoefficients n r - slopeCoefficients n r -
    (FiniteGram.relativeSquare p k)⁻¹ •
      ((generator (PhysicalScaling.mass p k n) (PhysicalScaling.strain p k n)
        (PhysicalScaling.top n) (PhysicalScaling.kappa p k))ᵀ *ᵥ slopeCoefficients n r)

def normalStressCoefficients (p : Parameters) (k : Frequency) (n : ℕ) (r : ℝ) : State n :=
  (2 : ℝ) • slopeCoefficients n r - pressureCoefficients p k n r

def pressureRow (p : Parameters) (k : Frequency) (n : ℕ) (r : ℝ) : State n →ₗ[ℝ] ℝ :=
  row (pressureCoefficients p k n r)

def normalStressRow (p : Parameters) (k : Frequency) (n : ℕ) (r : ℝ) : State n →ₗ[ℝ] ℝ :=
  row (normalStressCoefficients p k n r)

def pressureFeed (p : Parameters) (k : Frequency) (n : ℕ) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) : ℝ :=
  -(FiniteGram.relativeSquare p k)⁻¹ * slopeRow n r
    (FiniteEvolution.forcing (PhysicalScaling.mass p k n)
      (PhysicalScaling.force p k n load phase))

def pressure (p : Parameters) (k : Frequency) (n : ℕ) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (x : State n) : ℝ :=
  pressureRow p k n r x + pressureFeed p k n r load phase

def normalStress (p : Parameters) (k : Frequency) (n : ℕ) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (x : State n) : ℝ :=
  normalStressRow p k n r x - pressureFeed p k n r load phase

theorem pressureRow_eq {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ) (x : State n) :
    pressureRow p k n r x =
      (FiniteGram.relativeSquare p k)⁻¹ * thirdRow n r x - slopeRow n r x -
        (FiniteGram.relativeSquare p k)⁻¹ * slopeRow n r
          (generator (PhysicalScaling.mass p k n) (PhysicalScaling.strain p k n)
            (PhysicalScaling.top n) (PhysicalScaling.kappa p k) *ᵥ x) := by
  simp only [pressureRow, pressureCoefficients, row, sub_dotProduct, smul_dotProduct,
    smul_eq_mul, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, slopeRow, thirdRow]
  rfl

theorem normalStressRow_eq {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ) (x : State n) :
    normalStressRow p k n r x = 2 * slopeRow n r x - pressureRow p k n r x := by
  simp [normalStressRow, normalStressCoefficients, row, pressureRow, slopeRow,
    sub_dotProduct, smul_dotProduct, smul_eq_mul]

theorem normalStress_eq {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (x : State n) :
    normalStress p k n r load phase x = 2 * slopeRow n r x - pressure p k n r load phase x := by
  rw [normalStress, normalStressRow_eq, pressure]
  ring

theorem pressure_at_rate {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (y : State n) :
    pressure p k n r load phase (PhysicalScaling.scale p k y) =
      (FiniteGram.relativeSquare p k)⁻¹ *
          (PhysicalScaling.velocityScale p * thirdRow n r y) -
        PhysicalScaling.velocityScale p * slopeRow n r y -
        (FiniteGram.relativeSquare p k)⁻¹ *
          ((PhysicalScaling.clockRate p)⁻¹ *
            (PhysicalScaling.velocityScale p * slopeRow n r (PhysicalScaling.rate p k load phase y))) := by
  have rate := (PhysicalScaling.physical_rate_iff p k load phase y _).mpr
    (PhysicalScaling.rate_original p k load phase y)
  have observed := congrArg (slopeRow n r) rate
  simp only [map_smul, map_add, slopeRow_scale, smul_eq_mul] at observed
  rw [pressure, pressureRow_eq, pressureFeed, thirdRow_scale, slopeRow_scale]
  linear_combination (FiniteGram.relativeSquare p k)⁻¹ * observed

def phaseSlope {n : ℕ} (r : ℝ) (y : Fin 2 → State n) : PhaseVector :=
  WithLp.toLp 2 (fun phase => slopeRow n r (y phase))

def phaseThird {n : ℕ} (r : ℝ) (y : Fin 2 → State n) : PhaseVector :=
  WithLp.toLp 2 (fun phase => thirdRow n r (y phase))

theorem original_pressure_at_rate {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (y : Fin 2 → State n) :
    PressureTransfer.phasePressure p k (phaseSlope r y) (phaseThird r y)
        (phaseSlope r (fun phase => PhysicalScaling.rate p k load phase (y phase))) =
      WithLp.toLp 2 (fun phase => pressure p k n r load phase
        (PhysicalScaling.scale p k (y phase))) := by
  rw [PhysicalScaling.pressure_units]
  apply PiLp.ext
  intro phase
  simpa only [phaseSlope, phaseThird, PiLp.toLp_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul] using (pressure_at_rate p k r load phase (y phase)).symm

theorem original_normalStress_at_rate {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (y : Fin 2 → State n) :
    PressureTransfer.phaseNormalStress p k (phaseSlope r y) (phaseThird r y)
        (phaseSlope r (fun phase => PhysicalScaling.rate p k load phase (y phase))) =
      WithLp.toLp 2 (fun phase => normalStress p k n r load phase
        (PhysicalScaling.scale p k (y phase))) := by
  rw [PhysicalScaling.normalStress_units, original_pressure_at_rate]
  apply PiLp.ext
  intro phase
  simp only [phaseSlope, normalStress, normalStressRow_eq, pressure,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, slopeRow_scale]
  ring

theorem constant_slope_derivative {n : ℕ} (p : Parameters) (k : Frequency)
    (r : ℝ) (load : OriginalLoad.Load) (phase : Fin 2) (t : ℝ) (initial : State n) :
    HasDerivAt (fun s => slopeRow n r (PhysicalScaling.constant p k load phase s initial))
      (slopeRow n r (PhysicalScaling.rate p k load phase
        (PhysicalScaling.constant p k load phase t initial))) t := by
  have coordinate := hasDerivAt_pi.mp
    (PhysicalScaling.constant_derivative p k load phase t initial)
  have result := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (coordinate i).const_mul (slopeCoefficients n r i))
  change HasDerivAt (fun s => ∑ i, slopeCoefficients n r i *
    PhysicalScaling.constant p k load phase s initial i)
    (∑ i, slopeCoefficients n r i * PhysicalScaling.rate p k load phase
      (PhysicalScaling.constant p k load phase t initial) i) t
  exact result

theorem constant_pressure {n : ℕ} (p : Parameters) (k : Frequency)
    (r : ℝ) (load : OriginalLoad.Load) (t : ℝ) (initial : Fin 2 → State n) :
    PressureTransfer.phasePressure p k
        (phaseSlope r (fun phase => PhysicalScaling.constant p k load phase t (initial phase)))
        (phaseThird r (fun phase => PhysicalScaling.constant p k load phase t (initial phase)))
        (WithLp.toLp 2 (fun phase => deriv
          (fun s => slopeRow n r (PhysicalScaling.constant p k load phase s (initial phase))) t)) =
      WithLp.toLp 2 (fun phase => pressure p k n r load phase
        (PhysicalScaling.scale p k (PhysicalScaling.constant p k load phase t (initial phase)))) := by
  have acceleration : WithLp.toLp 2 (fun phase => deriv
      (fun s => slopeRow n r (PhysicalScaling.constant p k load phase s (initial phase))) t) =
      phaseSlope r (fun phase => PhysicalScaling.rate p k load phase
        (PhysicalScaling.constant p k load phase t (initial phase))) := by
    apply PiLp.ext
    intro phase
    exact (constant_slope_derivative p k r load phase t (initial phase)).deriv
  rw [acceleration]
  exact original_pressure_at_rate p k r load _

theorem constant_normalStress {n : ℕ} (p : Parameters) (k : Frequency)
    (r : ℝ) (load : OriginalLoad.Load) (t : ℝ) (initial : Fin 2 → State n) :
    PressureTransfer.phaseNormalStress p k
        (phaseSlope r (fun phase => PhysicalScaling.constant p k load phase t (initial phase)))
        (phaseThird r (fun phase => PhysicalScaling.constant p k load phase t (initial phase)))
        (WithLp.toLp 2 (fun phase => deriv
          (fun s => slopeRow n r (PhysicalScaling.constant p k load phase s (initial phase))) t)) =
      WithLp.toLp 2 (fun phase => normalStress p k n r load phase
        (PhysicalScaling.scale p k (PhysicalScaling.constant p k load phase t (initial phase)))) := by
  have acceleration : WithLp.toLp 2 (fun phase => deriv
      (fun s => slopeRow n r (PhysicalScaling.constant p k load phase s (initial phase))) t) =
      phaseSlope r (fun phase => PhysicalScaling.rate p k load phase
        (PhysicalScaling.constant p k load phase t (initial phase))) := by
    apply PiLp.ext
    intro phase
    exact (constant_slope_derivative p k r load phase t (initial phase)).deriv
  rw [acceleration]
  exact original_normalStress_at_rate p k r load _

theorem pressure_common_load_error {n : ℕ} (p : Parameters) (k : Frequency)
    (r : ℝ) (load : OriginalLoad.Load) (phase : Fin 2) (x y : State n) :
    pressure p k n r load phase x - pressure p k n r load phase y =
      pressureRow p k n r (x - y) := by
  exact common_feedthrough_error (pressureRow p k n r) (pressureFeed p k n r load phase) x y

theorem normalStress_common_load_error {n : ℕ} (p : Parameters) (k : Frequency)
    (r : ℝ) (load : OriginalLoad.Load) (phase : Fin 2) (x y : State n) :
    normalStress p k n r load phase x - normalStress p k n r load phase y =
      normalStressRow p k n r (x - y) := by
  simpa only [normalStress, sub_eq_add_neg] using
    common_feedthrough_error (normalStressRow p k n r) (-pressureFeed p k n r load phase) x y

theorem same_state_unequal_loads {n : ℕ} (p : Parameters) (k : Frequency)
    (r : ℝ) (first second : OriginalLoad.Load) (phase : Fin 2) (x : State n) :
    pressure p k n r second phase x - pressure p k n r first phase x =
        pressureFeed p k n r second phase - pressureFeed p k n r first phase ∧
      normalStress p k n r second phase x - normalStress p k n r first phase x =
        -(pressureFeed p k n r second phase - pressureFeed p k n r first phase) := by
  constructor <;> simp only [pressure, normalStress] <;> ring

private theorem pairing_symmetric {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (x y : State n) :
    energyPair M kappa x y = energyPair M kappa y x := by
  have symmetric := energyMatrix_symmetric M kappa
    (Matrix.isHermitian_iff_isSymm.mp mass.isHermitian)
  unfold energyPair
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, symmetric, dotProduct_comm]

@[implicit_reducible]
private def pairingCore {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (positive : 0 < kappa) :
    PreInnerProductSpace.Core ℝ (State n) where
  inner := energyPair M kappa
  conj_inner_symm x y := by
    change energyPair M kappa y x = energyPair M kappa x y
    exact pairing_symmetric M kappa mass y x
  re_inner_nonneg x := by
    change 0 ≤ energyPair M kappa x x
    simpa [energyPair] using
      (energyMatrix_positive M kappa mass positive).posSemidef.dotProduct_mulVec_nonneg x
  add_left x y z := by simp [energyPair, add_dotProduct]
  smul_left x y a := by simp [energyPair, smul_dotProduct, smul_eq_mul]

private theorem pairing_cauchy {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (positive : 0 < kappa) (x y : State n) :
    |energyPair M kappa x y| ≤ energyNorm M kappa x * energyNorm M kappa y := by
  -- This local pre-inner core constructs no norm on the coordinate type.
  letI : PreInnerProductSpace.Core ℝ (State n) := pairingCore M kappa mass positive
  have bound := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℝ) (F := State n) x y
  change ‖energyPair M kappa x y‖ * ‖energyPair M kappa y x‖ ≤
    energyPair M kappa x x * energyPair M kappa y y at bound
  rw [Real.norm_eq_abs, Real.norm_eq_abs, pairing_symmetric M kappa mass y x,
    ← energyNorm_square M kappa mass positive x,
    ← energyNorm_square M kappa mass positive y] at bound
  have squared : |energyPair M kappa x y| ^ 2 ≤
      (energyNorm M kappa x * energyNorm M kappa y) ^ 2 := by
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using bound
  nlinarith [abs_nonneg (energyPair M kappa x y),
    mul_nonneg (energyNorm_nonnegative M kappa x) (energyNorm_nonnegative M kappa y)]

private def representative {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (ell : State n) : State n :=
  Sum.elim (M⁻¹ *ᵥ (ell ∘ Sum.inl)) (fun _ => kappa * ell (Sum.inr ()))

private theorem representative_pair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (positive : 0 < kappa) (ell x : State n) :
    energyPair M kappa (representative M kappa ell) x = ell ⬝ᵥ x := by
  letI : Invertible M := mass.isUnit.invertible
  have inverse : M *ᵥ (M⁻¹ *ᵥ (ell ∘ Sum.inl)) = ell ∘ Sum.inl := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have velocity : representative M kappa ell ∘ Sum.inl = M⁻¹ *ᵥ (ell ∘ Sum.inl) := by
    funext i
    rfl
  rw [pairing_symmetric M kappa mass, energy_pair_eq, velocity, inverse]
  change (x ∘ Sum.inl) ⬝ᵥ (ell ∘ Sum.inl) +
    kappa⁻¹ * x (Sum.inr ()) * (kappa * ell (Sum.inr ())) = ell ⬝ᵥ x
  have split : ell ⬝ᵥ x =
      (ell ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) + ell (Sum.inr ()) * x (Sum.inr ()) := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [split, dotProduct_comm (x ∘ Sum.inl)]
  congr 1
  calc
    _ = kappa⁻¹ * kappa * (ell (Sum.inr ()) * x (Sum.inr ())) := by ring
    _ = _ := by rw [inv_mul_cancel₀ positive.ne', one_mul]

private theorem representative_energy {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (kappa : ℝ) (mass : M.PosDef) (positive : 0 < kappa) (ell : State n) :
    energyPair M kappa (representative M kappa ell) (representative M kappa ell) =
      (ell ∘ Sum.inl) ⬝ᵥ (M⁻¹ *ᵥ (ell ∘ Sum.inl)) + kappa * ell (Sum.inr ()) ^ 2 := by
  rw [representative_pair M kappa mass positive]
  simp only [representative, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Fintype.sum_unique, Function.comp_apply]
  ring

def dualNorm {n : ℕ} (p : Parameters) (k : Frequency) (ell : State n) : ℝ :=
  Real.sqrt ((ell ∘ Sum.inl) ⬝ᵥ
    ((PhysicalScaling.mass p k n)⁻¹ *ᵥ (ell ∘ Sum.inl)) +
      PhysicalScaling.kappa p k * ell (Sum.inr ()) ^ 2)

theorem dualNorm_nonnegative {n : ℕ} (p : Parameters) (k : Frequency) (ell : State n) :
    0 ≤ dualNorm p k ell := Real.sqrt_nonneg _

theorem row_energy_bound {n : ℕ} (p : Parameters) (k : Frequency) (ell x : State n) :
    |row ell x| ≤ dualNorm p k ell *
      energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k) x := by
  have bound := pairing_cauchy (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k)
    (PhysicalScaling.mass_positive p k n) (PhysicalScaling.kappa_positive p k)
    (representative (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k) ell) x
  rw [representative_pair _ _ (PhysicalScaling.mass_positive p k n)
    (PhysicalScaling.kappa_positive p k)] at bound
  have dual : energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k)
      (representative (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k) ell) =
      dualNorm p k ell := by
    unfold energyNorm
    rw [representative_energy _ _ (PhysicalScaling.mass_positive p k n)
      (PhysicalScaling.kappa_positive p k)]
    rfl
  change |ell ⬝ᵥ x| ≤ dualNorm p k ell *
    energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k) x
  rw [dual] at bound
  exact bound

theorem dualNorm_zero {n : ℕ} (p : Parameters) (k : Frequency) :
    dualNorm p k (0 : State n) = 0 := by simp [dualNorm]

def pressureBound (p : Parameters) (k : Frequency) (n : ℕ) (r : ℝ) : ℝ :=
  dualNorm p k (pressureCoefficients p k n r)

def normalStressBound (p : Parameters) (k : Frequency) (n : ℕ) (r : ℝ) : ℝ :=
  dualNorm p k (normalStressCoefficients p k n r)

theorem pressure_energy_bound {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ) (x : State n) :
    |pressureRow p k n r x| ≤ pressureBound p k n r *
      energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k) x :=
  row_energy_bound p k (pressureCoefficients p k n r) x

theorem normalStress_energy_bound {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (x : State n) :
    |normalStressRow p k n r x| ≤ normalStressBound p k n r *
      energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k) x :=
  row_energy_bound p k (normalStressCoefficients p k n r) x

theorem pressure_error_bound {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (x y : State n) :
    |pressure p k n r load phase x - pressure p k n r load phase y| ≤
      pressureBound p k n r * energyNorm (PhysicalScaling.mass p k n)
        (PhysicalScaling.kappa p k) (x - y) := by
  rw [pressure_common_load_error]
  exact pressure_energy_bound p k r (x - y)

theorem normalStress_error_bound {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (x y : State n) :
    |normalStress p k n r load phase x - normalStress p k n r load phase y| ≤
      normalStressBound p k n r * energyNorm (PhysicalScaling.mass p k n)
        (PhysicalScaling.kappa p k) (x - y) := by
  rw [normalStress_common_load_error]
  exact normalStress_energy_bound p k r (x - y)

theorem two_outputs_enclosed {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (load : OriginalLoad.Load) (phase : Fin 2) (x y : State n)
    (R pLower pUpper tLower tUpper : ℝ)
    (stateError : energyNorm (PhysicalScaling.mass p k n) (PhysicalScaling.kappa p k) (x - y) ≤ R)
    (pressureCenter : pLower ≤ pressure p k n r load phase y ∧
      pressure p k n r load phase y ≤ pUpper)
    (stressCenter : tLower ≤ normalStress p k n r load phase y ∧
      normalStress p k n r load phase y ≤ tUpper) :
    (pLower - pressureBound p k n r * R ≤ pressure p k n r load phase x ∧
      pressure p k n r load phase x ≤ pUpper + pressureBound p k n r * R) ∧
    (tLower - normalStressBound p k n r * R ≤ normalStress p k n r load phase x ∧
      normalStress p k n r load phase x ≤ tUpper + normalStressBound p k n r * R) := by
  have pressureEstimate := (pressure_error_bound p k r load phase x y).trans
    (mul_le_mul_of_nonneg_left stateError
      (dualNorm_nonnegative p k (pressureCoefficients p k n r)))
  have stressEstimate := (normalStress_error_bound p k r load phase x y).trans
    (mul_le_mul_of_nonneg_left stateError
      (dualNorm_nonnegative p k (normalStressCoefficients p k n r)))
  obtain ⟨pressureLeft, pressureRight⟩ := abs_le.mp pressureEstimate
  obtain ⟨stressLeft, stressRight⟩ := abs_le.mp stressEstimate
  exact ⟨⟨by linarith [pressureCenter.1], by linarith [pressureCenter.2]⟩,
    ⟨by linarith [stressCenter.1], by linarith [stressCenter.2]⟩⟩

namespace Examples

abbrev parameters := PhysicalScaling.Examples.parameters
abbrev direction := PhysicalScaling.Examples.direction
abbrev load := PhysicalScaling.Examples.load

private theorem physical_mass_one :
    PhysicalScaling.physicalMass parameters direction 1 = fun _ _ => (61/50 : ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  change massEntry parameters direction beta0 beta0 = _
  have known := initial_mass parameters direction 0 0
  norm_num [initialBasis, parameters, direction, PhysicalScaling.Examples.parameters,
    PhysicalScaling.Examples.direction, Parameters.waveSquare,
    FreeSurfaceModeFamily.waveSquare] at known
  exact known

private theorem physical_strain_one :
    PhysicalScaling.physicalStrain parameters direction 1 = fun _ _ => (26003/120 : ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  change strainEntry parameters direction beta0 beta0 = _
  have known := initial_strain parameters direction 0 0
  norm_num [initialBasis, parameters, direction, PhysicalScaling.Examples.parameters,
    PhysicalScaling.Examples.direction, Parameters.waveSquare,
    FreeSurfaceModeFamily.waveSquare] at known
  exact known

theorem actual_one_basis_entries :
    PhysicalScaling.physicalMass parameters direction 1 = (fun _ _ => (61/50 : ℝ)) ∧
      PhysicalScaling.physicalStrain parameters direction 1 = (fun _ _ => (26003/120 : ℝ)) :=
  ⟨physical_mass_one, physical_strain_one⟩

private theorem force_one (phase : Fin 2) :
    PhysicalScaling.force parameters direction 1 load phase 0 =
      (![-9/50, 137/50] : Fin 2 → ℝ) phase := by
  fin_cases phase
  all_goals norm_num [PhysicalScaling.force, PhysicalScaling.top, PhysicalScaling.slope,
    parameters, direction, load, PhysicalScaling.Examples.parameters,
    PhysicalScaling.Examples.direction, PhysicalScaling.Examples.load,
    PressureTransfer.rotatedLoad, longitudinalShear, wave, phaseTurn_apply,
    Parameters.waveNumber, FreeSurfaceModeFamily.waveNumber, FreeSurfaceModeFamily.waveSquare,
    IntegratedLegendre.basis, IntegratedLegendre.poloidal, beta0, Profile.top,
    ClampedPolynomial.profile, realPolynomial, Fin.sum_univ_two]

private theorem rate_one (phase : Fin 2) :
    PhysicalScaling.rate parameters direction load phase (0 : State 1) (Sum.inl 0) =
      (![-9/61, 137/61] : Fin 2 → ℝ) phase := by
  have equation := (PhysicalScaling.rate_original parameters direction load phase (0 : State 1)).1
  rw [physical_mass_one] at equation
  have coordinate := congrFun equation 0
  have scalar : (61/50 : ℝ) *
      PhysicalScaling.rate parameters direction load phase (0 : State 1) (Sum.inl 0) =
      (![-9/50, 137/50] : Fin 2 → ℝ) phase := by
    simpa [Matrix.mulVec, dotProduct, Function.comp_def, force_one] using coordinate
  fin_cases phase <;> norm_num at scalar ⊢ <;> linarith

private theorem slope_one (x : State 1) : slopeRow 1 1 x = 2 * x (Sum.inl 0) := by
  norm_num [slopeRow, row, slopeCoefficients, slope, dotProduct, Fintype.sum_sum_type,
    IntegratedLegendre.basis, IntegratedLegendre.poloidal,
    beta0, realPolynomial]

private theorem slope_half (x : State 1) : slopeRow 1 (1/2) x = x (Sum.inl 0) := by
  norm_num [slopeRow, row, slopeCoefficients, slope, dotProduct, Fintype.sum_sum_type,
    IntegratedLegendre.basis, IntegratedLegendre.poloidal,
    beta0, realPolynomial]

private theorem third_one (r : ℝ) (x : State 1) : thirdRow 1 r x = 0 := by
  simp [thirdRow, row, thirdCoefficients, third, dotProduct, Fintype.sum_sum_type,
    IntegratedLegendre.basis, IntegratedLegendre.poloidal,
    beta0, realPolynomial]

def moving : State 1 := Sum.elim (fun _ => 1) (fun _ => 0)

private theorem moving_rate (source : OriginalLoad.Load) (phase : Fin 2) :
    (61/50 : ℝ) * PhysicalScaling.rate parameters direction source phase moving (Sum.inl 0) =
      -26003/120 + PhysicalScaling.force parameters direction 1 source phase 0 := by
  have equation := (PhysicalScaling.rate_original parameters direction source phase moving).1
  rw [physical_mass_one, physical_strain_one] at equation
  have coordinate := congrFun equation 0
  norm_num [Matrix.mulVec, dotProduct, moving] at coordinate ⊢
  exact coordinate

private theorem moving_rate_load (phase : Fin 2) :
    PhysicalScaling.rate parameters direction load phase moving (Sum.inl 0) =
      (![-130123/732, -128371/732] : Fin 2 → ℝ) phase := by
  have scalar := moving_rate load phase
  rw [force_one] at scalar
  fin_cases phase <;> norm_num at scalar ⊢ <;> linarith

private theorem moving_rate_second :
    PhysicalScaling.rate parameters direction PhysicalScaling.Examples.second 0 moving (Sum.inl 0) =
      (-129523/732 : ℝ) := by
  have scalar := moving_rate PhysicalScaling.Examples.second 0
  have force : PhysicalScaling.force parameters direction 1 PhysicalScaling.Examples.second 0 0 =
      (41/50 : ℝ) := by
    have first := force_one 0
    norm_num at first
    simp only [PhysicalScaling.force, PhysicalScaling.Examples.second,
      PiLp.smul_apply, smul_eq_mul] at first ⊢
    have top : PhysicalScaling.top 1 0 = 1 := by
      norm_num [PhysicalScaling.top, IntegratedLegendre.basis, IntegratedLegendre.poloidal,
        beta0, Profile.top, ClampedPolynomial.profile, realPolynomial]
    rw [top] at first ⊢
    norm_num [load, PhysicalScaling.Examples.load] at first ⊢
    linarith
  rw [force] at scalar
  linarith

private theorem pressure_half (source : OriginalLoad.Load) (phase : Fin 2) (y : State 1) :
    pressure parameters direction 1 (1/2) source phase (PhysicalScaling.scale parameters direction y) =
      -(5/2 : ℝ) * y (Sum.inl 0) - (3/200 : ℝ) *
        PhysicalScaling.rate parameters direction source phase y (Sum.inl 0) := by
  rw [pressure_at_rate, third_one, slope_half, slope_half]
  norm_num [FiniteGram.relativeSquare, PhysicalScaling.velocityScale,
    PhysicalScaling.clockRate, PhysicalScaling.nu, parameters, direction,
    PhysicalScaling.Examples.parameters, PhysicalScaling.Examples.direction,
    Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare]
  ring

theorem nonunit_acceleration (phase : Fin 2) :
    deriv (fun t => slopeRow 1 1
      (PhysicalScaling.constant parameters direction load phase t (0 : State 1))) 0 =
        (![-18/61, 274/61] : Fin 2 → ℝ) phase := by
  rw [(constant_slope_derivative parameters direction 1 load phase 0 (0 : State 1)).deriv,
    PhysicalScaling.constant_zero, slope_one, rate_one]
  fin_cases phase <;> norm_num

theorem acceleration_nonzero_both_phases (phase : Fin 2) :
    deriv (fun t => slopeRow 1 1
      (PhysicalScaling.constant parameters direction load phase t (0 : State 1))) 0 ≠ 0 := by
  rw [nonunit_acceleration]
  fin_cases phase <;> norm_num

theorem nonunit_both_phase_pressure :
    WithLp.toLp 2 (fun phase => pressure parameters direction 1 1 load phase
      (PhysicalScaling.scale parameters direction
        (PhysicalScaling.constant parameters direction load phase 0 (0 : State 1)))) =
      WithLp.toLp 2 (![27/6100, -411/6100] : Fin 2 → ℝ) := by
  rw [← constant_pressure parameters direction 1 load 0 (fun _ => (0 : State 1))]
  apply PiLp.ext
  intro phase
  simp only [PressureTransfer.phasePressure, phaseSlope, phaseThird,
    PhysicalScaling.constant_zero, map_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [nonunit_acceleration]
  fin_cases phase
  all_goals norm_num [parameters, direction,
    PhysicalScaling.Examples.parameters, PhysicalScaling.Examples.direction,
    Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare]

theorem nonunit_both_phase_normalStress :
    WithLp.toLp 2 (fun phase => normalStress parameters direction 1 1 load phase
      (PhysicalScaling.scale parameters direction
        (PhysicalScaling.constant parameters direction load phase 0 (0 : State 1)))) =
      WithLp.toLp 2 (![-27/6100, 411/6100] : Fin 2 → ℝ) := by
  rw [← constant_normalStress parameters direction 1 load 0 (fun _ => (0 : State 1))]
  apply PiLp.ext
  intro phase
  simp only [PressureTransfer.phaseNormalStress, PressureTransfer.phasePressure,
    phaseSlope, phaseThird, PhysicalScaling.constant_zero, map_zero,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [nonunit_acceleration]
  fin_cases phase
  all_goals norm_num [parameters, direction, PhysicalScaling.Examples.parameters,
    PhysicalScaling.Examples.direction, Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare]

theorem nonrest_acceleration (phase : Fin 2) :
    deriv (fun t => slopeRow 1 (1/2)
      (PhysicalScaling.constant parameters direction load phase t moving)) 0 =
        (![-130123/732, -128371/732] : Fin 2 → ℝ) phase := by
  rw [(constant_slope_derivative parameters direction (1/2) load phase 0 moving).deriv,
    PhysicalScaling.constant_zero, slope_half, moving_rate_load]

theorem nonrest_both_phase_pressure :
    WithLp.toLp 2 (fun phase => pressure parameters direction 1 (1/2) load phase
      (PhysicalScaling.scale parameters direction
        (PhysicalScaling.constant parameters direction load phase 0 moving))) =
      WithLp.toLp 2 (![8123/48800, 6371/48800] : Fin 2 → ℝ) := by
  apply PiLp.ext
  intro phase
  change pressure parameters direction 1 (1/2) load phase
    (PhysicalScaling.scale parameters direction
      (PhysicalScaling.constant parameters direction load phase 0 moving)) = _
  rw [PhysicalScaling.constant_zero, pressure_half, moving_rate_load]
  fin_cases phase <;> norm_num [moving]

theorem nonrest_both_phase_normalStress :
    WithLp.toLp 2 (fun phase => normalStress parameters direction 1 (1/2) load phase
      (PhysicalScaling.scale parameters direction
        (PhysicalScaling.constant parameters direction load phase 0 moving))) =
      WithLp.toLp 2 (![235877/48800, 237629/48800] : Fin 2 → ℝ) := by
  apply PiLp.ext
  intro phase
  change normalStress parameters direction 1 (1/2) load phase
    (PhysicalScaling.scale parameters direction
      (PhysicalScaling.constant parameters direction load phase 0 moving)) = _
  rw [PhysicalScaling.constant_zero, normalStress_eq, slopeRow_scale, slope_half,
    pressure_half, moving_rate_load]
  fin_cases phase
  all_goals norm_num [moving, PhysicalScaling.velocityScale, parameters,
    PhysicalScaling.Examples.parameters]

theorem nonrest_unequal_load_feedthrough :
    pressure parameters direction 1 (1/2) PhysicalScaling.Examples.second 0
        (PhysicalScaling.scale parameters direction moving) -
      pressure parameters direction 1 (1/2) load 0 (PhysicalScaling.scale parameters direction moving) =
        (-3/244 : ℝ) ∧
    normalStress parameters direction 1 (1/2) PhysicalScaling.Examples.second 0
        (PhysicalScaling.scale parameters direction moving) -
      normalStress parameters direction 1 (1/2) load 0 (PhysicalScaling.scale parameters direction moving) =
        (3/244 : ℝ) := by
  have pressureDifference : pressure parameters direction 1 (1/2) PhysicalScaling.Examples.second 0
      (PhysicalScaling.scale parameters direction moving) -
      pressure parameters direction 1 (1/2) load 0 (PhysicalScaling.scale parameters direction moving) =
        (-3/244 : ℝ) := by
    rw [pressure_half, pressure_half, moving_rate_second, moving_rate_load]
    norm_num [moving]
  refine ⟨pressureDifference, ?_⟩
  rw [normalStress_eq, normalStress_eq]
  linarith

theorem nonzero_third_jet :
    (polynomial (![0,1] : Velocity 2)).eval (1/2) = (-1/8 : ℝ) ∧
      slope 2 (1/2) ⬝ᵥ (![0,1] : Velocity 2) = (-1/4 : ℝ) ∧
      third 2 (1/2) ⬝ᵥ (![0,1] : Velocity 2) = 6 := by
  norm_num [polynomial, slope, third, dotProduct, Fin.sum_univ_two,
    IntegratedLegendre.basis, IntegratedLegendre.poloidal, beta0, beta1, realPolynomial]

theorem height_dual_nonunit :
    dualNorm parameters direction (Sum.elim (fun _ : Fin 1 => 0) (fun _ : Unit => 1)) =
      Real.sqrt (26904/25) := by
  have restoring := PhysicalScaling.Examples.nonunit_parameters.2.2.2.2.2
  simpa [dualNorm, Function.comp_def] using congrArg Real.sqrt restoring

theorem zero_error {n : ℕ} (p : Parameters) (k : Frequency) (r : ℝ)
    (source : OriginalLoad.Load) (phase : Fin 2) (x : State n) :
    pressure p k n r source phase x - pressure p k n r source phase x = 0 ∧
      normalStress p k n r source phase x - normalStress p k n r source phase x = 0 := by
  constructor <;> simp

theorem changed_load_same_state (x : State 2) :
    PhysicalScaling.force parameters direction 2 load 0 ≠
        PhysicalScaling.force parameters direction 2 PhysicalScaling.Examples.second 0 ∧
      pressure parameters direction 2 1 PhysicalScaling.Examples.second 0 x -
          pressure parameters direction 2 1 load 0 x =
        pressureFeed parameters direction 2 1 PhysicalScaling.Examples.second 0 -
          pressureFeed parameters direction 2 1 load 0 := by
  exact ⟨(PhysicalScaling.Examples.successive_unequal_loads 0 0).1,
    (same_state_unequal_loads parameters direction 1 load PhysicalScaling.Examples.second 0 x).1⟩

end Examples

end
end Navier.FreeSurfaceResponse.FiniteObservation
