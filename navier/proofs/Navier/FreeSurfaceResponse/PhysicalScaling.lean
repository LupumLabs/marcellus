import Navier.FreeSurfaceResponse.FiniteEvolution
import Navier.FreeSurfaceResponse.IntegratedLegendre
import Navier.FreeSurfaceResponse.OriginalLoad
import Navier.FreeSurfaceResponse.PressureTransfer
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! Dimensional finite poloidal dynamics and the diffusive clock.

The original entries, traces and Cartesian load are retained. State scaling
acts on coefficients in the normalized vertical coordinate, not on a physical
domain. No native execution or continuum boundary observation is identified.
-/

namespace Navier.FreeSurfaceResponse.PhysicalScaling

open Matrix FiniteErrorTransport
open Navier.Semantics FreeSurfaceVertical FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeTraction
open Reconstruction
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def nu (p : Parameters) : ℝ := p.physical.1.viscosity / p.physical.1.density
def velocityScale (p : Parameters) : ℝ := p.physical.1.viscosity / p.physical.1.depth
def clockRate (p : Parameters) : ℝ := nu p / p.physical.1.depth ^ 2
def kappa (p : Parameters) (k : Frequency) : ℝ :=
  p.restoring k / (velocityScale p * clockRate p)

abbrev mass (p : Parameters) (k : Frequency) (n : ℕ) :=
  FiniteGram.mass p k (IntegratedLegendre.basis n)
abbrev strain (p : Parameters) (k : Frequency) (n : ℕ) :=
  FiniteGram.strain p k (IntegratedLegendre.basis n)
abbrev physicalMass (p : Parameters) (k : Frequency) (n : ℕ) :=
  FiniteGram.physicalMass p k (IntegratedLegendre.basis n)
abbrev physicalStrain (p : Parameters) (k : Frequency) (n : ℕ) :=
  FiniteGram.physicalStrain p k (IntegratedLegendre.basis n)

def top (n : ℕ) : Velocity n := fun i => (IntegratedLegendre.basis n i).profile.top
def slope (n : ℕ) : Velocity n := fun i => (IntegratedLegendre.basis n i).profile.slope 1

theorem nu_positive (p : Parameters) : 0 < nu p :=
  div_pos p.physical.2.viscosity p.physical.2.density

theorem velocityScale_positive (p : Parameters) : 0 < velocityScale p :=
  div_pos p.physical.2.viscosity p.physical.2.depth

theorem clockRate_positive (p : Parameters) : 0 < clockRate p :=
  div_pos (nu_positive p) (pow_pos p.physical.2.depth 2)

theorem kappa_positive (p : Parameters) (k : Frequency) : 0 < kappa p k :=
  div_pos (p.restoring_pos k) (mul_pos (velocityScale_positive p) (clockRate_positive p))

theorem kappa_formula (p : Parameters) (k : Frequency) :
    kappa p k = p.restoring k * p.physical.1.depth ^ 3 /
      (p.physical.1.density * nu p ^ 2) := by
  have density := p.physical.2.density.ne'
  have viscosity := p.physical.2.viscosity.ne'
  have depth := p.physical.2.depth.ne'
  dsimp [kappa, velocityScale, clockRate, nu]
  field_simp

theorem clock_velocity_scale (p : Parameters) :
    (clockRate p)⁻¹ * velocityScale p = p.physical.1.density * p.physical.1.depth := by
  have density := p.physical.2.density.ne'
  have viscosity := p.physical.2.viscosity.ne'
  have depth := p.physical.2.depth.ne'
  dsimp [velocityScale, clockRate, nu]
  field_simp

theorem clock_height_scale (p : Parameters) (k : Frequency) :
    kappa p k * velocityScale p = (clockRate p)⁻¹ * p.restoring k := by
  have speed := (velocityScale_positive p).ne'
  have clock := (clockRate_positive p).ne'
  dsimp [kappa]
  field_simp

theorem physical_mass_scale (p : Parameters) (k : Frequency) (n : ℕ) :
    physicalMass p k n = (p.physical.1.density * p.physical.1.depth) • mass p k n := by
  change _ = (p.physical.1.density * p.physical.1.depth) •
    ((p.physical.1.density * p.physical.1.depth)⁻¹ • physicalMass p k n)
  rw [smul_smul, mul_inv_cancel₀
    (mul_ne_zero p.physical.2.density.ne' p.physical.2.depth.ne'), one_smul]

theorem physical_strain_scale (p : Parameters) (k : Frequency) (n : ℕ) :
    physicalStrain p k n = velocityScale p • strain p k n := by
  have cancel : velocityScale p * (p.physical.1.depth / p.physical.1.viscosity) = 1 := by
    have depth := p.physical.2.depth.ne'
    have viscosity := p.physical.2.viscosity.ne'
    dsimp [velocityScale]
    field_simp
  change _ = velocityScale p •
    ((p.physical.1.depth / p.physical.1.viscosity) • physicalStrain p k n)
  rw [smul_smul, cancel, one_smul]

theorem mass_positive (p : Parameters) (k : Frequency) (n : ℕ) : (mass p k n).PosDef :=
  IntegratedLegendre.mass_positive p k n

theorem strain_nonnegative (p : Parameters) (k : Frequency) (n : ℕ) :
    (strain p k n).PosSemidef := IntegratedLegendre.strain_nonnegative p k n

theorem physical_mass_positive (p : Parameters) (k : Frequency) (n : ℕ) :
    (physicalMass p k n).PosDef := IntegratedLegendre.physicalMass_positive p k n

theorem physical_strain_nonnegative (p : Parameters) (k : Frequency) (n : ℕ) :
    (physicalStrain p k n).PosSemidef := IntegratedLegendre.physicalStrain_nonnegative p k n

def scale {n : ℕ} (p : Parameters) (k : Frequency) : State n →L[ℝ] State n :=
  ContinuousLinearMap.pi fun i =>
    (Sum.elim (fun _ : Fin n => velocityScale p) (fun _ : Unit => p.restoring k) i) •
      (ContinuousLinearMap.proj i : State n →L[ℝ] ℝ)

def unscale {n : ℕ} (p : Parameters) (k : Frequency) : State n →L[ℝ] State n :=
  ContinuousLinearMap.pi fun i =>
    (Sum.elim (fun _ : Fin n => (velocityScale p)⁻¹) (fun _ : Unit => (p.restoring k)⁻¹) i) •
      (ContinuousLinearMap.proj i : State n →L[ℝ] ℝ)

theorem scale_velocity {n : ℕ} (p : Parameters) (k : Frequency) (y : State n) :
    scale p k y ∘ Sum.inl = velocityScale p • (y ∘ Sum.inl) := by
  funext i
  rfl

theorem scale_height {n : ℕ} (p : Parameters) (k : Frequency) (y : State n) :
    scale p k y (Sum.inr ()) = p.restoring k * y (Sum.inr ()) := rfl

theorem unscale_scale {n : ℕ} (p : Parameters) (k : Frequency) (y : State n) :
    unscale p k (scale p k y) = y := by
  funext i
  cases i <;> simp [scale, unscale, (velocityScale_positive p).ne',
    (p.restoring_pos k).ne']

theorem scale_unscale {n : ℕ} (p : Parameters) (k : Frequency) (y : State n) :
    scale p k (unscale p k y) = y := by
  funext i
  cases i <;> simp [scale, unscale, (velocityScale_positive p).ne',
    (p.restoring_pos k).ne']

def physicalVelocity {n : ℕ} (p : Parameters) (k : Frequency)
    (W : Velocity n) (phase : Fin 2) : V p.semanticPoint k :=
  ∑ i, W i • phaseVelocity p k (IntegratedLegendre.basis n i).profile zeroProfile.profile phase

theorem normal_trace {n : ℕ} (p : Parameters) (k : Frequency)
    (W : Velocity n) (phase : Fin 2) :
    normalVelocityTrace p.semanticPoint k (physicalVelocity p k W phase) =
      (top n ⬝ᵥ W) • phaseUnit phase := by
  simp only [physicalVelocity, map_sum, map_smul, OriginalLoad.phaseVelocity_normal_trace,
    smul_smul, ← Finset.sum_smul]
  congr 1
  unfold dotProduct top
  apply Finset.sum_congr rfl
  intro i inside
  ring

def force (p : Parameters) (k : Frequency) (n : ℕ)
    (load : OriginalLoad.Load) (phase : Fin 2) : Velocity n := fun i =>
  top n i * load.normal phase +
    slope n i / (p.waveNumber k * p.physical.1.depth) *
      PressureTransfer.rotatedLoad p k load.shear phase

theorem original_force (p : Parameters) (k : Frequency) (n : ℕ)
    (load : OriginalLoad.Load) (phase : Fin 2) (i : Fin n) :
    OriginalLoad.physical p k load
        (phaseVelocity p k (IntegratedLegendre.basis n i).profile zeroProfile.profile phase) =
      force p k n load phase i := by
  rw [OriginalLoad.poloidal_basis_action, PressureTransfer.poloidalForce_rotated]
  simp only [force, top, slope, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

def physicalRate {n : ℕ} (p : Parameters) (k : Frequency)
    (load : OriginalLoad.Load) (phase : Fin 2) (y rate : State n) : Prop :=
  physicalMass p k n *ᵥ (rate ∘ Sum.inl) =
      -(physicalStrain p k n *ᵥ (y ∘ Sum.inl)) -
        (p.restoring k * y (Sum.inr ())) • top n + force p k n load phase ∧
    rate (Sum.inr ()) = top n ⬝ᵥ (y ∘ Sum.inl)

private theorem scaled_mass_rate {n : ℕ} (p : Parameters) (k : Frequency) (rate : State n) :
    mass p k n *ᵥ (((clockRate p)⁻¹ • scale p k rate) ∘ Sum.inl) =
      physicalMass p k n *ᵥ (rate ∘ Sum.inl) := by
  have velocity : ((clockRate p)⁻¹ • scale p k rate) ∘ Sum.inl =
      (p.physical.1.density * p.physical.1.depth) • (rate ∘ Sum.inl) := by
    funext i
    change (clockRate p)⁻¹ * (velocityScale p * rate (Sum.inl i)) = _
    rw [← mul_assoc, clock_velocity_scale]
    rfl
  rw [velocity, Matrix.mulVec_smul, physical_mass_scale, Matrix.smul_mulVec]

private theorem scaled_strain {n : ℕ} (p : Parameters) (k : Frequency) (y : State n) :
    strain p k n *ᵥ (scale p k y ∘ Sum.inl) =
      physicalStrain p k n *ᵥ (y ∘ Sum.inl) := by
  rw [scale_velocity, Matrix.mulVec_smul, physical_strain_scale, Matrix.smul_mulVec]

private theorem scaled_kinematic {n : ℕ} (p : Parameters) (k : Frequency)
    (y rate : State n) :
    ((clockRate p)⁻¹ • scale p k rate) (Sum.inr ()) =
        kappa p k * (top n ⬝ᵥ (scale p k y ∘ Sum.inl)) ↔
      rate (Sum.inr ()) = top n ⬝ᵥ (y ∘ Sum.inl) := by
  rw [scale_velocity, dotProduct_smul]
  change (clockRate p)⁻¹ * (p.restoring k * rate (Sum.inr ())) =
      kappa p k * (velocityScale p * (top n ⬝ᵥ (y ∘ Sum.inl))) ↔ _
  rw [← mul_assoc, ← mul_assoc, clock_height_scale]
  constructor
  · intro equality
    exact mul_left_cancel₀
      (mul_ne_zero (inv_ne_zero (clockRate_positive p).ne') (p.restoring_pos k).ne') equality
  · intro equality
    exact congrArg (fun a => ((clockRate p)⁻¹ * p.restoring k) * a) equality

theorem physical_rate_iff {n : ℕ} (p : Parameters) (k : Frequency)
    (load : OriginalLoad.Load) (phase : Fin 2) (y rate : State n) :
    (clockRate p)⁻¹ • scale p k rate =
        generator (mass p k n) (strain p k n) (top n) (kappa p k) *ᵥ scale p k y +
          FiniteEvolution.forcing (mass p k n) (force p k n load phase) ↔
      physicalRate p k load phase y rate := by
  rw [FiniteEvolution.original_rate_iff _ _ _ _ (mass_positive p k n)]
  rw [scaled_mass_rate, scaled_strain, scale_height, scaled_kinematic]
  rfl

def rate {n : ℕ} (p : Parameters) (k : Frequency) (load : OriginalLoad.Load)
    (phase : Fin 2) (y : State n) : State n :=
  clockRate p • unscale p k
    (generator (mass p k n) (strain p k n) (top n) (kappa p k) *ᵥ scale p k y +
      FiniteEvolution.forcing (mass p k n) (force p k n load phase))

theorem rate_original {n : ℕ} (p : Parameters) (k : Frequency) (load : OriginalLoad.Load)
    (phase : Fin 2) (y : State n) : physicalRate p k load phase y (rate p k load phase y) := by
  apply (physical_rate_iff p k load phase y _).mp
  simp only [rate, map_smul, scale_unscale, smul_smul,
    inv_mul_cancel₀ (clockRate_positive p).ne', one_smul]

theorem scaled_derivative {n : ℕ} (p : Parameters) (k : Frequency)
    (y : ℝ → State n) (r : State n) (tau : ℝ)
    (derivative : HasDerivAt y r (tau / clockRate p)) :
    HasDerivAt (fun s => scale p k (y (s / clockRate p)))
      ((clockRate p)⁻¹ • scale p k r) tau := by
  apply hasDerivAt_pi.mpr
  intro i
  let a := Sum.elim (fun _ : Fin n => velocityScale p) (fun _ : Unit => p.restoring k) i
  have coordinate := (hasDerivAt_pi.mp derivative i).scomp tau
    ((hasDerivAt_id tau).div_const (clockRate p))
  have scaled := coordinate.const_mul a
  change HasDerivAt (fun s => a * y (s / clockRate p) i)
    (a * ((1 / clockRate p) * r i)) tau at scaled
  change HasDerivAt (fun s => a * y (s / clockRate p) i)
    ((clockRate p)⁻¹ * (a * r i)) tau
  convert scaled using 1
  rw [one_div]
  ring

theorem unscaled_derivative {n : ℕ} (p : Parameters) (k : Frequency)
    (u : ℝ → State n) (r : State n) (t : ℝ)
    (derivative : HasDerivAt u r (clockRate p * t)) :
    HasDerivAt (fun s => unscale p k (u (clockRate p * s)))
      (clockRate p • unscale p k r) t := by
  apply hasDerivAt_pi.mpr
  intro i
  let a := Sum.elim (fun _ : Fin n => (velocityScale p)⁻¹)
    (fun _ : Unit => (p.restoring k)⁻¹) i
  have coordinate := (hasDerivAt_pi.mp derivative i).scomp t
    (hasDerivAt_const_mul (clockRate p))
  have scaled := coordinate.const_mul a
  change HasDerivAt (fun s => a * u (clockRate p * s) i)
    (a * (clockRate p * r i)) t at scaled
  change HasDerivAt (fun s => a * u (clockRate p * s) i)
    (clockRate p * (a * r i)) t
  convert scaled using 1
  ring

def constant {n : ℕ} (p : Parameters) (k : Frequency) (load : OriginalLoad.Load)
    (phase : Fin 2) (t : ℝ) (initial : State n) : State n :=
  unscale p k (FiniteEvolution.constant (mass p k n) (strain p k n) (top n)
    (kappa p k) (force p k n load phase) (clockRate p * t) (scale p k initial))

theorem constant_zero {n : ℕ} (p : Parameters) (k : Frequency) (load : OriginalLoad.Load)
    (phase : Fin 2) (initial : State n) : constant p k load phase 0 initial = initial := by
  simp only [constant, mul_zero, FiniteEvolution.constant_zero, unscale_scale]

theorem constant_derivative {n : ℕ} (p : Parameters) (k : Frequency)
    (load : OriginalLoad.Load) (phase : Fin 2) (t : ℝ) (initial : State n) :
    HasDerivAt (fun s => constant p k load phase s initial)
      (rate p k load phase (constant p k load phase t initial)) t := by
  have derivative := unscaled_derivative p k _ _ t
    (FiniteEvolution.constant_derivative (mass p k n) (strain p k n) (top n)
      (kappa p k) (force p k n load phase) (clockRate p * t) (scale p k initial))
  simpa only [constant, rate, scale_unscale] using derivative

theorem constant_original_equations {n : ℕ} (p : Parameters) (k : Frequency)
    (load : OriginalLoad.Load) (phase : Fin 2) (t : ℝ) (initial : State n) :
    physicalRate p k load phase (constant p k load phase t initial)
      (deriv (fun s => constant p k load phase s initial) t) := by
  rw [(constant_derivative p k load phase t initial).deriv]
  exact rate_original p k load phase _

private theorem inverse_clock_Icc (p : Parameters) (T tau : ℝ)
    (inside : tau ∈ Set.Icc 0 (clockRate p * T)) : tau / clockRate p ∈ Set.Icc 0 T := by
  constructor
  · exact div_nonneg inside.1 (clockRate_positive p).le
  · exact (div_le_iff₀ (clockRate_positive p)).mpr (by simpa only [mul_comm] using inside.2)

private theorem inverse_clock_Ioo (p : Parameters) (T tau : ℝ)
    (inside : tau ∈ Set.Ioo 0 (clockRate p * T)) : tau / clockRate p ∈ Set.Ioo 0 T := by
  constructor
  · exact div_pos inside.1 (clockRate_positive p)
  · exact (div_lt_iff₀ (clockRate_positive p)).mpr (by simpa only [mul_comm] using inside.2)

theorem constant_unique_on {n : ℕ} (p : Parameters) (k : Frequency)
    (load : OriginalLoad.Load) (phase : Fin 2) (T : ℝ) (forward : 0 ≤ T)
    (initial : State n) (y : ℝ → State n) (r : ℝ → State n)
    (continuous : ContinuousOn y (Set.Icc 0 T))
    (derivative : ∀ t ∈ Set.Ioo 0 T, HasDerivAt y (r t) t)
    (equation : ∀ t ∈ Set.Ioo 0 T, physicalRate p k load phase (y t) (r t))
    (initialValue : y 0 = initial) :
    Set.EqOn y (fun t => constant p k load phase t initial) (Set.Icc 0 T) := by
  let z : ℝ → State n := fun tau => scale p k (y (tau / clockRate p))
  let zRate : ℝ → State n := fun tau => (clockRate p)⁻¹ • scale p k (r (tau / clockRate p))
  have divided : Continuous (fun tau : ℝ => tau / clockRate p) := continuous_id.div_const _
  have zContinuous : ContinuousOn z (Set.Icc 0 (clockRate p * T)) :=
    (scale p k).continuous.comp_continuousOn
      (continuous.comp divided.continuousOn (fun tau inside => inverse_clock_Icc p T tau inside))
  have zDerivative : ∀ tau ∈ Set.Ioo 0 (clockRate p * T), HasDerivAt z (zRate tau) tau := by
    intro tau inside
    exact scaled_derivative p k y _ tau
      (derivative _ (inverse_clock_Ioo p T tau inside))
  have zEquation : ∀ tau ∈ Set.Ioo 0 (clockRate p * T),
      mass p k n *ᵥ (zRate tau ∘ Sum.inl) =
          -(strain p k n *ᵥ (z tau ∘ Sum.inl)) - z tau (Sum.inr ()) • top n +
            force p k n load phase ∧
        zRate tau (Sum.inr ()) = kappa p k * (top n ⬝ᵥ (z tau ∘ Sum.inl)) := by
    intro tau inside
    apply (FiniteEvolution.original_rate_iff _ _ _ _ (mass_positive p k n) _ _ _).mp
    exact (physical_rate_iff p k load phase _ _).mpr
      (equation _ (inverse_clock_Ioo p T tau inside))
  have zInitial : z 0 = scale p k initial := by
    dsimp [z]
    rw [zero_div, initialValue]
  have unique := FiniteEvolution.constant_unique_on (mass p k n) (strain p k n) (top n)
    (kappa p k) (mass_positive p k n) (strain_nonnegative p k n) (kappa_positive p k)
    (force p k n load phase) (clockRate p * T)
    (mul_nonneg (clockRate_positive p).le forward) (scale p k initial) z zRate
    zContinuous zDerivative zEquation zInitial
  intro t inside
  have scaledInside : clockRate p * t ∈ Set.Icc 0 (clockRate p * T) :=
    ⟨mul_nonneg (clockRate_positive p).le inside.1,
      mul_le_mul_of_nonneg_left inside.2 (clockRate_positive p).le⟩
  have equality := congrArg (unscale p k) (unique scaledInside)
  have cancel : (clockRate p * t) / clockRate p = t := by
    field_simp [(clockRate_positive p).ne']
  simpa only [z, cancel, unscale_scale, constant] using equality

theorem two_loads {n : ℕ} (p : Parameters) (k : Frequency)
    (first second : OriginalLoad.Load) (phase : Fin 2) (t s : ℝ) (initial : State n) :
    constant p k second phase s (constant p k first phase t initial) =
      unscale p k (FiniteEvolution.history (mass p k n) (strain p k n) (top n) (kappa p k)
        (fun j => if j = 0 then clockRate p * t else clockRate p * s)
        (fun j => if j = 0 then force p k n first phase else force p k n second phase)
        (scale p k initial) 2) := by
  simp [FiniteEvolution.history, constant, scale_unscale]

theorem pressure_units (p : Parameters) (k : Frequency) (wr wrrr wrt : PhaseVector) :
    PressureTransfer.phasePressure p k wr wrrr wrt =
      (FiniteGram.relativeSquare p k)⁻¹ • (velocityScale p • wrrr) -
        velocityScale p • wr -
          (FiniteGram.relativeSquare p k)⁻¹ •
            ((clockRate p)⁻¹ • (velocityScale p • wrt)) := by
  apply PiLp.ext
  intro phase
  have depth := p.physical.2.depth.ne'
  have viscosity := p.physical.2.viscosity.ne'
  have density := p.physical.2.density.ne'
  have wave := (FiniteGram.waveSquare_positive p k).ne'
  simp only [PressureTransfer.phasePressure, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  dsimp [velocityScale, clockRate, nu, FiniteGram.relativeSquare]
  field_simp

theorem normalStress_units (p : Parameters) (k : Frequency) (wr wrrr wrt : PhaseVector) :
    PressureTransfer.phaseNormalStress p k wr wrrr wrt =
      (2 : ℝ) • (velocityScale p • wr) - PressureTransfer.phasePressure p k wr wrrr wrt := by
  apply PiLp.ext
  intro phase
  simp only [PressureTransfer.phaseNormalStress, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, velocityScale]
  ring

namespace Examples

def parameters : Parameters where
  physical := ⟨{depth := 2, density := 3, viscosity := 5, gravity := 7, surfaceTension := 11},
    by constructor <;> norm_num⟩
  fundamental := 2
  fundamental_pos := by norm_num

def direction : Frequency where
  wavevector := ![3,4]
  nonzero := by
    intro zero
    have first := congrFun zero 0
    norm_num at first

def load : OriginalLoad.Load where
  normal := WithLp.toLp 2 ![1,2]
  shear := ![WithLp.toLp 2 ![3,5], WithLp.toLp 2 ![7,11]]

def second : OriginalLoad.Load where
  normal := (2 : ℝ) • load.normal
  shear := load.shear

def initial : State 2 := Sum.elim ![1,-1] (fun _ => 2)

theorem T0 (phase : Fin 2) : constant parameters direction load phase 0 initial = initial :=
  constant_zero parameters direction load phase initial

theorem nonunit_parameters :
    parameters.waveNumber direction = 10 ∧
    parameters.restoring direction = 1121 ∧
    nu parameters = 5/3 ∧ velocityScale parameters = 5/2 ∧
    clockRate parameters = 5/12 ∧ kappa parameters direction = 26904/25 := by
  norm_num [parameters, direction, Parameters.waveNumber, Parameters.waveSquare,
    Parameters.restoring, FreeSurfaceModeFamily.waveNumber, FreeSurfaceModeFamily.waveSquare,
    nu, velocityScale, clockRate, kappa]

theorem nonaxisaligned_forcing (i phase : Fin 2) :
    OriginalLoad.physical parameters direction load
        (phaseVelocity parameters direction (IntegratedLegendre.basis 2 i).profile
          zeroProfile.profile phase) =
      (!![(-9/50 : ℝ), 137/50; -59/100, 37/100]) i phase := by
  rw [original_force]
  fin_cases i <;> fin_cases phase
  all_goals norm_num [force, top, slope, parameters, direction, load,
    PressureTransfer.rotatedLoad, longitudinalShear, wave, phaseTurn_apply,
    Parameters.waveNumber, FreeSurfaceModeFamily.waveNumber, FreeSurfaceModeFamily.waveSquare,
    IntegratedLegendre.basis, IntegratedLegendre.poloidal, beta0, beta1, Profile.top,
    ClampedPolynomial.profile, realPolynomial, Fin.sum_univ_two]

theorem nonunit_pressure :
    PressureTransfer.phasePressure parameters direction
        (WithLp.toLp 2 ![1,2]) (WithLp.toLp 2 ![3,5]) (WithLp.toLp 2 ![7,11]) =
      WithLp.toLp 2 ![(-2069/800 : ℝ), -4107/800] := by
  apply PiLp.ext
  intro phase
  fin_cases phase
  all_goals norm_num [PressureTransfer.phasePressure, parameters, direction,
    Parameters.waveSquare, FreeSurfaceModeFamily.waveSquare]

theorem nonzero_initial_load :
    initial ≠ 0 ∧ force parameters direction 2 load 0 ≠ 0 ∧
      physicalRate parameters direction load 0 (constant parameters direction load 0 0 initial)
        (deriv (fun t => constant parameters direction load 0 t initial) 0) := by
  constructor
  · intro zero
    have height := congrFun zero (Sum.inr ())
    norm_num [initial] at height
  constructor
  · have coordinate : force parameters direction 2 load 0 0 = (-9/50 : ℝ) := by
      simpa [original_force] using nonaxisaligned_forcing 0 0
    intro zero
    have first := congrFun zero 0
    rw [coordinate] at first
    norm_num at first
  · exact constant_original_equations parameters direction load 0 0 initial

theorem successive_unequal_loads (t s : ℝ) :
    force parameters direction 2 load 0 ≠ force parameters direction 2 second 0 ∧
      constant parameters direction second 0 s (constant parameters direction load 0 t initial) =
        unscale parameters direction
          (FiniteEvolution.history (mass parameters direction 2) (strain parameters direction 2)
            (top 2) (kappa parameters direction)
            (fun j => if j = 0 then clockRate parameters * t else clockRate parameters * s)
            (fun j => if j = 0 then force parameters direction 2 load 0
              else force parameters direction 2 second 0)
            (scale parameters direction initial) 2) := by
  constructor
  · have difference : force parameters direction 2 second 0 0 =
        force parameters direction 2 load 0 0 + 1 := by
      norm_num [force, second, load, top, IntegratedLegendre.basis, IntegratedLegendre.poloidal,
        beta0, Profile.top, ClampedPolynomial.profile, realPolynomial]
      ring
    intro same
    have coordinate := congrFun same 0
    linarith
  · exact two_loads parameters direction load second 0 t s initial

end Examples

end
end Navier.FreeSurfaceResponse.PhysicalScaling
