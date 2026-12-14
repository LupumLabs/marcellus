import Navier.FreeSurface.PiecewiseCharge.Charges

/-! Rate charges of the stored trajectory. The rate block has, at the exact
nodes 0, 1/3 and 1, the values of D⁻¹ d/dθ of every quadratic interpolant,
dual corrections included, and the constant physical rate of every affine
load. Because each defect map is linear with time-independent coefficients,
its fluxes are the physical time derivatives of the original fluxes, and the
existing all-test identities, dual bounds and charge denotations apply to it
unchanged. The differentiated dual interpolant is the rate certificate; no
new proposal enters. -/

namespace Navier.FreeSurface.PiecewiseCharge

open Finset MeasureTheory
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfacePolynomialDenotation
open TensorCell

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

local notation "PK" => Navier.Semantics.FreeSurfacePrimitive.K

/-- Node values at θ = 0, 1/3, 1 of D⁻¹ d/dθ of the quadratic interpolant. -/
def rateNodes {E : Type*} [AddCommGroup E] [Module ℚ E] (D : ℚ) (a : Fin 3 → E) :
    Fin 3 → E :=
  ![D⁻¹ • interpolate (a 0) (a 1) (a 2) 1,
    D⁻¹ • (interpolate (a 0) (a 1) (a 2) 1 + (2/3 : ℚ) • interpolate (a 0) (a 1) (a 2) 2),
    D⁻¹ • (interpolate (a 0) (a 1) (a 2) 1 + (2 : ℚ) • interpolate (a 0) (a 1) (a 2) 2)]

/-- D⁻¹ d/dθ on power coefficients. -/
def rateCoefficients {E : Type*} [AddCommGroup E] [Module ℚ E] (D : ℚ) (c : Fin 3 → E) :
    Fin 3 → E :=
  ![D⁻¹ • c 1, (2/D) • c 2, 0]

/-- The constant physical rate of affine endpoint values. -/
def rateEnds (D : ℚ) (a : Fin 2 → ℚ) : Fin 2 → ℚ := fun _ => (a 1-a 0)/D

/-- Quadratic interpolation reproduces the linear rate polynomial exactly. -/
theorem interpolate_rateNodes {E : Type*} [AddCommGroup E] [Module ℚ E] (D : ℚ)
    (a : Fin 3 → E) :
    interpolate (rateNodes D a 0) (rateNodes D a 1) (rateNodes D a 2) =
      rateCoefficients D (interpolate (a 0) (a 1) (a 2)) := by
  funext i
  fin_cases i <;> simp [interpolate,rateNodes,rateCoefficients] <;> module

theorem primalLocal_zero : primalLocal 0 = 0 := by
  simpa using primalLocal_smul 0 0

theorem dualLocal_zero : dualLocal 0 = 0 := by
  simpa using dualLocal_smul 0 0

theorem primalPowers_rate (D : ℚ) (a : Fin 3 → Primal) :
    primalPowers (rateNodes D a) = ratePowers D (primalPowers a) := by
  funext i
  simp only [primalPowers,interpolate_rateNodes]
  fin_cases i <;> simp [rateCoefficients,ratePowers,primalPowers,primalLocal_smul,primalLocal_zero]

theorem dualPowers_rate (D : ℚ) (a : Fin 3 → Dual) :
    dualPowers (rateNodes D a) = ratePowers D (dualPowers a) := by
  funext i
  simp only [dualPowers,interpolate_rateNodes]
  fin_cases i <;> simp [rateCoefficients,ratePowers,dualPowers,dualLocal_smul,dualLocal_zero]

theorem scalarPowers_rate (D : ℚ) (a : Fin 3 → ℚ) :
    scalarPowers (rateNodes D a) = scalarRatePowers D (scalarPowers a) := by
  funext i
  simp only [scalarPowers,interpolate_rateNodes]
  fin_cases i <;> simp [rateCoefficients,scalarRatePowers] <;> ring

theorem affinePowers_rate (D : ℚ) (a : Fin 2 → ℚ) :
    affinePowers (rateEnds D a) = scalarRatePowers D (affinePowers a) := by
  funext i
  fin_cases i <;> simp [affinePowers,rateEnds,scalarRatePowers]

/-- The rate block of one mode and phase. -/
def BlockData.rate (b : BlockData) : BlockData where
  physical := b.physical
  duration := b.duration
  v := rateNodes b.duration b.v
  B := rateNodes b.duration b.B
  eta := rateNodes b.duration b.eta
  zeta := rateNodes b.duration b.zeta
  zetaB := rateNodes b.duration b.zetaB
  N := rateEnds b.duration b.N
  S := rateEnds b.duration b.S
  gt := rateEnds b.duration b.gt

/-- The rate cell: differentiated states, duals and loads, same parameters
and original duration. -/
def CellData.rate (c : CellData) : CellData where
  parameters := c.parameters
  duration := c.duration
  states := fun k =>
    { poloidal := fun m p => rateNodes c.duration (fun t => (c.states t).poloidal m p) k
      transverse := fun m p => rateNodes c.duration (fun t => (c.states t).transverse m p) k
      height := fun m p => rateNodes c.duration (fun t => (c.states t).height m p) k }
  dual := fun k =>
    { poloidal := fun m p => rateNodes c.duration (fun t => (c.dual t).poloidal m p) k
      transverse := fun m p => rateNodes c.duration (fun t => (c.dual t).transverse m p) k }
  endpointLoad := fun e m j p => rateEnds c.duration (fun f => c.endpointLoad f m j p) e

@[simp] theorem BlockData.rate_duration (b : BlockData) : b.rate.duration = b.duration := rfl

@[simp] theorem BlockData.rate_physical (b : BlockData) : b.rate.physical = b.physical := rfl

theorem CellData.rate_valid (c : CellData) : c.rate.Valid ↔ c.Valid := Iff.rfl

theorem CellData.block_rate (c : CellData) (m : Fin 3) (p : Fin 2) :
    c.rate.block m p = (c.block m p).rate := by
  have hS : c.rate.longitudinal m p = rateEnds c.duration (c.longitudinal m p) := by
    funext e
    simp only [CellData.longitudinal,CellData.rate,rateEnds]
    ring
  have hg : c.rate.transverseLoad m p = rateEnds c.duration (c.transverseLoad m p) := by
    funext e
    simp only [CellData.transverseLoad,CellData.rate,rateEnds]
    ring
  simp only [CellData.block,BlockData.rate,hS,hg]
  rfl

theorem BlockData.rate_V (b : BlockData) : b.rate.V = ratePowers b.duration b.V :=
  primalPowers_rate b.duration b.v

theorem BlockData.rate_rotation (b : BlockData) :
    b.rate.rotation = ratePowers b.duration b.rotation :=
  primalPowers_rate b.duration b.B

theorem BlockData.rate_Z (b : BlockData) : b.rate.Z = ratePowers b.duration b.Z :=
  dualPowers_rate b.duration b.zeta

theorem BlockData.rate_ZB (b : BlockData) : b.rate.ZB = ratePowers b.duration b.ZB :=
  dualPowers_rate b.duration b.zetaB

theorem BlockData.rate_Vt (b : BlockData) : b.rate.Vt = ratePowers b.duration b.Vt := by
  change ratePowers b.duration b.rate.V = _
  rw [b.rate_V]
  rfl

theorem BlockData.rate_Bt (b : BlockData) : b.rate.Bt = ratePowers b.duration b.Bt := by
  change ratePowers b.duration b.rate.rotation = _
  rw [b.rate_rotation]
  rfl

theorem derivative_rate_curve (D : ℚ) (p : Fin 3 → Pieces) (theta : ℝ) :
    powerValue (fun i => denote (derivativePieces (ratePowers D p i))) theta =
      powerRate (D : ℝ) (fun i => denote (derivativePieces (p i))) theta := by
  simp only [powerValue,powerRate,ratePowers,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,derivativePieces_smul,
    derivativePieces_zero,denote_smul,denote_zero]
  push_cast
  module

theorem scalar_rate_curve (D : ℚ) (a : Fin 3 → ℚ) (theta : ℝ) :
    scalarCurve (scalarRatePowers D a) theta = powerRate (D : ℝ) (fun i => (a i : ℝ)) theta := by
  simp only [scalarCurve,powerValue,powerRate,scalarRatePowers,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,smul_eq_mul]
  push_cast
  ring

theorem BlockData.rate_c (b : BlockData) (theta : ℝ) :
    powerValue b.rate.c theta = powerRate (b.duration : ℝ) b.c theta := by
  change powerValue (fun i => denote (derivativePieces (b.rate.V i))) theta = _
  rw [b.rate_V]
  exact derivative_rate_curve _ _ _

theorem BlockData.rate_ct (b : BlockData) (theta : ℝ) :
    powerValue b.rate.ct theta = powerRate (b.duration : ℝ) b.ct theta := by
  change powerValue (fun i => denote (derivativePieces (b.rate.Vt i))) theta = _
  rw [b.rate_Vt]
  exact derivative_rate_curve _ _ _

theorem BlockData.rate_z (b : BlockData) (theta : ℝ) :
    powerValue b.rate.z theta = powerRate (b.duration : ℝ) b.z theta := by
  change powerValue (fun i => denote (derivativePieces (b.rate.Z i))) theta = _
  rw [b.rate_Z]
  exact derivative_rate_curve _ _ _

theorem BlockData.rate_d (b : BlockData) (theta : ℝ) :
    powerValue b.rate.d theta = powerRate (b.duration : ℝ) b.d theta := by
  change powerValue (fun i => denote (derivativePieces (b.rate.rotation i))) theta = _
  rw [b.rate_rotation]
  exact derivative_rate_curve _ _ _

theorem BlockData.rate_dt (b : BlockData) (theta : ℝ) :
    powerValue b.rate.dt theta = powerRate (b.duration : ℝ) b.dt theta := by
  change powerValue (fun i => denote (derivativePieces (b.rate.Bt i))) theta = _
  rw [b.rate_Bt]
  exact derivative_rate_curve _ _ _

theorem BlockData.rate_zB (b : BlockData) (theta : ℝ) :
    powerValue b.rate.zB theta = powerRate (b.duration : ℝ) b.zB theta := by
  change powerValue (fun i => denote (derivativePieces (b.rate.ZB i))) theta = _
  rw [b.rate_ZB]
  exact derivative_rate_curve _ _ _

theorem BlockData.rate_eta (b : BlockData) (theta : ℝ) :
    scalarCurve (scalarPowers b.rate.eta) theta =
      powerRate (b.duration : ℝ) (fun i => (scalarPowers b.eta i : ℝ)) theta := by
  change scalarCurve (scalarPowers (rateNodes _ _)) theta = _
  rw [scalarPowers_rate]
  exact scalar_rate_curve _ _ _

theorem BlockData.rate_affine (b : BlockData) (a : Fin 2 → ℚ) (theta : ℝ) :
    scalarCurve (affinePowers (rateEnds b.duration a)) theta =
      powerRate (b.duration : ℝ) (fun i => (affinePowers a i : ℝ)) theta := by
  rw [affinePowers_rate]
  exact scalar_rate_curve _ _ _

theorem alpha_rate (p : Scales) (D : ℝ) (c ct z : Fin 3 → L2) (eta N S : Fin 3 → ℝ)
    (theta : ℝ) :
    PiecewiseCharge.alpha p (powerRate D c theta) (powerRate D ct theta) (powerRate D z theta)
        (powerRate D eta theta) (powerRate D N theta) (powerRate D S theta) =
      powerRate D (fun i => PiecewiseCharge.alpha p (c i) (ct i) (z i) (eta i) (N i) (S i))
        theta := by
  simp only [powerRate,PiecewiseCharge.alpha,map_add,map_smul,map_neg,smul_eq_mul]
  module

theorem beta_rate (p : Scales) (D : ℝ) (c z : Fin 3 → L2) (S : Fin 3 → ℝ) (theta : ℝ) :
    PiecewiseCharge.beta p (powerRate D c theta) (powerRate D z theta) (powerRate D S theta) =
      powerRate D (fun i => PiecewiseCharge.beta p (c i) (z i) (S i)) theta := by
  simp only [powerRate,PiecewiseCharge.beta,map_add,map_smul,smul_eq_mul]
  module

theorem fluxA_rate (p : Scales) (D : ℝ) (d zB : Fin 3 → L2) (g : Fin 3 → ℝ) (theta : ℝ) :
    PiecewiseCharge.fluxA p (powerRate D d theta) (powerRate D zB theta) (powerRate D g theta) =
      powerRate D (fun i => PiecewiseCharge.fluxA p (d i) (zB i) (g i)) theta := by
  simp only [powerRate,PiecewiseCharge.fluxA,map_add,map_smul,smul_eq_mul]
  module

theorem fluxB_rate (p : Scales) (D : ℝ) (d dt zB : Fin 3 → L2) (theta : ℝ) :
    PiecewiseCharge.fluxB p (powerRate D d theta) (powerRate D dt theta) (powerRate D zB theta) =
      powerRate D (fun i => PiecewiseCharge.fluxB p (d i) (dt i) (zB i)) theta := by
  simp only [powerRate,PiecewiseCharge.fluxB,map_add,map_smul]
  module

/-- Differentiation commutes with the strain-dual flux map. -/
theorem BlockData.rate_alpha_curve (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    fieldCurve b.rate.alpha theta =
      powerRate (b.duration : ℝ) (fun i => denote (b.alpha i)) theta := by
  rw [show (fun i => denote (b.alpha i)) = fun i => PiecewiseCharge.alpha (b.physical.real hp)
      (b.c i) (b.ct i) (b.z i) (scalarPowers b.eta i) (affinePowers b.N i)
      (affinePowers b.S i) from funext (b.alpha_denotes hp)]
  rw [← alpha_rate,← b.rate_c,← b.rate_ct,← b.rate_z,← b.rate_eta,← b.rate_affine,
    ← b.rate_affine]
  exact b.rate.alpha_curve hp theta

theorem BlockData.rate_beta_curve (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    fieldCurve b.rate.beta theta =
      powerRate (b.duration : ℝ) (fun i => denote (b.beta i)) theta := by
  rw [show (fun i => denote (b.beta i)) = fun i => PiecewiseCharge.beta (b.physical.real hp)
      (b.c i) (b.z i) (affinePowers b.S i) from funext (b.beta_denotes hp)]
  rw [← beta_rate,← b.rate_c,← b.rate_z,← b.rate_affine]
  exact b.rate.beta_curve hp theta

theorem BlockData.rate_fluxA_curve (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    fieldCurve b.rate.fluxA theta =
      powerRate (b.duration : ℝ) (fun i => denote (b.fluxA i)) theta := by
  rw [show (fun i => denote (b.fluxA i)) = fun i => PiecewiseCharge.fluxA (b.physical.real hp)
      (b.d i) (b.zB i) (affinePowers b.gt i) from funext (b.fluxA_denotes hp)]
  rw [← fluxA_rate,← b.rate_d,← b.rate_zB,← b.rate_affine]
  exact b.rate.fluxA_curve hp theta

theorem BlockData.rate_fluxB_curve (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    fieldCurve b.rate.fluxB theta =
      powerRate (b.duration : ℝ) (fun i => denote (b.fluxB i)) theta := by
  rw [show (fun i => denote (b.fluxB i)) = fun i => PiecewiseCharge.fluxB (b.physical.real hp)
      (b.d i) (b.dt i) (b.zB i) from funext (b.fluxB_denotes hp)]
  rw [← fluxB_rate,← b.rate_d,← b.rate_dt,← b.rate_zB]
  exact b.rate.fluxB_curve hp theta

theorem increments_smul (r : ℚ) (p : Pieces) (e : Fin 9) :
    increments (r • p) e = r*increments p e := by
  simp only [increments,Pi.smul_apply,moment_smul]
  ring

theorem increments_zero (e : Fin 9) : increments 0 e = 0 := by
  simp [increments,moment_zero]

/-- The kinematic defect commutes with D⁻¹ d/dθ as well. -/
theorem BlockData.rate_kappa (b : BlockData) :
    b.rate.kappa = scalarRatePowers b.duration b.kappa := by
  have heta : scalarPowers b.rate.eta = scalarRatePowers b.duration (scalarPowers b.eta) :=
    scalarPowers_rate _ _
  funext i
  simp only [BlockData.kappa,b.rate_V,heta]
  fin_cases i <;>
    simp [BlockData.kappa,ratePowers,scalarRatePowers,increments_smul,increments_zero,
      ← mul_sum] <;> ring

/-- Each rate flux is the physical time derivative of the original flux. -/
theorem BlockData.alpha_hasDerivAt (b : BlockData) (hp : b.physical.Positive)
    (start t : ℝ) :
    HasDerivAt (fun s => fieldCurve b.alpha ((s-start)/b.duration))
      (fieldCurve b.rate.alpha ((t-start)/b.duration)) t := by
  rw [b.rate_alpha_curve hp]
  exact physical_derivative _ start _ t

theorem BlockData.beta_hasDerivAt (b : BlockData) (hp : b.physical.Positive)
    (start t : ℝ) :
    HasDerivAt (fun s => fieldCurve b.beta ((s-start)/b.duration))
      (fieldCurve b.rate.beta ((t-start)/b.duration)) t := by
  rw [b.rate_beta_curve hp]
  exact physical_derivative _ start _ t

theorem BlockData.fluxA_hasDerivAt (b : BlockData) (hp : b.physical.Positive)
    (start t : ℝ) :
    HasDerivAt (fun s => fieldCurve b.fluxA ((s-start)/b.duration))
      (fieldCurve b.rate.fluxA ((t-start)/b.duration)) t := by
  rw [b.rate_fluxA_curve hp]
  exact physical_derivative _ start _ t

theorem BlockData.fluxB_hasDerivAt (b : BlockData) (hp : b.physical.Positive)
    (start t : ℝ) :
    HasDerivAt (fun s => fieldCurve b.fluxB ((s-start)/b.duration))
      (fieldCurve b.rate.fluxB ((t-start)/b.duration)) t := by
  rw [b.rate_fluxB_curve hp]
  exact physical_derivative _ start _ t

theorem BlockData.kappa_hasDerivAt (b : BlockData) (start t : ℝ) :
    HasDerivAt (fun s => scalarCurve b.kappa ((s-start)/b.duration))
      (scalarCurve b.rate.kappa ((t-start)/b.duration)) t := by
  rw [b.rate_kappa,scalar_rate_curve]
  exact physical_derivative (fun i => (b.kappa i : ℝ)) start _ t

/-- On every clamped H2 test the physical time derivative of the actual
residual is the residual of the rate data, certified by the rate fluxes. -/
theorem BlockData.poloidal_rate_all_tests (b : BlockData) (hp : b.physical.Positive)
    (start t : ℝ) (x : L2) :
    HasDerivAt (fun s => poloidalResidual (b.physical.real hp)
        (powerValue b.c ((s-start)/b.duration)) (powerValue b.ct ((s-start)/b.duration))
        (scalarCurve (scalarPowers b.eta) ((s-start)/b.duration))
        (scalarCurve (affinePowers b.N) ((s-start)/b.duration))
        (scalarCurve (affinePowers b.S) ((s-start)/b.duration)) x)
      (inner ℝ (fieldCurve b.rate.alpha ((t-start)/b.duration)) (PK x)+
        inner ℝ (fieldCurve b.rate.beta ((t-start)/b.duration))
          (x+(b.physical.real hp).Q • PK (PK x))) t := by
  have h := ((b.alpha_hasDerivAt hp start t).inner ℝ (hasDerivAt_const t (PK x))).add
    ((b.beta_hasDerivAt hp start t).inner ℝ
      (hasDerivAt_const t (x+(b.physical.real hp).Q • PK (PK x))))
  simp only [inner_zero_right,zero_add] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
    b.poloidal_all_tests hp ((s-start)/b.duration) x)

theorem BlockData.transverse_rate_all_tests (b : BlockData) (hp : b.physical.Positive)
    (start t : ℝ) (y : L2) :
    HasDerivAt (fun s => transverseResidual (b.physical.real hp)
        (powerValue b.d ((s-start)/b.duration)) (powerValue b.dt ((s-start)/b.duration))
        (scalarCurve (affinePowers b.gt) ((s-start)/b.duration)) y)
      (inner ℝ (fieldCurve b.rate.fluxA ((t-start)/b.duration)) y+
        inner ℝ (fieldCurve b.rate.fluxB ((t-start)/b.duration)) (PK y)) t := by
  have h := ((b.fluxA_hasDerivAt hp start t).inner ℝ (hasDerivAt_const t y)).add
    ((b.fluxB_hasDerivAt hp start t).inner ℝ (hasDerivAt_const t (PK y)))
  simp only [inner_zero_right,zero_add] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
    b.transverse_all_tests hp ((s-start)/b.duration) y)

/-- The certified rate residual is the residual of the rate data itself. -/
theorem BlockData.rate_residual (b : BlockData) (hp : b.physical.Positive) (theta : ℝ)
    (x y : L2) :
    poloidalResidual (b.physical.real hp) (powerValue b.rate.c theta)
        (powerValue b.rate.ct theta) (scalarCurve (scalarPowers b.rate.eta) theta)
        (scalarCurve (affinePowers b.rate.N) theta) (scalarCurve (affinePowers b.rate.S) theta) x =
      inner ℝ (fieldCurve b.rate.alpha theta) (PK x)+
        inner ℝ (fieldCurve b.rate.beta theta) (x+(b.physical.real hp).Q • PK (PK x)) ∧
    transverseResidual (b.physical.real hp) (powerValue b.rate.d theta)
        (powerValue b.rate.dt theta) (scalarCurve (affinePowers b.rate.gt) theta) y =
      inner ℝ (fieldCurve b.rate.fluxA theta) y+
        inner ℝ (fieldCurve b.rate.fluxB theta) (PK y) :=
  ⟨b.rate.poloidal_all_tests hp theta x,b.rate.transverse_all_tests hp theta y⟩

/-- I_rate and K_rate are the existing charges of the rate cell. -/
theorem CellData.rate_charges (c : CellData) (hc : c.Valid) :
    0 ≤ c.rate.I ∧ 0 ≤ c.rate.K ∧
      c.rate.K = ∑ m, ∑ p, (c.block m p).duration*(c.block m p).physical.R*
        scalarTimeMoment (scalarRatePowers (c.block m p).duration (c.block m p).kappa) := by
  refine ⟨CellData.I_nonneg _ ((c.rate_valid).mpr hc),
    CellData.K_nonneg _ ((c.rate_valid).mpr hc),?_⟩
  simp only [CellData.K,c.block_rate]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro p _
  rw [BlockData.K,(c.block m p).rate_kappa]
  rfl

theorem BlockData.rate_I_denotes (b : BlockData) (hp : b.physical.Positive) :
    (b.rate.I : ℝ) = (b.duration : ℝ)*∫ theta in (0 : ℝ)..1,
      (b.physical.real hp).h/(b.physical.real hp).mu *
        (‖powerRate (b.duration : ℝ) (fun i => denote (b.alpha i)) theta‖^2/4+
          (b.physical.real hp).Q*‖powerRate (b.duration : ℝ) (fun i => denote (b.beta i)) theta‖^2)+
      (b.physical.real hp).h/((b.physical.real hp).mu*(b.physical.real hp).q2)*
        (‖powerRate (b.duration : ℝ) (fun i => denote (b.fluxA i)) theta‖^2+
          ‖powerRate (b.duration : ℝ) (fun i => denote (b.fluxB i)) theta‖^2/
            (b.physical.real hp).Q) := by
  rw [b.rate.I_denotes hp]
  congr 1
  apply intervalIntegral.integral_congr
  intro theta _
  rw [b.rate.delta2_flux hp,b.rate_alpha_curve hp,b.rate_beta_curve hp,
    b.rate_fluxA_curve hp,b.rate_fluxB_curve hp]
  rfl

theorem BlockData.rate_K_denotes (b : BlockData) :
    (b.rate.K : ℝ) = (b.duration : ℝ)*∫ theta in (0 : ℝ)..1,
      (b.physical.R : ℝ)*(powerRate (b.duration : ℝ) (fun i => (b.kappa i : ℝ)) theta)^2 := by
  rw [b.rate.K_denotes,b.rate_kappa]
  simp_rw [scalar_rate_curve]
  rfl

end
end Navier.FreeSurface.PiecewiseCharge
