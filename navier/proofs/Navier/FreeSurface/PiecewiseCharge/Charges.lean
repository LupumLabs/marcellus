import Navier.FreeSurface.PiecewiseCharge.WholeMesh
import Navier.FreeSurface.PiecewiseCharge.TensorCell
import Navier.FreeSurface.PiecewiseCharge.PhysicalModeAdapter

/-! Exact charge denotations from the original decoded packet. The source
owner proves word admission and successful-return contact to these definitions.
-/

namespace Navier.FreeSurface.PiecewiseCharge

open Polynomial Finset MeasureTheory
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open TensorCell

set_option autoImplicit false
set_option maxHeartbeats 200000

noncomputable section

structure RationalScales where
  h : ℚ
  rho : ℚ
  mu : ℚ
  q2 : ℚ
  R : ℚ

def RationalScales.Q (p : RationalScales) : ℚ := p.q2*p.h^2

def RationalScales.Positive (p : RationalScales) : Prop :=
  0<p.h ∧ 0<p.rho ∧ 0<p.mu ∧ 0<p.q2 ∧ 0<p.R

def RationalScales.real (p : RationalScales) (hp : p.Positive) : Scales where
  h := p.h
  rho := p.rho
  mu := p.mu
  q2 := p.q2
  R := p.R
  h_pos := by exact_mod_cast hp.1
  rho_pos := by exact_mod_cast hp.2.1
  mu_pos := by exact_mod_cast hp.2.2.1
  q2_pos := by exact_mod_cast hp.2.2.2.1
  R_pos := by exact_mod_cast hp.2.2.2.2

theorem RationalScales.Q_cast (p : RationalScales) (hp : p.Positive) :
    (p.Q : ℝ)=(p.real hp).Q := by
  simp [RationalScales.Q,RationalScales.real,Scales.Q]

structure BlockData where
  physical : RationalScales
  duration : ℚ
  v : Fin 3 → Primal
  B : Fin 3 → Primal
  eta : Fin 3 → ℚ
  zeta : Fin 3 → Dual
  zetaB : Fin 3 → Dual
  N : Fin 2 → ℚ
  S : Fin 2 → ℚ
  gt : Fin 2 → ℚ

def BlockData.Valid (b : BlockData) : Prop := b.physical.Positive ∧ 0<b.duration

def primalPowers (a : Fin 3 → Primal) : Fin 3 → Pieces :=
  fun i => primalLocal (interpolate (a 0) (a 1) (a 2) i)

def dualPowers (a : Fin 3 → Dual) : Fin 3 → Pieces :=
  fun i => dualLocal (interpolate (a 0) (a 1) (a 2) i)

def affinePowers (a : Fin 2 → ℚ) : Fin 3 → ℚ := ![a 0,a 1-a 0,0]
def scalarPowers (a : Fin 3 → ℚ) : Fin 3 → ℚ := interpolate (a 0) (a 1) (a 2)
def ratePowers (D : ℚ) (a : Fin 3 → Pieces) : Fin 3 → Pieces :=
  ![D⁻¹ • a 1,(2/D) • a 2,0]
def scalarRatePowers (D : ℚ) (a : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![a 1/D,2*a 2/D,0]

def BlockData.V (b : BlockData) : Fin 3 → Pieces := primalPowers b.v
def BlockData.rotation (b : BlockData) : Fin 3 → Pieces := primalPowers b.B
def BlockData.W (b : BlockData) : Fin 3 → Pieces := fun i => forwardPieces (b.V i)
def BlockData.Vt (b : BlockData) : Fin 3 → Pieces := ratePowers b.duration b.V
def BlockData.Wt (b : BlockData) : Fin 3 → Pieces := fun i => forwardPieces (b.Vt i)
def BlockData.Bt (b : BlockData) : Fin 3 → Pieces := ratePowers b.duration b.rotation
def BlockData.Z (b : BlockData) : Fin 3 → Pieces := dualPowers b.zeta
def BlockData.ZB (b : BlockData) : Fin 3 → Pieces := dualPowers b.zetaB

def BlockData.beta (b : BlockData) (i : Fin 3) : Pieces :=
  constants (affinePowers b.S i)-
    (b.physical.mu/(b.physical.h*b.physical.Q)) •
      (derivativePieces (b.V i)+b.physical.Q • b.W i)+b.Z i

def BlockData.alpha (b : BlockData) (i : Fin 3) : Pieces :=
  constants (affinePowers b.N i-b.physical.R*scalarPowers b.eta i)-
    (b.physical.rho*b.physical.h/b.physical.Q) • b.Vt i-
    (4*b.physical.mu/b.physical.h) • b.V i-
    (b.physical.rho*b.physical.h) • tailPieces (b.Wt i)-
    (b.physical.Q*affinePowers b.S i) • tailPieces (constants 1)+
    derivativePieces (b.Z i)-b.physical.Q • tailPieces (b.Z i)

def BlockData.fluxA (b : BlockData) (i : Fin 3) : Pieces :=
  constants (affinePowers b.gt i)-
    ((b.physical.mu/b.physical.h)*b.physical.q2) • derivativePieces (b.rotation i)+b.ZB i

def BlockData.fluxB (b : BlockData) (i : Fin 3) : Pieces :=
  (-b.physical.q2) • ((b.physical.rho*b.physical.h) • b.Bt i+
    ((b.physical.mu/b.physical.h)*b.physical.Q) • b.rotation i)+derivativePieces (b.ZB i)

def BlockData.kappa (b : BlockData) (i : Fin 3) : ℚ :=
  (∑ e, increments (b.V i) e)-scalarRatePowers b.duration (scalarPowers b.eta) i

def timeProductMoment (p q : Fin 3 → Pieces) : ℚ :=
  ∑ i, ∑ j, productMoment (p i) (q j)/(i.val+j.val+1 : ℚ)
def scalarTimeMoment (a : Fin 3 → ℚ) : ℚ :=
  ∑ i, ∑ j, a i*a j/(i.val+j.val+1 : ℚ)

def BlockData.I (b : BlockData) : ℚ := b.duration *
  ((b.physical.h/b.physical.mu)*
      (timeProductMoment b.alpha b.alpha/4+b.physical.Q*timeProductMoment b.beta b.beta)+
    b.physical.h/(b.physical.mu*b.physical.q2)*
      (timeProductMoment b.fluxA b.fluxA+timeProductMoment b.fluxB b.fluxB/b.physical.Q))

def BlockData.K (b : BlockData) : ℚ :=
  b.duration*b.physical.R*scalarTimeMoment b.kappa

def fieldCurve (p : Fin 3 → Pieces) (theta : ℝ) : L2 :=
  powerValue (fun i => denote (p i)) theta

def scalarCurve (a : Fin 3 → ℚ) (theta : ℝ) : ℝ :=
  powerValue (fun i => (a i : ℝ)) theta

theorem time_product_denotes (p q : Fin 3 → Pieces) :
    (∫ theta in (0 : ℝ)..1, inner ℝ (fieldCurve p theta) (fieldCurve q theta)) =
      (timeProductMoment p q : ℝ) := by
  change (∫ theta in (0 : ℝ)..1,
    inner ℝ (powerValue (fun i => denote (p i)) theta)
      (powerValue (fun i => denote (q i)) theta)) = _
  rw [power_pair_integral]
  simp only [inner_denote_denote,timeProductMoment,Rat.cast_sum,Rat.cast_div,
    Rat.cast_add,Rat.cast_natCast,Rat.cast_one]

theorem time_square_denotes (p : Fin 3 → Pieces) :
    (∫ theta in (0 : ℝ)..1, ‖fieldCurve p theta‖^2) = (timeProductMoment p p : ℝ) := by
  simpa only [real_inner_self_eq_norm_sq] using time_product_denotes p p

theorem scalar_time_denotes (a : Fin 3 → ℚ) :
    (∫ theta in (0 : ℝ)..1, (scalarCurve a theta)^2) = (scalarTimeMoment a : ℝ) := by
  have h := power_pair_integral (fun i => (a i : ℝ)) (fun i => (a i : ℝ))
  simpa [scalarCurve,scalarTimeMoment,pow_two,mul_comm] using h

theorem time_square_nonneg (p : Fin 3 → Pieces) : 0 ≤ timeProductMoment p p := by
  have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (fun theta => sq_nonneg ‖fieldCurve p theta‖)
  rw [time_square_denotes] at h
  exact_mod_cast h

theorem scalar_time_nonneg (a : Fin 3 → ℚ) : 0 ≤ scalarTimeMoment a := by
  have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (fun theta => sq_nonneg (scalarCurve a theta))
  rw [scalar_time_denotes] at h
  exact_mod_cast h

theorem rate_canonical (D : ℚ) (a : Fin 3 → Primal) (i : Fin 3) :
    denote (ratePowers D (primalPowers a) i) =
      K (denote (derivativePieces (ratePowers D (primalPowers a) i))) := by
  fin_cases i <;> simp [ratePowers,primalPowers,
    derivativePieces_smul,derivativePieces_zero,denote_smul,denote_zero,map_smul,
    primal_canonical]

def BlockData.c (b : BlockData) (i : Fin 3) : L2 := denote (derivativePieces (b.V i))
def BlockData.ct (b : BlockData) (i : Fin 3) : L2 := denote (derivativePieces (b.Vt i))
def BlockData.d (b : BlockData) (i : Fin 3) : L2 := denote (derivativePieces (b.rotation i))
def BlockData.dt (b : BlockData) (i : Fin 3) : L2 := denote (derivativePieces (b.Bt i))
def BlockData.z (b : BlockData) (i : Fin 3) : L2 := denote (derivativePieces (b.Z i))
def BlockData.zB (b : BlockData) (i : Fin 3) : L2 := denote (derivativePieces (b.ZB i))

theorem BlockData.V_canonical (b : BlockData) (i : Fin 3) :
    denote (b.V i)=Navier.Semantics.FreeSurfacePrimitive.K (b.c i) :=
  (primal_canonical _).symm

theorem BlockData.rotation_canonical (b : BlockData) (i : Fin 3) :
    denote (b.rotation i)=Navier.Semantics.FreeSurfacePrimitive.K (b.d i) := (primal_canonical _).symm

theorem BlockData.Vt_canonical (b : BlockData) (i : Fin 3) :
    denote (b.Vt i)=Navier.Semantics.FreeSurfacePrimitive.K (b.ct i) := rate_canonical b.duration b.v i

theorem BlockData.Bt_canonical (b : BlockData) (i : Fin 3) :
    denote (b.Bt i)=Navier.Semantics.FreeSurfacePrimitive.K (b.dt i) := rate_canonical b.duration b.B i

theorem BlockData.Z_canonical (b : BlockData) (i : Fin 3) :
    denote (b.Z i)=-Kstar (b.z i) := dual_canonical _

theorem BlockData.ZB_canonical (b : BlockData) (i : Fin 3) :
    denote (b.ZB i)=-Kstar (b.zB i) := dual_canonical _

theorem BlockData.beta_denotes (b : BlockData) (hp : b.physical.Positive) (i : Fin 3) :
    denote (b.beta i)=PiecewiseCharge.beta (b.physical.real hp) (b.c i) (b.z i)
      (affinePowers b.S i) := by
  simp only [PiecewiseCharge.beta,← RationalScales.Q_cast]
  simp only [BlockData.beta,denote_add,denote_sub,denote_smul,denote_constant,
    BlockData.W,← K_denote,b.V_canonical,b.Z_canonical,BlockData.c,
    RationalScales.real,Rat.cast_div,Rat.cast_mul]
  abel

theorem BlockData.alpha_denotes (b : BlockData) (hp : b.physical.Positive) (i : Fin 3) :
    denote (b.alpha i)=PiecewiseCharge.alpha (b.physical.real hp) (b.c i) (b.ct i)
      (b.z i) (scalarPowers b.eta i) (affinePowers b.N i) (affinePowers b.S i) := by
  simp only [PiecewiseCharge.alpha,← RationalScales.Q_cast]
  simp only [BlockData.alpha,denote_add,denote_sub,denote_smul,denote_constant,
    ← Kstar_denote,BlockData.Wt,← K_denote,b.V_canonical,b.Vt_canonical,
    b.Z_canonical,BlockData.z,RationalScales.real,
    Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,
    Rat.cast_one,one_smul]

theorem BlockData.fluxA_denotes (b : BlockData) (hp : b.physical.Positive) (i : Fin 3) :
    denote (b.fluxA i)=PiecewiseCharge.fluxA (b.physical.real hp) (b.d i) (b.zB i)
      (affinePowers b.gt i) := by
  simp only [BlockData.fluxA,denote_add,denote_sub,denote_smul,denote_constant,
    b.ZB_canonical,BlockData.d,PiecewiseCharge.fluxA,RationalScales.real,
    Rat.cast_div,Rat.cast_mul]
  abel

theorem BlockData.fluxB_denotes (b : BlockData) (hp : b.physical.Positive) (i : Fin 3) :
    denote (b.fluxB i)=PiecewiseCharge.fluxB (b.physical.real hp) (b.d i) (b.dt i) (b.zB i) := by
  simp only [PiecewiseCharge.fluxB,← RationalScales.Q_cast]
  simp only [BlockData.fluxB,denote_add,denote_smul,b.Bt_canonical,
    b.rotation_canonical,BlockData.zB,RationalScales.real,
    Rat.cast_neg,Rat.cast_div,Rat.cast_mul]

def waveX : Fin 3 → ℤ := ![1,0,1]
def waveY : Fin 3 → ℤ := ![0,2,2]

def parameterScales (p : Fin 6 → ℚ) (m : Fin 3) : RationalScales where
  h := p 0
  rho := p 1
  mu := p 2
  q2 := (p 5)^2*((waveX m : ℚ)^2+(waveY m : ℚ)^2)
  R := p 1*p 3+p 4*((p 5)^2*((waveX m : ℚ)^2+(waveY m : ℚ)^2))

structure StateValues where
  poloidal : Fin 3 → Fin 2 → Primal
  transverse : Fin 3 → Fin 2 → Primal
  height : Fin 3 → Fin 2 → ℚ

structure DualValues where
  poloidal : Fin 3 → Fin 2 → Dual
  transverse : Fin 3 → Fin 2 → Dual

/-- The source/stages and dual packets are VALUES at 0,1/3,1. Clock and stage
load observations do not enter this mathematical denotation. -/
structure CellData where
  parameters : Fin 6 → ℚ
  duration : ℚ
  states : Fin 3 → StateValues
  dual : Fin 3 → DualValues
  endpointLoad : Fin 2 → Fin 3 → Fin 3 → Fin 2 → ℚ

def CellData.Valid (c : CellData) : Prop := (∀ i,0<c.parameters i) ∧ 0<c.duration

def otherPhase (p : Fin 2) : Fin 2 := if p=0 then 1 else 0

def CellData.longitudinal (c : CellData) (m : Fin 3) (p : Fin 2) (e : Fin 2) : ℚ :=
  (if p=0 then -1 else 1) *
    ((c.parameters 5*(waveX m : ℚ))*c.endpointLoad e m 1 (otherPhase p)+
     (c.parameters 5*(waveY m : ℚ))*c.endpointLoad e m 2 (otherPhase p)) /
       ((parameterScales c.parameters m).q2*c.parameters 0)

def CellData.transverseLoad (c : CellData) (m : Fin 3) (p : Fin 2) (e : Fin 2) : ℚ :=
  -(c.parameters 5*(waveY m : ℚ))*c.endpointLoad e m 1 p+
    (c.parameters 5*(waveX m : ℚ))*c.endpointLoad e m 2 p

def CellData.block (c : CellData) (m : Fin 3) (p : Fin 2) : BlockData where
  physical := parameterScales c.parameters m
  duration := c.duration
  v := fun t => (c.states t).poloidal m p
  B := fun t => (c.states t).transverse m p
  eta := fun t => (c.states t).height m p
  zeta := fun t => (c.dual t).poloidal m p
  zetaB := fun t => (c.dual t).transverse m p
  N := fun e => c.endpointLoad e m 0 p
  S := c.longitudinal m p
  gt := c.transverseLoad m p

def CellData.I (c : CellData) : ℚ := ∑ m, ∑ p, (c.block m p).I
def CellData.K (c : CellData) : ℚ := ∑ m, ∑ p, (c.block m p).K

def endpointEnergy (p : RationalScales) (v B : Primal) (eta : ℚ) : ℚ :=
  let V := primalLocal v
  let W := forwardPieces V
  let rotation := primalLocal B
  (p.rho*p.h*(productMoment W W+productMoment V V/p.Q+
    p.q2*productMoment rotation rotation)+p.R*eta^2)/2

def CellData.endpointEnergy (c : CellData) : ℚ := ∑ m, ∑ p,
  PiecewiseCharge.endpointEnergy (parameterScales c.parameters m) ((c.states 2).poloidal m p)
    ((c.states 2).transverse m p) ((c.states 2).height m p)

theorem powerValue_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (a : Fin 3 → E) (theta : ℝ) :
    powerValue (fun i => L (a i)) theta=L (powerValue a theta) := by
  simp only [powerValue,map_add,map_smul]

theorem alpha_power (p : Scales) (c ct z : Fin 3 → L2)
    (eta N S : Fin 3 → ℝ) (theta : ℝ) :
    powerValue (fun i => PiecewiseCharge.alpha p (c i) (ct i) (z i) (eta i) (N i) (S i)) theta =
      PiecewiseCharge.alpha p (powerValue c theta) (powerValue ct theta) (powerValue z theta)
        (powerValue eta theta) (powerValue N theta) (powerValue S theta) := by
  simp only [powerValue,PiecewiseCharge.alpha,map_add,map_smul,map_neg,
    smul_eq_mul]
  module

theorem beta_power (p : Scales) (c z : Fin 3 → L2) (S : Fin 3 → ℝ) (theta : ℝ) :
    powerValue (fun i => PiecewiseCharge.beta p (c i) (z i) (S i)) theta =
      PiecewiseCharge.beta p (powerValue c theta) (powerValue z theta) (powerValue S theta) := by
  simp only [powerValue,PiecewiseCharge.beta,map_add,map_smul]
  module

theorem fluxA_power (p : Scales) (d zB : Fin 3 → L2) (g : Fin 3 → ℝ) (theta : ℝ) :
    powerValue (fun i => PiecewiseCharge.fluxA p (d i) (zB i) (g i)) theta =
      PiecewiseCharge.fluxA p (powerValue d theta) (powerValue zB theta) (powerValue g theta) := by
  simp only [powerValue,PiecewiseCharge.fluxA,map_add,map_smul]
  module

theorem fluxB_power (p : Scales) (d dt zB : Fin 3 → L2) (theta : ℝ) :
    powerValue (fun i => PiecewiseCharge.fluxB p (d i) (dt i) (zB i)) theta =
      PiecewiseCharge.fluxB p (powerValue d theta) (powerValue dt theta) (powerValue zB theta) := by
  simp only [powerValue,PiecewiseCharge.fluxB,map_add,map_smul]
  module

theorem BlockData.alpha_curve (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    fieldCurve b.alpha theta = PiecewiseCharge.alpha (b.physical.real hp)
      (powerValue b.c theta) (powerValue b.ct theta) (powerValue b.z theta)
      (scalarCurve (scalarPowers b.eta) theta) (scalarCurve (affinePowers b.N) theta)
      (scalarCurve (affinePowers b.S) theta) := by
  simp only [fieldCurve,b.alpha_denotes hp]
  exact alpha_power _ _ _ _ _ _ _ _

theorem BlockData.beta_curve (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    fieldCurve b.beta theta = PiecewiseCharge.beta (b.physical.real hp)
      (powerValue b.c theta) (powerValue b.z theta) (scalarCurve (affinePowers b.S) theta) := by
  simp only [fieldCurve,b.beta_denotes hp]
  exact beta_power _ _ _ _ _

theorem BlockData.fluxA_curve (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    fieldCurve b.fluxA theta = PiecewiseCharge.fluxA (b.physical.real hp)
      (powerValue b.d theta) (powerValue b.zB theta) (scalarCurve (affinePowers b.gt) theta) := by
  simp only [fieldCurve,b.fluxA_denotes hp]
  exact fluxA_power _ _ _ _ _

theorem BlockData.fluxB_curve (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    fieldCurve b.fluxB theta = PiecewiseCharge.fluxB (b.physical.real hp)
      (powerValue b.d theta) (powerValue b.dt theta) (powerValue b.zB theta) := by
  simp only [fieldCurve,b.fluxB_denotes hp]
  exact fluxB_power _ _ _ _ _

def BlockData.delta2 (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) : ℝ :=
  deltaW2 (b.physical.real hp) (powerValue b.c theta) (powerValue b.ct theta)
      (powerValue b.z theta) (scalarCurve (scalarPowers b.eta) theta)
      (scalarCurve (affinePowers b.N) theta) (scalarCurve (affinePowers b.S) theta)+
    deltaB2 (b.physical.real hp) (powerValue b.d theta) (powerValue b.dt theta)
      (powerValue b.zB theta) (scalarCurve (affinePowers b.gt) theta)

theorem BlockData.delta2_flux (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    b.delta2 hp theta = (b.physical.real hp).h/(b.physical.real hp).mu *
      (‖fieldCurve b.alpha theta‖^2/4+(b.physical.real hp).Q*‖fieldCurve b.beta theta‖^2)+
      (b.physical.real hp).h/((b.physical.real hp).mu*(b.physical.real hp).q2)*
      (‖fieldCurve b.fluxA theta‖^2+‖fieldCurve b.fluxB theta‖^2/(b.physical.real hp).Q) := by
  rw [b.alpha_curve hp,b.beta_curve hp,b.fluxA_curve hp,b.fluxB_curve hp]
  rfl

theorem BlockData.poloidal_all_tests (b : BlockData) (hp : b.physical.Positive)
    (theta : ℝ) (x : L2) :
    poloidalResidual (b.physical.real hp) (powerValue b.c theta) (powerValue b.ct theta)
      (scalarCurve (scalarPowers b.eta) theta) (scalarCurve (affinePowers b.N) theta)
      (scalarCurve (affinePowers b.S) theta) x =
      inner ℝ (fieldCurve b.alpha theta) (Navier.Semantics.FreeSurfacePrimitive.K x)+
        inner ℝ (fieldCurve b.beta theta)
          (x+(b.physical.real hp).Q • Navier.Semantics.FreeSurfacePrimitive.K
            (Navier.Semantics.FreeSurfacePrimitive.K x)) := by
  rw [b.alpha_curve hp,b.beta_curve hp]
  exact PiecewiseCharge.poloidal_all_tests _ _ _ _ _ _ _ _

theorem BlockData.transverse_all_tests (b : BlockData) (hp : b.physical.Positive)
    (theta : ℝ) (y : L2) :
    transverseResidual (b.physical.real hp) (powerValue b.d theta) (powerValue b.dt theta)
      (scalarCurve (affinePowers b.gt) theta) y =
      inner ℝ (fieldCurve b.fluxA theta) y+
        inner ℝ (fieldCurve b.fluxB theta) (Navier.Semantics.FreeSurfacePrimitive.K y) := by
  rw [b.fluxA_curve hp,b.fluxB_curve hp]
  exact PiecewiseCharge.transverse_all_tests _ _ _ _ _ _

theorem fieldCurve_continuous (p : Fin 3 → Pieces) : Continuous (fieldCurve p) := by
  unfold fieldCurve powerValue
  fun_prop

theorem scalarCurve_continuous (a : Fin 3 → ℚ) : Continuous (scalarCurve a) := by
  unfold scalarCurve powerValue
  fun_prop

theorem BlockData.I_denotes (b : BlockData) (hp : b.physical.Positive) :
    (b.I : ℝ)=(b.duration : ℝ)*∫ theta in (0 : ℝ)..1, b.delta2 hp theta := by
  have int (p : Fin 3 → Pieces) :
      IntervalIntegrable (fun theta => ‖fieldCurve p theta‖^2) volume 0 1 :=
    ((fieldCurve_continuous p).norm.pow 2).intervalIntegrable _ _
  simp_rw [b.delta2_flux hp]
  rw [intervalIntegral.integral_add
    ((((int b.alpha).div_const 4).add ((int b.beta).const_mul _)).const_mul _)
    (((int b.fluxA).add ((int b.fluxB).div_const _)).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((int b.alpha).div_const 4) ((int b.beta).const_mul _),
    intervalIntegral.integral_add (int b.fluxA) ((int b.fluxB).div_const _),
    intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul]
  simp only [← RationalScales.Q_cast]
  simp only [time_square_denotes,BlockData.I,Rat.cast_mul,Rat.cast_add,Rat.cast_div,
    Rat.cast_ofNat,RationalScales.real]

theorem BlockData.K_denotes (b : BlockData) :
    (b.K : ℝ)=(b.duration : ℝ)*∫ theta in (0 : ℝ)..1,
      (b.physical.R : ℝ)*(scalarCurve b.kappa theta)^2 := by
  rw [intervalIntegral.integral_const_mul,scalar_time_denotes]
  simp [BlockData.K,mul_assoc]

theorem BlockData.I_nonneg (b : BlockData) (hv : b.Valid) : 0 ≤ b.I := by
  have hQ : 0 < b.physical.Q := by
    unfold RationalScales.Q
    positivity [hv.1.1,hv.1.2.2.2.1]
  unfold BlockData.I
  exact mul_nonneg hv.2.le (add_nonneg
    (mul_nonneg (div_nonneg hv.1.1.le hv.1.2.2.1.le)
      (add_nonneg (div_nonneg (time_square_nonneg b.alpha) (by norm_num))
        (mul_nonneg hQ.le (time_square_nonneg b.beta))))
    (mul_nonneg (div_nonneg hv.1.1.le (mul_nonneg hv.1.2.2.1.le hv.1.2.2.2.1.le))
      (add_nonneg (time_square_nonneg b.fluxA)
        (div_nonneg (time_square_nonneg b.fluxB) hQ.le))))

theorem BlockData.K_nonneg (b : BlockData) (hv : b.Valid) : 0 ≤ b.K := by
  unfold BlockData.K
  exact mul_nonneg (mul_nonneg hv.2.le hv.1.2.2.2.2.le) (scalar_time_nonneg b.kappa)

theorem endpointEnergy_denotes (p : RationalScales) (v B : Primal) (eta : ℚ) :
    (endpointEnergy p v B eta : ℝ) =
      ((p.rho : ℝ)*(p.h : ℝ)*
        (‖denote (forwardPieces (primalLocal v))‖^2+‖denote (primalLocal v)‖^2/(p.Q : ℝ)+
          (p.q2 : ℝ)*‖denote (primalLocal B)‖^2)+(p.R : ℝ)*(eta : ℝ)^2)/2 := by
  simp only [endpointEnergy,norm_denote_sq,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_ofNat]

theorem parameterScales_positive (p : Fin 6 → ℚ) (hp : ∀ i,0<p i) (m : Fin 3) :
    (parameterScales p m).Positive := by
  have hw : (0 : ℚ) < (waveX m : ℚ)^2+(waveY m : ℚ)^2 := by
    fin_cases m <;> norm_num [waveX,waveY]
  have hq := mul_pos (sq_pos_of_pos (hp 5)) hw
  exact ⟨hp 0,hp 1,hp 2,hq,add_pos (mul_pos (hp 1) (hp 3)) (mul_pos (hp 4) hq)⟩

theorem CellData.block_valid (c : CellData) (hc : c.Valid) (m : Fin 3) (p : Fin 2) :
    (c.block m p).Valid := ⟨parameterScales_positive c.parameters hc.1 m,hc.2⟩

theorem CellData.block_positive (c : CellData) (hc : c.Valid) (m : Fin 3) (p : Fin 2) :
    (c.block m p).physical.Positive := parameterScales_positive c.parameters hc.1 m

theorem CellData.I_nonneg (c : CellData) (hc : c.Valid) : 0 ≤ c.I := by
  exact sum_nonneg (fun m _ => sum_nonneg (fun p _ =>
    (c.block m p).I_nonneg (c.block_valid hc m p)))

theorem CellData.K_nonneg (c : CellData) (hc : c.Valid) : 0 ≤ c.K := by
  exact sum_nonneg (fun m _ => sum_nonneg (fun p _ =>
    (c.block m p).K_nonneg (c.block_valid hc m p)))

end
end Navier.FreeSurface.PiecewiseCharge
