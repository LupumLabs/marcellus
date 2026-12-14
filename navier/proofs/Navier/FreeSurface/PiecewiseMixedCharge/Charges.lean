import Navier.FreeSurface.PiecewiseCharge.ModalMoments
import Navier.FreeSurface.PiecewiseCharge.Degrees

/-! The fixed normal-curvature split of the original three stored values.
The old reference, dual words and charge meanings are not modified. -/

namespace Navier.FreeSurface.PiecewiseMixedCharge

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical Navier.Semantics.FreeSurfacePrimitive
open Navier.FreeSurface.PiecewiseCharge
open TensorCell

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def betaEta (b : BlockData) : ℚ := scalarPowers b.eta 2
def piPowers : Fin 3 → ℚ := ![1/3,-4/3,1]
def lambdaPowers (b : BlockData) (i : Fin 3) : ℚ := -b.physical.R*betaEta b*piPowers i
def alphaMix (b : BlockData) (i : Fin 3) : Pieces := b.alpha i-constants (lambdaPowers b i)
def Cbar2 (b : BlockData) : ℚ := b.physical.q2*b.physical.h/b.physical.rho

theorem betaEta_values (b : BlockData) :
    betaEta b=3*b.eta 0-(9/2)*b.eta 1+(3/2)*b.eta 2 := by
  rfl

theorem lambdaPowers_values (b : BlockData) :
    lambdaPowers b= ![-b.physical.R*betaEta b/3,
      4*b.physical.R*betaEta b/3,-b.physical.R*betaEta b] := by
  funext i
  fin_cases i <;> simp [lambdaPowers,piPowers] <;> ring

theorem lambda_curve (b : BlockData) (theta : ℝ) :
    scalarCurve (lambdaPowers b) theta=
      -(b.physical.R : ℝ)*(betaEta b : ℝ)*(theta-1/3)*(theta-1) := by
  change ((-b.physical.R*betaEta b*(1/3) : ℚ) : ℝ)+
    theta*((-b.physical.R*betaEta b*(-4/3) : ℚ) : ℝ)+
    theta^2*((-b.physical.R*betaEta b*1 : ℚ) : ℝ)=_
  push_cast
  ring

theorem lambda_stage_one (b : BlockData) : scalarCurve (lambdaPowers b) (1/3)=0 := by
  rw [lambda_curve]
  ring

theorem lambda_stage_two (b : BlockData) : scalarCurve (lambdaPowers b) 1=0 := by
  rw [lambda_curve]
  ring

theorem lambda_source (b : BlockData) :
    scalarCurve (lambdaPowers b) 0=-(b.physical.R : ℝ)*(betaEta b : ℝ)/3 := by
  rw [lambda_curve]
  ring

theorem lambda_scalar_moment (b : BlockData) :
    scalarTimeMoment (lambdaPowers b)=(2/135)*(b.physical.R*betaEta b)^2 := by
  simp only [scalarTimeMoment,Fin.sum_univ_three,lambdaPowers,piPowers,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  norm_num
  ring

theorem alphaMix_degree (b : BlockData) (i : Fin 3) : HasDegree 9 (alphaMix b i) :=
  (b.alpha_degree i).sub (HasDegree.constants _ _)

theorem alpha_shift (p : Scales) (c ct z : L2) (eta N S l : ℝ) :
    PiecewiseCharge.alpha p c ct z eta (N-l) S=
      PiecewiseCharge.alpha p c ct z eta N S-l • one := by
  unfold PiecewiseCharge.alpha
  module

theorem alphaMix_field (b : BlockData) (theta : ℝ) :
    fieldCurve (alphaMix b) theta=fieldCurve b.alpha theta-
      scalarCurve (lambdaPowers b) theta • one := by
  simp only [fieldCurve,alphaMix,denote_sub,denote_constant,scalarCurve,powerValue]
  module

theorem alphaMix_curve (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    fieldCurve (alphaMix b) theta=PiecewiseCharge.alpha (b.physical.real hp)
      (powerValue b.c theta) (powerValue b.ct theta) (powerValue b.z theta)
      (scalarCurve (scalarPowers b.eta) theta)
      (scalarCurve (affinePowers b.N) theta-scalarCurve (lambdaPowers b) theta)
      (scalarCurve (affinePowers b.S) theta) := by
  rw [alphaMix_field,b.alpha_curve hp,alpha_shift]

/-- The exact paired subtraction holds for every canonical clamped H2 test. -/
theorem poloidal_remainder_all_tests (b : BlockData) (hp : b.physical.Positive)
    (theta : ℝ) (x : L2) :
    poloidalResidual (b.physical.real hp) (powerValue b.c theta) (powerValue b.ct theta)
      (scalarCurve (scalarPowers b.eta) theta) (scalarCurve (affinePowers b.N) theta)
      (scalarCurve (affinePowers b.S) theta) x-
        scalarCurve (lambdaPowers b) theta*trace (K x)=
      inner ℝ (fieldCurve (alphaMix b) theta) (K x)+
        inner ℝ (fieldCurve b.beta theta) (x+(b.physical.real hp).Q • K (K x)) := by
  rw [b.poloidal_all_tests hp,alphaMix_field,inner_sub_left,real_inner_smul_left]
  change _ = (inner ℝ (fieldCurve b.alpha theta) (K x)-
    scalarCurve (lambdaPowers b) theta*trace (K x))+_
  ring

def blockDelta2 (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) : ℝ :=
  deltaW2 (b.physical.real hp) (powerValue b.c theta) (powerValue b.ct theta)
      (powerValue b.z theta) (scalarCurve (scalarPowers b.eta) theta)
      (scalarCurve (affinePowers b.N) theta-scalarCurve (lambdaPowers b) theta)
      (scalarCurve (affinePowers b.S) theta)+
    deltaB2 (b.physical.real hp) (powerValue b.d theta) (powerValue b.dt theta)
      (powerValue b.zB theta) (scalarCurve (affinePowers b.gt) theta)

theorem blockDelta2_flux (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    blockDelta2 b hp theta=(b.physical.real hp).h/(b.physical.real hp).mu*
      (‖fieldCurve (alphaMix b) theta‖^2/4+(b.physical.real hp).Q*‖fieldCurve b.beta theta‖^2)+
      (b.physical.real hp).h/((b.physical.real hp).mu*(b.physical.real hp).q2)*
        (‖fieldCurve b.fluxA theta‖^2+‖fieldCurve b.fluxB theta‖^2/(b.physical.real hp).Q) := by
  rw [alphaMix_curve b hp,b.beta_curve hp,b.fluxA_curve hp,b.fluxB_curve hp]
  rfl

theorem blockDelta2_nonneg (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    0≤blockDelta2 b hp theta :=
  add_nonneg (deltaW2_nonneg _ _ _ _ _ _ _) (deltaB2_nonneg _ _ _ _ _)

theorem blockDelta2_continuous (b : BlockData) (hp : b.physical.Positive) :
    Continuous (blockDelta2 b hp) := by
  have h : Continuous (fun theta => (b.physical.real hp).h/(b.physical.real hp).mu*
      (‖fieldCurve (alphaMix b) theta‖^2/4+(b.physical.real hp).Q*‖fieldCurve b.beta theta‖^2)+
      (b.physical.real hp).h/((b.physical.real hp).mu*(b.physical.real hp).q2)*
        (‖fieldCurve b.fluxA theta‖^2+‖fieldCurve b.fluxB theta‖^2/(b.physical.real hp).Q)) :=
    (continuous_const.mul (((fieldCurve_continuous (alphaMix b)).norm.pow 2 |>.div_const 4).add
      (continuous_const.mul ((fieldCurve_continuous b.beta).norm.pow 2)))).add
      (continuous_const.mul (((fieldCurve_continuous b.fluxA).norm.pow 2).add
        (((fieldCurve_continuous b.fluxB).norm.pow 2).div_const _)))
  exact h.congr (fun theta => (blockDelta2_flux b hp theta).symm)

def blockIMix (b : BlockData) : ℚ := b.duration*
  ((b.physical.h/b.physical.mu)*
      (timeProductMoment (alphaMix b) (alphaMix b)/4+b.physical.Q*timeProductMoment b.beta b.beta)+
    b.physical.h/(b.physical.mu*b.physical.q2)*
      (timeProductMoment b.fluxA b.fluxA+timeProductMoment b.fluxB b.fluxB/b.physical.Q))

def blockJ (b : BlockData) : ℚ := b.duration*
  (Cbar2 b*scalarTimeMoment (lambdaPowers b)+b.physical.R*scalarTimeMoment b.kappa)

def blockG2 (b : BlockData) (theta : ℝ) : ℝ :=
  (Cbar2 b : ℝ)*(scalarCurve (lambdaPowers b) theta)^2+
    (b.physical.R : ℝ)*(scalarCurve b.kappa theta)^2

theorem blockJ_closed (b : BlockData) :
    blockJ b=b.K+(2*b.duration/135)*Cbar2 b*b.physical.R^2*(betaEta b)^2 := by
  unfold blockJ BlockData.K
  rw [lambda_scalar_moment]
  ring

theorem Cbar2_pos (b : BlockData) (hp : b.physical.Positive) : 0<Cbar2 b :=
  div_pos (mul_pos hp.2.2.2.1 hp.1) hp.2.1

theorem blockG2_nonneg (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    0≤blockG2 b theta := by
  unfold blockG2
  positivity [show (0 : ℝ)<(Cbar2 b : ℝ) by exact_mod_cast Cbar2_pos b hp,
    show (0 : ℝ)<(b.physical.R : ℝ) by exact_mod_cast hp.2.2.2.2]

theorem blockG2_continuous (b : BlockData) : Continuous (blockG2 b) := by
  unfold blockG2
  exact (continuous_const.mul ((scalarCurve_continuous _).pow 2)).add
    (continuous_const.mul ((scalarCurve_continuous _).pow 2))

theorem blockIMix_denotes (b : BlockData) (hp : b.physical.Positive) :
    (blockIMix b : ℝ)=(b.duration : ℝ)*∫ theta in (0 : ℝ)..1,blockDelta2 b hp theta := by
  have int (a : Fin 3 → Pieces) : IntervalIntegrable (fun theta => ‖fieldCurve a theta‖^2)
      volume 0 1 := ((fieldCurve_continuous a).norm.pow 2).intervalIntegrable _ _
  simp_rw [blockDelta2_flux b hp]
  rw [intervalIntegral.integral_add
    ((((int (alphaMix b)).div_const 4).add ((int b.beta).const_mul _)).const_mul _)
    (((int b.fluxA).add ((int b.fluxB).div_const _)).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((int (alphaMix b)).div_const 4) ((int b.beta).const_mul _),
    intervalIntegral.integral_add (int b.fluxA) ((int b.fluxB).div_const _),
    intervalIntegral.integral_div,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul]
  simp only [← RationalScales.Q_cast]
  simp only [time_square_denotes,blockIMix,Rat.cast_mul,Rat.cast_add,Rat.cast_div,
    Rat.cast_ofNat,RationalScales.real]

theorem blockJ_denotes (b : BlockData) :
    (blockJ b : ℝ)=(b.duration : ℝ)*∫ theta in (0 : ℝ)..1,blockG2 b theta := by
  unfold blockG2
  rw [intervalIntegral.integral_add
    ((((scalarCurve_continuous _).pow 2).intervalIntegrable _ _).const_mul _)
    ((((scalarCurve_continuous _).pow 2).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    scalar_time_denotes,scalar_time_denotes]
  simp only [blockJ,Rat.cast_mul,Rat.cast_add]

theorem blockIMix_nonneg (b : BlockData) (hb : b.Valid) : 0≤blockIMix b := by
  have hQ : 0<b.physical.Q := by
    unfold RationalScales.Q
    positivity [hb.1.1,hb.1.2.2.2.1]
  unfold blockIMix
  exact mul_nonneg hb.2.le (add_nonneg
    (mul_nonneg (div_nonneg hb.1.1.le hb.1.2.2.1.le)
      (add_nonneg (div_nonneg (time_square_nonneg (alphaMix b)) (by norm_num))
        (mul_nonneg hQ.le (time_square_nonneg b.beta))))
    (mul_nonneg (div_nonneg hb.1.1.le (mul_pos hb.1.2.2.1 hb.1.2.2.2.1).le)
      (add_nonneg (time_square_nonneg b.fluxA)
        (div_nonneg (time_square_nonneg b.fluxB) hQ.le))))

theorem blockJ_nonneg (b : BlockData) (hb : b.Valid) : 0≤blockJ b := by
  unfold blockJ
  exact mul_nonneg hb.2.le (add_nonneg
    (mul_nonneg (Cbar2_pos b hb.1).le (scalar_time_nonneg _))
    (mul_nonneg hb.1.2.2.2.2.le (scalar_time_nonneg _)))

theorem alphaMix_of_zero_curvature (b : BlockData) (zero : betaEta b=0) :
    alphaMix b=b.alpha := by
  have hzero : PiecewiseCharge.constants (0 : ℚ)=0 := by
    funext e
    exact Polynomial.C.map_zero
  funext i
  simp [alphaMix,lambdaPowers,zero,hzero]

theorem blockIMix_of_zero_curvature (b : BlockData) (zero : betaEta b=0) :
    blockIMix b=b.I := by
  unfold blockIMix
  rw [alphaMix_of_zero_curvature b zero]
  rfl

theorem blockJ_of_zero_curvature (b : BlockData) (zero : betaEta b=0) : blockJ b=b.K := by
  rw [blockJ_closed,zero]
  ring

def modeIMix (c : CellData) (m : Fin 3) : ℚ := ∑ p,blockIMix (c.block m p)
def modeJ (c : CellData) (m : Fin 3) : ℚ := ∑ p,blockJ (c.block m p)
def cellIMix (c : CellData) : ℚ := ∑ m,modeIMix c m
def cellJ (c : CellData) : ℚ := ∑ m,modeJ c m

theorem modeIMix_nonneg (c : CellData) (hc : c.Valid) (m : Fin 3) : 0≤modeIMix c m :=
  sum_nonneg (fun p _ => blockIMix_nonneg _ (c.block_valid hc m p))
theorem modeJ_nonneg (c : CellData) (hc : c.Valid) (m : Fin 3) : 0≤modeJ c m :=
  sum_nonneg (fun p _ => blockJ_nonneg _ (c.block_valid hc m p))
theorem cellIMix_nonneg (c : CellData) (hc : c.Valid) : 0≤cellIMix c :=
  sum_nonneg (fun m _ => modeIMix_nonneg c hc m)
theorem cellJ_nonneg (c : CellData) (hc : c.Valid) : 0≤cellJ c :=
  sum_nonneg (fun m _ => modeJ_nonneg c hc m)

theorem cellJ_closed (c : CellData) :
    cellJ c=c.K+(2*c.duration/135)*∑ m,∑ p,
      Cbar2 (c.block m p)*(c.block m p).physical.R^2*(betaEta (c.block m p))^2 := by
  simp only [cellJ,modeJ,blockJ_closed,CellData.K,sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro p _
  change (2*c.duration/135)*Cbar2 (c.block m p)*(c.block m p).physical.R^2*
    (betaEta (c.block m p))^2=(2*c.duration/135)*
      (Cbar2 (c.block m p)*(c.block m p).physical.R^2*(betaEta (c.block m p))^2)
  ring

end
end Navier.FreeSurface.PiecewiseMixedCharge
