import Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory

/-! The exact residual charge of a decoded reference against a declared kinetic load.

The stepper declares per mode and phase a kinetic load in `Primal` words `Λ` at the time nodes
`0, 1/3, 1`, quadratic in time as the state is: its slope pieces are `primalPowers Λ`, its
curvature `Λc = derivativePieces Λ`, and the load is the inclusion of the test velocity of
curvature `Λc` and no transverse part (`declaredLoad`). Its mass dual pairs with a test of
curvature `x` as `ρ h (⟨K K Λc, K K x⟩ + ⟨K Λc, K x⟩ / Q)` (`test_mass_pair`), which is the rate
term of the poloidal residual: against the load plus the declared load the residual is the
poloidal residual at the rate `ct - Λc` (`declared_apply_test`). In `BlockData.alpha` the rate
enters only through `-(ρ h / Q) Vt - ρ h tail (forward Vt)`, so the declared flux is
`α_Λ = α + (ρ h / Q) Λ + ρ h tail (forward Λ)` (`declaredAlpha`, `declaredAlpha_denotes`), inside
the same polynomial and dual flux machinery; `β` and the transverse fluxes do not change. The
declared charge `I_Λ` is `BlockData.I` with `α_Λ` in place of `α` (`declaredI`), and it bounds the
residual over the cell (`declared_full_charge`), the analogue of `residual_full_charge`; zero
words give the landed charge, `I_Λ = I` (`declaredI_zero`, `modeDeclaredI_zero`). With traction
and mismatch words the declared loads of a history give `DeclaredCells`
(`declaredCells_of_words`). -/

namespace Navier.FreeSurface.PiecewiseCharge.DeclaredCharge

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceModeKineticTrace
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.DriftLoad
open Navier.Semantics.DriftDeclared (actualResidual_declared)
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate ModalBounds ModalMoments
open DriftDeclared DriftDeclaredHistory DriftHistory
open History (semanticStart semanticStart_real_succ)

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

/-! ### The block -/

/-- The curvature of a declared load in time powers: `Λc_i = derivativePieces (primalPowers Λ i)`. -/
def declaredCurvature (lam : Fin 3 → Primal) (i : Fin 3) : L2 :=
  denote (derivativePieces (primalPowers lam i))

/-- The slope pieces of a declared load are `K` of its curvature. -/
theorem declared_canonical (lam : Fin 3 → Primal) (i : Fin 3) :
    denote (primalPowers lam i) = K (declaredCurvature lam i) :=
  (primal_canonical _).symm

/-- The declared poloidal flux `α_Λ = α + (ρ h / Q) Λ + ρ h tail (forward Λ)`. -/
def declaredAlpha (b : BlockData) (lam : Fin 3 → Primal) (i : Fin 3) : Pieces :=
  b.alpha i + (b.physical.rho * b.physical.h / b.physical.Q) • primalPowers lam i +
    (b.physical.rho * b.physical.h) • tailPieces (forwardPieces (primalPowers lam i))

/-- The declared charge of a block: `BlockData.I` with `α_Λ` in place of `α`. -/
def declaredI (b : BlockData) (lam : Fin 3 → Primal) : ℚ := b.duration *
  ((b.physical.h / b.physical.mu) *
      (timeProductMoment (declaredAlpha b lam) (declaredAlpha b lam) / 4 +
        b.physical.Q * timeProductMoment b.beta b.beta) +
    b.physical.h / (b.physical.mu * b.physical.q2) *
      (timeProductMoment b.fluxA b.fluxA + timeProductMoment b.fluxB b.fluxB / b.physical.Q))

/-- Zero words declare no load: the curvature vanishes. -/
theorem declaredCurvature_zero (i : Fin 3) : declaredCurvature (fun _ => 0) i = 0 := by
  have zero : primalPowers (fun _ : Fin 3 => (0 : Primal)) i = 0 := by
    funext e
    fin_cases i <;> simp [primalPowers, interpolate, primalLocal, primalNode, localShape]
  rw [declaredCurvature, zero, derivativePieces_zero, denote_zero]

/-- **The declared flux.** `α_Λ` denotes the poloidal flux at the rate `ct - Λc`. -/
theorem declaredAlpha_denotes (b : BlockData) (hp : b.physical.Positive) (lam : Fin 3 → Primal)
    (i : Fin 3) :
    denote (declaredAlpha b lam i) = PiecewiseCharge.alpha (b.physical.real hp) (b.c i)
      (b.ct i - declaredCurvature lam i) (b.z i) (scalarPowers b.eta i) (affinePowers b.N i)
      (affinePowers b.S i) := by
  rw [declaredAlpha, denote_add, denote_add, denote_smul, denote_smul, b.alpha_denotes hp,
    ← Kstar_denote, ← K_denote, declared_canonical]
  simp only [PiecewiseCharge.alpha, map_sub, smul_sub, ← RationalScales.Q_cast]
  simp only [RationalScales.real, Rat.cast_mul, Rat.cast_div]
  abel

theorem powerValue_sub {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : Fin 3 → E) (θ : ℝ) :
    powerValue (fun i => a i - b i) θ = powerValue a θ - powerValue b θ := by
  simp only [powerValue, smul_sub]
  abel

/-- The declared flux in time. -/
theorem declaredAlpha_curve (b : BlockData) (hp : b.physical.Positive) (lam : Fin 3 → Primal)
    (θ : ℝ) :
    fieldCurve (declaredAlpha b lam) θ = PiecewiseCharge.alpha (b.physical.real hp)
      (powerValue b.c θ) (powerValue b.ct θ - powerValue (declaredCurvature lam) θ)
      (powerValue b.z θ) (scalarCurve (scalarPowers b.eta) θ) (scalarCurve (affinePowers b.N) θ)
      (scalarCurve (affinePowers b.S) θ) := by
  simp only [fieldCurve, declaredAlpha_denotes b hp lam]
  rw [alpha_power, powerValue_sub]
  rfl

/-- The declared dual flux density of a block at time `θ`. -/
def declaredDelta2 (b : BlockData) (hp : b.physical.Positive) (lam : Fin 3 → Primal) (θ : ℝ) :
    ℝ :=
  deltaW2 (b.physical.real hp) (powerValue b.c θ)
      (powerValue b.ct θ - powerValue (declaredCurvature lam) θ) (powerValue b.z θ)
      (scalarCurve (scalarPowers b.eta) θ) (scalarCurve (affinePowers b.N) θ)
      (scalarCurve (affinePowers b.S) θ) +
    deltaB2 (b.physical.real hp) (powerValue b.d θ) (powerValue b.dt θ) (powerValue b.zB θ)
      (scalarCurve (affinePowers b.gt) θ)

theorem declaredDelta2_flux (b : BlockData) (hp : b.physical.Positive) (lam : Fin 3 → Primal)
    (θ : ℝ) :
    declaredDelta2 b hp lam θ = (b.physical.real hp).h / (b.physical.real hp).mu *
      (‖fieldCurve (declaredAlpha b lam) θ‖ ^ 2 / 4 +
        (b.physical.real hp).Q * ‖fieldCurve b.beta θ‖ ^ 2) +
      (b.physical.real hp).h / ((b.physical.real hp).mu * (b.physical.real hp).q2) *
      (‖fieldCurve b.fluxA θ‖ ^ 2 + ‖fieldCurve b.fluxB θ‖ ^ 2 / (b.physical.real hp).Q) := by
  rw [declaredAlpha_curve b hp, b.beta_curve hp, b.fluxA_curve hp, b.fluxB_curve hp]
  rfl

theorem declaredDelta2_continuous (b : BlockData) (hp : b.physical.Positive)
    (lam : Fin 3 → Primal) : Continuous (declaredDelta2 b hp lam) := by
  have h : Continuous (fun θ =>
      (b.physical.real hp).h / (b.physical.real hp).mu *
        (‖fieldCurve (declaredAlpha b lam) θ‖ ^ 2 / 4 +
          (b.physical.real hp).Q * ‖fieldCurve b.beta θ‖ ^ 2) +
      (b.physical.real hp).h / ((b.physical.real hp).mu * (b.physical.real hp).q2) *
        (‖fieldCurve b.fluxA θ‖ ^ 2 + ‖fieldCurve b.fluxB θ‖ ^ 2 / (b.physical.real hp).Q)) :=
    (continuous_const.mul (((fieldCurve_continuous _).norm.pow 2 |>.div_const 4).add
    (continuous_const.mul ((fieldCurve_continuous _).norm.pow 2)))).add
    (continuous_const.mul (((fieldCurve_continuous _).norm.pow 2).add
      (((fieldCurve_continuous _).norm.pow 2).div_const _)))
  exact h.congr (fun θ => (declaredDelta2_flux b hp lam θ).symm)

/-- The declared charge is the duration times the integral of the declared density. -/
theorem declaredI_denotes (b : BlockData) (hp : b.physical.Positive) (lam : Fin 3 → Primal) :
    (declaredI b lam : ℝ) = (b.duration : ℝ) * ∫ θ in (0 : ℝ)..1, declaredDelta2 b hp lam θ := by
  have int (p : Fin 3 → Pieces) :
      IntervalIntegrable (fun θ => ‖fieldCurve p θ‖ ^ 2) volume 0 1 :=
    ((fieldCurve_continuous p).norm.pow 2).intervalIntegrable _ _
  simp_rw [declaredDelta2_flux b hp lam]
  rw [intervalIntegral.integral_add
    ((((int (declaredAlpha b lam)).div_const 4).add ((int b.beta).const_mul _)).const_mul _)
    (((int b.fluxA).add ((int b.fluxB).div_const _)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((int (declaredAlpha b lam)).div_const 4)
      ((int b.beta).const_mul _),
    intervalIntegral.integral_add (int b.fluxA) ((int b.fluxB).div_const _),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul]
  simp only [← RationalScales.Q_cast]
  simp only [time_square_denotes, declaredI, Rat.cast_mul, Rat.cast_add, Rat.cast_div,
    Rat.cast_ofNat, RationalScales.real]

/-- **No declared load.** Zero words give the landed charge: `I_Λ = I`. -/
theorem declaredI_zero (b : BlockData) (hp : b.physical.Positive) :
    (declaredI b (fun _ => 0) : ℝ) = (b.I : ℝ) := by
  have curvature : declaredCurvature (fun _ => 0) = 0 := funext declaredCurvature_zero
  have density : declaredDelta2 b hp (fun _ => 0) = b.delta2 hp := by
    funext θ
    rw [declaredDelta2, curvature, BlockData.delta2]
    simp only [powerValue, Pi.zero_apply, smul_zero, add_zero, sub_zero]
  rw [declaredI_denotes b hp, density, b.I_denotes hp]

theorem declaredI_nonneg (b : BlockData) (hv : b.Valid) (lam : Fin 3 → Primal) :
    0 ≤ declaredI b lam := by
  have hQ : 0 < b.physical.Q := by
    unfold RationalScales.Q
    positivity [hv.1.1, hv.1.2.2.2.1]
  unfold declaredI
  exact mul_nonneg hv.2.le (add_nonneg
    (mul_nonneg (div_nonneg hv.1.1.le hv.1.2.2.1.le)
      (add_nonneg (div_nonneg (time_square_nonneg _) (by norm_num))
        (mul_nonneg hQ.le (time_square_nonneg b.beta))))
    (mul_nonneg (div_nonneg hv.1.1.le (mul_nonneg hv.1.2.2.1.le hv.1.2.2.2.1.le))
      (add_nonneg (time_square_nonneg b.fluxA)
        (div_nonneg (time_square_nonneg b.fluxB) hQ.le))))

/-! ### The cell -/

/-- The declared charge of mode `m` of a cell, with `Primal` words per phase. -/
def modeDeclaredI (c : CellData) (m : Fin 3) (lam : Fin 2 → Fin 3 → Primal) : ℚ :=
  ∑ p, declaredI (c.block m p) (lam p)

theorem modeDeclaredI_nonneg (c : CellData) (hc : c.Valid) (m : Fin 3)
    (lam : Fin 2 → Fin 3 → Primal) : 0 ≤ modeDeclaredI c m lam :=
  sum_nonneg fun p _ => declaredI_nonneg _ (c.block_valid hc m p) _

/-- **No declared load.** Zero words give the landed mode charge: `I_Λ = modeI`. -/
theorem modeDeclaredI_zero (c : CellData) (hc : c.Valid) (m : Fin 3) :
    (modeDeclaredI c m (fun _ _ => 0) : ℝ) = (modeI c m : ℝ) := by
  simp only [modeDeclaredI, modeI, Rat.cast_sum]
  exact sum_congr rfl fun p _ => declaredI_zero _ (c.block_positive hc m p)

/-- The declared kinetic load of mode `m` over the cell from `start`: the inclusion of the test
velocity of curvature `Λc` per phase and no transverse part. -/
def declaredLoad (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (lam : Fin 2 → Fin 3 → Primal) (t : ℝ) : H (point c hc) (frequency m) :=
  Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (testVelocity c hc m
    (fun p => powerValue (declaredCurvature (lam p)) ((t - start) / (c.duration : ℝ)))
    (fun _ => 0))

theorem declaredLoad_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (lam : Fin 2 → Fin 3 → Primal) : Continuous (declaredLoad c hc m start lam) := by
  unfold declaredLoad testVelocity
  refine (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _).continuous.comp
    ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun p => (strainCoordinates _ _).continuous.comp ?_))
  unfold data
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  · simp only [powerValue]
    fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one, smul_zero]
    exact continuous_const

/-- The poloidal residual at the rate `ct - l` is the residual at `ct` plus the mass pairing of
`l` with the test. -/
theorem poloidalResidual_rate_sub (p : Scales) (c ct l : L2) (eta N S : ℝ) (x : L2) :
    poloidalResidual p c (ct - l) eta N S x = poloidalResidual p c ct eta N S x +
      (p.rho * p.h) * (inner ℝ (K (K l)) (K (K x)) + inner ℝ (K l) (K x) / p.Q) := by
  simp only [poloidalResidual, map_sub, inner_sub_left]
  ring

/-- **The declared residual on a test.** Against the load plus the declared load, the residual
of the decoded reference on the test velocity `(x, y)` is the sum over phases of the poloidal
residual at the rate `ct - Λc` and the transverse residual. -/
theorem declared_apply_test (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ)
    (lam : Fin 2 → Fin 3 → Primal) (x y : Fin 2 → L2) :
    actualResidual _ _ (load c hc m start t + massDual _ _ (declaredLoad c hc m start lam t))
      (form c hc m start t) (rate c hc m start t) (testVelocity c hc m x y) =
      ∑ p, (
        poloidalResidual ((c.block m p).physical.real (c.block_positive hc m p))
          (powerValue (c.block m p).c ((t - start) / (c.duration : ℝ)))
          (powerValue (c.block m p).ct ((t - start) / (c.duration : ℝ)) -
            powerValue (declaredCurvature (lam p)) ((t - start) / (c.duration : ℝ)))
          (scalarCurve (scalarPowers (c.block m p).eta) ((t - start) / (c.duration : ℝ)))
          (scalarCurve (affinePowers (c.block m p).N) ((t - start) / (c.duration : ℝ)))
          (scalarCurve (affinePowers (c.block m p).S) ((t - start) / (c.duration : ℝ))) (x p) +
        transverseResidual ((c.block m p).physical.real (c.block_positive hc m p))
          (powerValue (c.block m p).d ((t - start) / (c.duration : ℝ)))
          (powerValue (c.block m p).dt ((t - start) / (c.duration : ℝ)))
          (scalarCurve (affinePowers (c.block m p).gt) ((t - start) / (c.duration : ℝ))) (y p)) := by
  rw [actualResidual_declared, add_apply]
  have base := residual_apply_test c hc m start t x y
  change ModalCandidate.residual c hc m start (load c hc m start) t (testVelocity c hc m x y) +
    _ = _
  rw [base, kineticLoad_apply, declaredLoad, test_mass_pair, ← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  rw [poloidalResidual_rate_sub]
  simp only [RationalScales.real, CellData.block, RationalScales.Q, Scales.Q, parameterScales,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_add, map_zero, inner_zero_left, mul_zero, add_zero]
  ring

/-- The declared dual flux density of mode `m`, the sum over phases. -/
def modeDeclaredDelta2 (c : CellData) (hc : c.Valid) (m : Fin 3) (lam : Fin 2 → Fin 3 → Primal)
    (θ : ℝ) : ℝ :=
  ∑ p, declaredDelta2 (c.block m p) (c.block_positive hc m p) (lam p) θ

theorem modeDeclaredDelta2_nonneg (c : CellData) (hc : c.Valid) (m : Fin 3)
    (lam : Fin 2 → Fin 3 → Primal) (θ : ℝ) : 0 ≤ modeDeclaredDelta2 c hc m lam θ :=
  sum_nonneg fun _ _ => add_nonneg (deltaW2_nonneg _ _ _ _ _ _ _) (deltaB2_nonneg _ _ _ _ _)

/-- The declared residual squared on a test is at most the declared density times the squared
test norm. -/
theorem declared_test_bound (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ)
    (lam : Fin 2 → Fin 3 → Primal) (x y : Fin 2 → L2) :
    (actualResidual _ _ (load c hc m start t + massDual _ _ (declaredLoad c hc m start lam t))
      (form c hc m start t) (rate c hc m start t) (testVelocity c hc m x y)) ^ 2 ≤
      modeDeclaredDelta2 c hc m lam ((t - start) / (c.duration : ℝ)) *
        ‖testVelocity c hc m x y‖ ^ 2 := by
  rw [declared_apply_test, test_norm]
  let theta := (t - start) / (c.duration : ℝ)
  let p := (parameterScales c.parameters m).real (parameterScales_positive c.parameters hc.1 m)
  let rw := fun i : Fin 2 => poloidalResidual p
    (powerValue (c.block m i).c theta)
    (powerValue (c.block m i).ct theta - powerValue (declaredCurvature (lam i)) theta)
    (scalarCurve (scalarPowers (c.block m i).eta) theta)
    (scalarCurve (affinePowers (c.block m i).N) theta)
    (scalarCurve (affinePowers (c.block m i).S) theta) (x i)
  let rb := fun i : Fin 2 => transverseResidual p
    (powerValue (c.block m i).d theta) (powerValue (c.block m i).dt theta)
    (scalarCurve (affinePowers (c.block m i).gt) theta) (y i)
  let dw := fun i : Fin 2 => deltaW2 p
    (powerValue (c.block m i).c theta)
    (powerValue (c.block m i).ct theta - powerValue (declaredCurvature (lam i)) theta)
    (powerValue (c.block m i).z theta) (scalarCurve (scalarPowers (c.block m i).eta) theta)
    (scalarCurve (affinePowers (c.block m i).N) theta)
    (scalarCurve (affinePowers (c.block m i).S) theta)
  let db := fun i : Fin 2 => deltaB2 p
    (powerValue (c.block m i).d theta) (powerValue (c.block m i).dt theta)
    (powerValue (c.block m i).zB theta) (scalarCurve (affinePowers (c.block m i).gt) theta)
  have each (i : Fin 2) : (rw i + rb i) ^ 2 ≤
      (dw i + db i) * (poloidalDissipation p (x i) + transverseDissipation p (y i)) := by
    have h := sum_dual_bound
      ![rw i, rb i] ![dw i, db i] ![poloidalDissipation p (x i), transverseDissipation p (y i)]
      (by intro j; fin_cases j; exact deltaW2_nonneg _ _ _ _ _ _ _; exact deltaB2_nonneg _ _ _ _ _)
      (by intro j; fin_cases j; exact poloidalDissipation_nonneg _ _;
          exact transverseDissipation_nonneg _ _)
      (by intro j; fin_cases j; exact poloidal_dual_bound _ _ _ _ _ _ _ _;
          exact transverse_dual_bound _ _ _ _ _ _)
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  exact sum_dual_bound (fun i => rw i + rb i) (fun i => dw i + db i)
    (fun i => poloidalDissipation p (x i) + transverseDissipation p (y i))
    (fun i => add_nonneg (deltaW2_nonneg _ _ _ _ _ _ _) (deltaB2_nonneg _ _ _ _ _))
    (fun i => add_nonneg (poloidalDissipation_nonneg _ _) (transverseDissipation_nonneg _ _)) each

/-- The declared residual squared is at most the declared density. -/
theorem declared_norm_sq (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ)
    (lam : Fin 2 → Fin 3 → Primal) :
    ‖actualResidual _ _ (load c hc m start t + massDual _ _ (declaredLoad c hc m start lam t))
      (form c hc m start t) (rate c hc m start t)‖ ^ 2 ≤
      modeDeclaredDelta2 c hc m lam ((t - start) / (c.duration : ℝ)) := by
  have hd := modeDeclaredDelta2_nonneg c hc m lam ((t - start) / (c.duration : ℝ))
  have bound : ‖actualResidual _ _ (load c hc m start t +
      massDual _ _ (declaredLoad c hc m start lam t)) (form c hc m start t)
        (rate c hc m start t)‖ ≤
      Real.sqrt (modeDeclaredDelta2 c hc m lam ((t - start) / (c.duration : ℝ))) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    obtain ⟨x, y, rfl⟩ := testVelocity_surjective c hc m v
    have h := declared_test_bound c hc m start t lam x y
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hd] using h
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr bound |>.trans_eq (Real.sq_sqrt hd)

theorem modeDeclaredDelta2_continuous (c : CellData) (hc : c.Valid) (m : Fin 3)
    (lam : Fin 2 → Fin 3 → Primal) : Continuous (modeDeclaredDelta2 c hc m lam) := by
  unfold modeDeclaredDelta2
  exact continuous_finsetSum _ (fun p _ => declaredDelta2_continuous _ _ _)

theorem modeDeclaredI_denotes (c : CellData) (hc : c.Valid) (m : Fin 3)
    (lam : Fin 2 → Fin 3 → Primal) :
    (modeDeclaredI c m lam : ℝ) =
      (c.duration : ℝ) * ∫ θ in (0 : ℝ)..1, modeDeclaredDelta2 c hc m lam θ := by
  simp only [modeDeclaredI, Rat.cast_sum, modeDeclaredDelta2]
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    exact sum_congr rfl fun p _ => declaredI_denotes (c.block m p) (c.block_positive hc m p) (lam p)
  · intro p _
    exact (declaredDelta2_continuous _ _ _).intervalIntegrable _ _

/-- The declared residual is continuous in time. -/
theorem declared_residual_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (lam : Fin 2 → Fin 3 → Primal) :
    Continuous fun t => actualResidual _ _
      (load c hc m start t + massDual _ _ (declaredLoad c hc m start lam t))
      (form c hc m start t) (rate c hc m start t) :=
  residual_continuous c hc m start _
    ((load_continuous c hc m start).add
      ((massDualMap _ _).continuous.comp (declaredLoad_continuous c hc m start lam)))

/-- **The declared charge.** Over the cell the residual of the decoded reference against the
load plus the declared load is at most the declared charge `I_Λ` of the mode. -/
theorem declared_full_charge (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (lam : Fin 2 → Fin 3 → Primal) :
    (∫ t in start..start + (c.duration : ℝ), ‖actualResidual _ _
      (load c hc m start t + massDual _ _ (declaredLoad c hc m start lam t))
      (form c hc m start t) (rate c hc m start t)‖ ^ 2) ≤ (modeDeclaredI c m lam : ℝ) := by
  rw [modeDeclaredI_denotes c hc m lam, ← physical_time_integral _ _ start
    (ne_of_gt (by exact_mod_cast hc.2))]
  apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right (by exact_mod_cast hc.2.le))
    (((declared_residual_continuous c hc m start lam).norm.pow 2).intervalIntegrable _ _)
    (((modeDeclaredDelta2_continuous c hc m lam).comp (by fun_prop)).intervalIntegrable _ _)
  intro t _
  exact declared_norm_sq c hc m start t lam

/-! ### The history -/

/-- **Declared loads from words.** Per radius cell `n` and mode `m` the declared load of the
`Primal` words `Λ n m` (per phase, at the nodes `0, 1/3, 1`), declared charges `I n m` above the
exact `I_Λ`, and traction and mismatch words above the cell's: the declared data of the
history. -/
theorem declaredCells_of_words (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (cf : Fin 3 → ℝ → DriftCoefficients) (words : ℕ → Fin 3 → Fin 2 → Fin 3 → Primal)
    (I T Z : ℕ → Fin 3 → ℝ)
    (charge : ∀ n, n < N → ∀ m, (modeDeclaredI (h.cell n) m (words n m) : ℝ) ≤ I n m)
    (traction : ∀ n, n < N → ∀ m,
      cellTraction (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (cf m) ≤ T n m)
    (mismatch : ∀ n, n < N → ∀ m,
      cellMismatch (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (cf m)
        (declaredLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (words n m)) ≤
          Z n m) :
    DeclaredCells h hv initial N cf
      (fun n m => declaredLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
        (words n m)) I T Z where
  memLp n _ m := continuous_time_memLp (declaredLoad_continuous _ _ m _ _)
  charged n hn m := by
    have whole := declared_full_charge (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (words n m)
    rw [semanticStart_real_succ]
    exact whole.trans (charge n hn m)
  traction := traction
  mismatch := mismatch

end

end Navier.FreeSurface.PiecewiseCharge.DeclaredCharge

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredCurvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredCurvature

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declared_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declared_canonical

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredAlpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredAlpha

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredI

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredCurvature_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredCurvature_zero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredAlpha_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredAlpha_denotes

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.powerValue_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.powerValue_sub

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredAlpha_curve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredAlpha_curve

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredDelta2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredDelta2

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredDelta2_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredDelta2_flux

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredDelta2_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredDelta2_continuous

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredI_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredI_denotes

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredI_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredI_zero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredI_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredI_nonneg

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredI

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredI_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredI_nonneg

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredI_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredI_zero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredLoad

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredLoad_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredLoad_continuous

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.poloidalResidual_rate_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.poloidalResidual_rate_sub

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declared_apply_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declared_apply_test

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredDelta2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredDelta2

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredDelta2_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredDelta2_nonneg

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declared_test_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declared_test_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declared_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declared_norm_sq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredDelta2_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredDelta2_continuous

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredI_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.modeDeclaredI_denotes

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declared_residual_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declared_residual_continuous

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declared_full_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declared_full_charge

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredCells_of_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredCharge.declaredCells_of_words
