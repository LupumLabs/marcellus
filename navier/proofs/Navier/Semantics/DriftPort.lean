import Navier.Semantics.DriftLoad
import Navier.Semantics.DriftShearForm
import Navier.Semantics.FreeSurfaceModeSharpTrace
import Navier.Semantics.FreeSurfaceModeDissipativePort

/-! The drift load as a port that spends dissipation.

At one time, with `v` the strain test, `x` the state and `u = velocity x`: advection is skew;
the shear is P1 (`shear_kinetic_le`); the jet, with the test values moved onto the slopes by
`Kstar` and the top term `⟨J z, z⟩ = 0` dropped, is the kernel `J_x - q ^ 2 h K (U χ)` against
the slopes and the normal trace `z`, closed by the sharp trace; the lift is the complex kernel
`(C_x - q ^ 2 h Kstar Ĉ_z', C_x' + q ^ 2 h Kstar Ĉ_z)` against the slopes and the height; the
tangential traction spends `e2` of the dissipation through `velocity_trace_bound`. Rates on
`‖x‖ ^ 2 = 2 E`, in native norms (`‖f‖_y = √h ‖f‖`):
* main `(α ^ 2 M / (2 e1 ν) + e1 (1 + 1 / θ) ν q ^ 4 h ^ 2) / 2`, `M = h ^ 2 ∫ (1 - s) U ^ 2`;
* jet `|α| √(h q tanh (q h)) / q * ‖J_x - q ^ 2 h K (U χ)‖`;
* lift `|α| √(ρ h / R) / (2 q) * √(‖C_r‖ ^ 2 + ‖C_i‖ ^ 2)`;
* surface `μ α ^ 2 q U_s ^ 2 / (8 e2 R)`.
Main and jet are charged on the kinetic norm with share `e1 (1 + θ)`, lift and surface on the
energy with share `e2`. Any certified main bound `MainBound g ε κ` (share `ε` of the poloidal
dissipation, `κ` on the poloidal kinetic energy) replaces P1: its rate on `‖x‖ ^ 2` is `κ / 2`,
and P1 is the case `ε = e1 (1 + θ)`, `κ = 2 mainRate`. -/

namespace Navier.Semantics.DriftPort

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction FreeSurfaceModeCrosswind
open DriftKernel DriftLoad DriftShearNative DriftShearForm FreeSurfaceModeSharpTrace
open FreeSurfaceModeDissipativePort
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### Profile functionals and rates -/

/-- `u` is an absolutely continuous drift speed with native derivative `h g`. -/
structure SpeedOf (p : Point) (g : L2) (u : ℝ → ℝ) : Prop where
  continuous : AbsolutelyContinuousOnInterval u 0 1
  derivative : ∀ᵐ s ∂unitMeasure, HasDerivAt u (p.1.depth * g s) s

/-- Kinematic viscosity `ν = μ / ρ`. -/
def kinematic (p : Point) : ℝ := p.1.viscosity / p.1.density

/-- The jet kernel `J_x - q ^ 2 h K (U χ)`. -/
def jetKernel (p : Point) (k : Frequency) (j : L2 × L2) : L2 :=
  j.1 - (waveNumber k ^ 2 * p.1.depth) • K j.2

/-- The real part `C_x - q ^ 2 h Kstar Ĉ_z'` of the lift kernel. -/
def liftReal (p : Point) (k : Frequency) (l : (L2 × L2) × (L2 × L2)) : L2 :=
  l.1.1 - (waveNumber k ^ 2 * p.1.depth) • Kstar l.2.2

/-- The imaginary part `C_x' + q ^ 2 h Kstar Ĉ_z` of the lift kernel. -/
def liftImag (p : Point) (k : Frequency) (l : (L2 × L2) × (L2 × L2)) : L2 :=
  l.1.2 + (waveNumber k ^ 2 * p.1.depth) • Kstar l.2.1

/-- Norm of the complex lift kernel. -/
def liftNorm (p : Point) (k : Frequency) (l : (L2 × L2) × (L2 × L2)) : ℝ :=
  Real.sqrt (‖liftReal p k l‖ ^ 2 + ‖liftImag p k l‖ ^ 2)

/-- Main rate at profile moment `M`. -/
def mainRate (p : Point) (k : Frequency) (e1 θ M : ℝ) : ℝ :=
  (windWave k ^ 2 * M / (2 * e1 * kinematic p) +
    e1 * (1 + 1 / θ) * kinematic p * waveNumber k ^ 4 * p.1.depth ^ 2) / 2

/-- Jet rate at jet kernel norm `J`. -/
def jetRate (p : Point) (k : Frequency) (J : ℝ) : ℝ :=
  |windWave k| * Real.sqrt (p.1.depth * (waveNumber k * Real.tanh (waveNumber k * p.1.depth))) /
    waveNumber k * J

/-- Lift rate at lift kernel norm `C`. -/
def liftRate (p : Point) (k : Frequency) (C : ℝ) : ℝ :=
  |windWave k| * Real.sqrt (p.1.density * p.1.depth / restoringWeight p k) / (2 * waveNumber k) * C

/-- Surface rate at surface speed `s`. -/
def surfaceRate (p : Point) (k : Frequency) (e2 s : ℝ) : ℝ :=
  p.1.viscosity * windWave k ^ 2 * waveNumber k * s ^ 2 / (8 * e2 * restoringWeight p k)

/-- The four rates at the words `M, J, C, s`. -/
def cellRate (p : Point) (k : Frequency) (e1 e2 θ M J C s : ℝ) : ℝ :=
  mainRate p k e1 θ M + jetRate p k J + liftRate p k C + surfaceRate p k e2 s

/-- The drift rate at coefficients `c` and speed `u`. -/
def driftRate (p : Point) (k : Frequency) (e1 e2 θ : ℝ) (c : DriftCoefficients) (u : ℝ → ℝ) : ℝ :=
  cellRate p k e1 e2 θ (nativeMoment p.1.depth u) ‖jetKernel p k (jet c)‖
    (liftNorm p k (lift c)) (surface c)

/-- The rates at the words `J, C, s` with a supplied main coefficient `K` on the poloidal
kinetic energy; `K / 2` is its rate on `‖x‖ ^ 2 = 2 E`. -/
def suppliedCellRate (p : Point) (k : Frequency) (e2 K J C s : ℝ) : ℝ :=
  K / 2 + jetRate p k J + liftRate p k C + surfaceRate p k e2 s

/-- The drift rate at coefficients `c` with a supplied main coefficient `K`. -/
def suppliedRate (p : Point) (k : Frequency) (e2 K : ℝ) (c : DriftCoefficients) : ℝ :=
  suppliedCellRate p k e2 K ‖jetKernel p k (jet c)‖ (liftNorm p k (lift c)) (surface c)

section Rates

variable (p : Point) (k : Frequency)

private theorem kinematic_pos : 0 < kinematic p := div_pos p.2.viscosity p.2.density

private theorem tanh_mul_pos : 0 < waveNumber k * Real.tanh (waveNumber k * p.1.depth) := by
  have := sharpTraceConstant_pos p k
  unfold sharpTraceConstant at this
  exact (div_pos_iff_of_pos_right p.2.density).1 this

/-- The main rate is nonnegative. -/
theorem mainRate_nonneg {e1 θ M : ℝ} (weight : 0 < e1) (split : 0 < θ) (moment : 0 ≤ M) :
    0 ≤ mainRate p k e1 θ M := by
  have := kinematic_pos p
  unfold mainRate
  positivity

/-- The cell rate is nonnegative. -/
theorem cellRate_nonneg {e1 e2 θ M J C s : ℝ} (weight : 0 < e1) (split : 0 < θ) (share : 0 < e2)
    (moment : 0 ≤ M) (jet : 0 ≤ J) (lift : 0 ≤ C) : 0 ≤ cellRate p k e1 e2 θ M J C s := by
  have := mainRate_nonneg p k weight split moment
  have := restoringWeight_pos p k
  have := waveNumber_pos k
  have := p.2.viscosity
  unfold cellRate jetRate liftRate surfaceRate
  positivity

/-- The rates are monotone in the profile functionals. -/
theorem cellRate_mono {e1 e2 θ M J C s M' J' C' s' : ℝ} (weight : 0 < e1) (share : 0 < e2)
    (hM : M ≤ M') (hJ : J ≤ J') (hC : C ≤ C') (hs : |s| ≤ s') :
    cellRate p k e1 e2 θ M J C s ≤ cellRate p k e1 e2 θ M' J' C' s' := by
  have ν := kinematic_pos p
  have R := restoringWeight_pos p k
  have q := waveNumber_pos k
  have μ := p.2.viscosity
  have main : windWave k ^ 2 * M / (2 * e1 * kinematic p) ≤
      windWave k ^ 2 * M' / (2 * e1 * kinematic p) := by
    gcongr
  have square : s ^ 2 ≤ s' ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) hs 2
  have surface : p.1.viscosity * windWave k ^ 2 * waveNumber k * s ^ 2 ≤
      p.1.viscosity * windWave k ^ 2 * waveNumber k * s' ^ 2 := by gcongr
  unfold cellRate mainRate jetRate liftRate surfaceRate
  gcongr

/-- P1 is the supplied rate at twice the main rate. -/
theorem cellRate_eq_supplied (e1 e2 θ M J C s : ℝ) :
    cellRate p k e1 e2 θ M J C s = suppliedCellRate p k e2 (2 * mainRate p k e1 θ M) J C s := by
  unfold cellRate suppliedCellRate
  ring

/-- The P1 drift rate is the supplied rate at twice the main rate. -/
theorem driftRate_eq_supplied (e1 e2 θ : ℝ) (c : DriftCoefficients) (u : ℝ → ℝ) :
    driftRate p k e1 e2 θ c u =
      suppliedRate p k e2 (2 * mainRate p k e1 θ (nativeMoment p.1.depth u)) c :=
  cellRate_eq_supplied p k _ _ _ _ _ _ _

/-- The supplied rates are monotone in the main coefficient and the profile functionals. -/
theorem suppliedCellRate_mono {e2 K J C s K' J' C' s' : ℝ} (share : 0 < e2) (hK : K ≤ K')
    (hJ : J ≤ J') (hC : C ≤ C') (hs : |s| ≤ s') :
    suppliedCellRate p k e2 K J C s ≤ suppliedCellRate p k e2 K' J' C' s' := by
  have R := restoringWeight_pos p k
  have q := waveNumber_pos k
  have μ := p.2.viscosity
  have square : s ^ 2 ≤ s' ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) hs 2
  have surface : p.1.viscosity * windWave k ^ 2 * waveNumber k * s ^ 2 ≤
      p.1.viscosity * windWave k ^ 2 * waveNumber k * s' ^ 2 := by gcongr
  unfold suppliedCellRate jetRate liftRate surfaceRate
  gcongr

/-- The main kernel row: with the check of `shear_rate_of_check_d6` at stress `τ` the main rate
at the step moment is at most `k_main` plus the curvature term. -/
theorem mainRate_le_of_check {e1 θ τ t S kmain : ℝ} (weight : 0 < e1) (stress : S = τ / p.1.viscosity)
    (check : (4 - 3.141592) * windWave k ^ 2 * τ ^ 2 * t ^ 2 ≤
      4 * 3.141592 * e1 * p.1.viscosity * p.1.density * kmain) :
    mainRate p k e1 θ (DriftShearBound.stepMoment S (kinematic p) t) ≤
      kmain + e1 * (1 + 1 / θ) * kinematic p * waveNumber k ^ 4 * p.1.depth ^ 2 / 2 := by
  have row := DriftShearBound.shear_rate_of_check_d6 p.2.viscosity p.2.density rfl stress weight check
  unfold mainRate kinematic
  linarith

end Rates

/-! ### The five terms on the diagonal -/

section Work

variable (p : Point) (k : Frequency)

private theorem pairwise_mulL_turn (U : Lp ℝ ∞ unitMeasure) (F : PhasePair) :
    inner ℝ (pairwise mulL U F) (pairTurn F) = 0 := by
  rw [inner_pairTurn, pairwise_apply, pairwise_apply, mulL_inner U (F 1) (F 0),
    real_inner_comm (mulL U (F 0)) (F 1), sub_self]

/-- Advection is skew. -/
theorem advection_skew (U : Lp ℝ ∞ unitMeasure) (u : H p k) : advection p k U u u = 0 := by
  rw [advection_apply, pairwise_mulL_turn, pairwise_mulL_turn]
  ring

/-- The shear volume on an included strain element is the native production `formShear`. -/
theorem shearVolume_inclusion (g : L2) (v : V p k) :
    shearVolume p k g (inclusion p k v) (inclusion p k v) = formShear p k (windWave k) g v := by
  set d : Fin 2 → L2 := fun i => (strainCoordinates p k).symm (v i) 0 with hd
  have product : ∀ i j : Fin 2,
      (fun s => inner ℝ ((shearMul g (K (d i)) : L2) s) ((K (d j) : L2) s)) =ᵐ[unitMeasure]
        fun s => tail (K (d i)) s * g s * primitive (d j) s := by
    intro i j
    filter_upwards [shearMul_coe g (K (d i)), K_coe (d j)] with s hm hK
    rw [hm, hK]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have pairing : ∀ i j : Fin 2, inner ℝ (pairwise shearMul g (slopes p k (inclusion p k v)) i)
      (slopes p k (inclusion p k v) j) = ∫ s, tail (K (d i)) s * g s * primitive (d j) s ∂unitMeasure := by
    intro i j
    rw [pairwise_apply, slopes_inclusion, slopes_inclusion, L2.inner_def]
    exact integral_congr_ae (product i j)
  have integrable : ∀ i j : Fin 2,
      Integrable (fun s => tail (K (d i)) s * g s * primitive (d j) s) unitMeasure := fun i j =>
    (L2.integrable_inner (𝕜 := ℝ) (shearMul g (K (d i))) (K (d j))).congr (product i j)
  have integrand : ∀ s, g s * inner ℝ (phaseTurn (slopeAt (phaseProfile p k v) s))
      (tailAt (phaseProfile p k v) s) =
      tail (K (d 0)) s * g s * primitive (d 1) s - tail (K (d 1)) s * g s * primitive (d 0) s := by
    intro s
    rw [turn_inner]
    change g s * (primitive (d 1) s * (primitive (K (d 0)) 1 - primitive (K (d 0)) s) -
      primitive (d 0) s * (primitive (K (d 1)) 1 - primitive (K (d 1)) s)) = _
    simp only [tail, trace_primitive]
    ring
  rw [shearVolume_apply, inner_pairTurn, pairing 0 1, pairing 1 0]
  unfold formShear nativeShear
  simp only [integrand]
  rw [← unitIntegral_eq_interval, integral_sub (integrable 0 1) (integrable 1 0)]
  ring

/-- A main bound at one time, in the right-hand shape of `shear_form_le`: the production of the
shear `g` spends `ε` of the poloidal dissipation and charges `κ` on the poloidal kinetic
energy. P1 is one instance; a sharper certificate is another. -/
def MainBound (g : L2) (ε κ : ℝ) : Prop :=
  ∀ v : V p k, |formShear p k (windWave k) g v| ≤
    ε * ‖poloidalV p k v‖ ^ 2 + κ * (‖poloidalH p k (inclusion p k v)‖ ^ 2 / 2)

/-- P1 is a main bound: share `e1 (1 + θ)`, coefficient twice the main rate. -/
theorem mainBound_of_speed {e1 θ : ℝ} {g : L2} {u : ℝ → ℝ} (weight : 0 < e1) (split : 0 < θ)
    (profile : SpeedOf p g u) :
    MainBound p k g (e1 * (1 + θ)) (2 * mainRate p k e1 θ (nativeMoment p.1.depth u)) := by
  intro v
  have twice : 2 * mainRate p k e1 θ (nativeMoment p.1.depth u) =
      windWave k ^ 2 * nativeMoment p.1.depth u / (2 * e1 * kinematic p) +
        e1 * (1 + 1 / θ) * kinematic p * waveNumber k ^ 4 * p.1.depth ^ 2 := by
    unfold mainRate
    ring
  rw [twice]
  exact shear_form_le p k rfl weight split profile.continuous profile.derivative v

/-- A main bound on the diagonal of the shear volume: share `ε` of the dissipation, rate `κ / 2`
on the kinetic norm. -/
theorem shear_le_of_main {ε κ : ℝ} {g : L2} (fraction : 0 ≤ ε) (rate : 0 ≤ κ)
    (main : MainBound p k g ε κ) (w : W p k) :
    shearVolume p k g (inclusion p k (formVelocity p k w)) (inclusion p k (formVelocity p k w)) ≤
      ε * ‖formVelocity p k w‖ ^ 2 + κ / 2 * ‖inclusion p k (formVelocity p k w)‖ ^ 2 := by
  rw [shearVolume_inclusion]
  have bound := main (formVelocity p k w)
  have strain : ‖poloidalV p k (formVelocity p k w)‖ ^ 2 ≤ ‖formVelocity p k w‖ ^ 2 := by
    have sectors := V_inner_split p k (formVelocity p k w) (formVelocity p k w)
    simp only [real_inner_self_eq_norm_sq] at sectors
    nlinarith [sq_nonneg ‖transverseV p k (formVelocity p k w)‖]
  have kinetic : ‖poloidalH p k (inclusion p k (formVelocity p k w))‖ ^ 2 ≤
      ‖inclusion p k (formVelocity p k w)‖ ^ 2 := by
    have sectors := H_inner_split p k (inclusion p k (formVelocity p k w))
      (inclusion p k (formVelocity p k w))
    simp only [real_inner_self_eq_norm_sq] at sectors
    nlinarith [sq_nonneg ‖transverseH p k (inclusion p k (formVelocity p k w))‖]
  nlinarith [le_abs_self (formShear p k (windWave k) g (formVelocity p k w)),
    mul_le_mul_of_nonneg_left strain fraction, mul_le_mul_of_nonneg_left kinetic rate]

/-- P1 on the diagonal of the shear volume. -/
theorem shear_le {e1 θ : ℝ} {g : L2} {u : ℝ → ℝ} (weight : 0 < e1) (split : 0 < θ)
    (profile : SpeedOf p g u) (w : W p k) :
    shearVolume p k g (inclusion p k (formVelocity p k w)) (inclusion p k (formVelocity p k w)) ≤
      e1 * (1 + θ) * ‖formVelocity p k w‖ ^ 2 +
        mainRate p k e1 θ (nativeMoment p.1.depth u) * ‖inclusion p k (formVelocity p k w)‖ ^ 2 := by
  have rate := mainRate_nonneg p k weight split (nativeMoment_nonneg p.1.depth u)
  have bound := shear_le_of_main p k (by positivity) (by linarith)
    (mainBound_of_speed p k weight split profile) w
  rwa [mul_div_cancel_left₀ _ two_ne_zero] at bound

private theorem outer_trace (w : PhaseVector) (u : H p k) :
    inner ℝ (outer one w) (slopes p k u) = inner ℝ w (normalTrace p k u) := by
  rw [outer_inner_one, ← normalTrace_slopes, ← normalTrace_slopes, PiLp.inner_apply,
    Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem turn_trace (z : PhaseVector) : inner ℝ (-phaseTurn z) z = 0 := by
  rw [inner_neg_left, real_inner_comm, FreeSurfaceModePortStability.phaseTurn_orthogonal, neg_zero]

/-- The jet on the diagonal: the top term drops and the kernel is `jetKernel`. -/
theorem jVolume_diagonal (j : L2 × L2) (u : H p k) :
    jVolume p k j (normalTrace p k u) u = windWave k * (p.1.density / waveNumber k ^ 2) *
      inner ℝ (outer (jetKernel p k j) (-phaseTurn (normalTrace p k u))) (slopes p k u) := by
  have q := (waveNumber_pos k).ne'
  have kstar : Kstar j.2 = trace j.2 • one - K j.2 := rfl
  rw [jVolume_apply, values_eq, outer_inner_K, kstar, map_sub, map_smul, sub_apply, smul_apply,
    inner_sub_left, real_inner_smul_left, outer_trace, turn_trace, jetKernel, map_sub, map_smul,
    sub_apply, smul_apply, inner_sub_left, real_inner_smul_left]
  field_simp
  ring

/-- The jet port: `|T_J| ≤ jetRate ‖u‖ ^ 2`. -/
theorem jWork_le (j : L2 × L2) (u : H p k) :
    |jVolume p k j (normalTrace p k u) u| ≤ jetRate p k ‖jetKernel p k j‖ * ‖u‖ ^ 2 := by
  have q := waveNumber_pos k
  have ρ := p.2.density
  have h := p.2.depth
  have tq := tanh_mul_pos p k
  set z := normalTrace p k u
  set S := slopes p k u
  set T := Real.sqrt (p.1.depth * (waveNumber k * Real.tanh (waveNumber k * p.1.depth)))
  have T0 : 0 ≤ T := Real.sqrt_nonneg _
  have T2 : T ^ 2 = p.1.depth * (waveNumber k * Real.tanh (waveNumber k * p.1.depth)) :=
    Real.sq_sqrt (by positivity)
  have trace := normalTrace_sharp_norm_sq_le p k u
  have slope := slopes_norm_sq_le p k u
  have readers : p.1.density / waveNumber k ^ 2 * (‖z‖ * ‖S‖) ≤ T / waveNumber k * ‖u‖ ^ 2 := by
    have left : 0 ≤ p.1.density / waveNumber k ^ 2 * (‖z‖ * ‖S‖) := by positivity
    have right : 0 ≤ T / waveNumber k * ‖u‖ ^ 2 := by positivity
    apply (sq_le_sq₀ left right).1
    have sharp : ‖z‖ ^ 2 ≤ waveNumber k * Real.tanh (waveNumber k * p.1.depth) / p.1.density *
        ‖u‖ ^ 2 := trace
    have product : ‖z‖ ^ 2 * ‖S‖ ^ 2 ≤
        waveNumber k * Real.tanh (waveNumber k * p.1.depth) / p.1.density * ‖u‖ ^ 2 *
          (waveNumber k ^ 2 * p.1.depth / p.1.density * ‖u‖ ^ 2) :=
      mul_le_mul sharp slope (sq_nonneg _) (by positivity)
    calc (p.1.density / waveNumber k ^ 2 * (‖z‖ * ‖S‖)) ^ 2
        = (p.1.density / waveNumber k ^ 2) ^ 2 * (‖z‖ ^ 2 * ‖S‖ ^ 2) := by ring
      _ ≤ (p.1.density / waveNumber k ^ 2) ^ 2 *
          (waveNumber k * Real.tanh (waveNumber k * p.1.depth) / p.1.density * ‖u‖ ^ 2 *
            (waveNumber k ^ 2 * p.1.depth / p.1.density * ‖u‖ ^ 2)) := by gcongr
      _ = (T / waveNumber k * ‖u‖ ^ 2) ^ 2 := by
          have expand : (T / waveNumber k * ‖u‖ ^ 2) ^ 2 = T ^ 2 / waveNumber k ^ 2 * ‖u‖ ^ 4 := by
            ring
          rw [expand, T2]
          field_simp
  rw [jVolume_diagonal]
  have kernel := outer_inner_le (jetKernel p k j) (-phaseTurn z) S
  rw [norm_neg, phaseTurn_norm] at kernel
  calc |windWave k * (p.1.density / waveNumber k ^ 2) *
        inner ℝ (outer (jetKernel p k j) (-phaseTurn z)) S|
      = |windWave k| * (p.1.density / waveNumber k ^ 2) *
          |inner ℝ (outer (jetKernel p k j) (-phaseTurn z)) S| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < p.1.density / waveNumber k ^ 2)]
    _ ≤ |windWave k| * (p.1.density / waveNumber k ^ 2) * (‖jetKernel p k j‖ * ‖z‖ * ‖S‖) := by
        gcongr
    _ = |windWave k| * ‖jetKernel p k j‖ * (p.1.density / waveNumber k ^ 2 * (‖z‖ * ‖S‖)) := by
        ring
    _ ≤ |windWave k| * ‖jetKernel p k j‖ * (T / waveNumber k * ‖u‖ ^ 2) := by gcongr
    _ = jetRate p k ‖jetKernel p k j‖ * ‖u‖ ^ 2 := by
        unfold jetRate
        ring

/-- The lift on the slopes: the value kernels move to `Kstar` and join the complex kernel. -/
theorem cVolume_slopes (l : (L2 × L2) × (L2 × L2)) (η : PhaseVector) (u : H p k) :
    cVolume p k l η u = windWave k * (p.1.density / waveNumber k ^ 2) *
      inner ℝ (outer (liftReal p k l) (-phaseTurn η) + outer (liftImag p k l) η) (slopes p k u) := by
  have q := (waveNumber_pos k).ne'
  rw [cVolume_apply, values_eq, inner_sub_left, outer_inner_K, outer_inner_K, inner_add_left,
    inner_add_left]
  simp only [liftReal, liftImag, outer_inner, inner_sub_left, inner_add_left,
    real_inner_smul_left]
  field_simp
  ring

/-- The lift port: `|T_C| ≤ liftRate ‖x‖ ^ 2`. -/
theorem cWork_le (l : (L2 × L2) × (L2 × L2)) (x : X p k) :
    |cVolume p k l (physicalHeight p k x) (velocity p k x)| ≤ liftRate p k (liftNorm p k l) * ‖x‖ ^ 2 := by
  have q := waveNumber_pos k
  have ρ := p.2.density
  have h := p.2.depth
  have R := restoringWeight_pos p k
  set η := physicalHeight p k x
  set S := slopes p k (velocity p k x)
  set T := Real.sqrt (p.1.density * p.1.depth / restoringWeight p k)
  have T0 : 0 ≤ T := Real.sqrt_nonneg _
  have T2 : T ^ 2 = p.1.density * p.1.depth / restoringWeight p k := Real.sq_sqrt (by positivity)
  have energy := state_norm_sq p k x
  have slope := slopes_norm_sq_le p k (velocity p k x)
  have height : restoringWeight p k * ‖η‖ ^ 2 = ‖heightEnergy p k x‖ ^ 2 := by
    rw [← heightEnergy_physicalHeight p k x, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      heightScale_sq]
  have readers : p.1.density / waveNumber k ^ 2 * (‖η‖ * ‖S‖) ≤ T / (2 * waveNumber k) * ‖x‖ ^ 2 := by
    have left : 0 ≤ p.1.density / waveNumber k ^ 2 * (‖η‖ * ‖S‖) := by positivity
    have right : 0 ≤ T / (2 * waveNumber k) * ‖x‖ ^ 2 := by positivity
    apply (sq_le_sq₀ left right).1
    have amgm : 4 * (‖velocity p k x‖ ^ 2 * ‖heightEnergy p k x‖ ^ 2) ≤ (‖x‖ ^ 2) ^ 2 := by
      rw [energy]
      nlinarith [sq_nonneg (‖velocity p k x‖ ^ 2 - ‖heightEnergy p k x‖ ^ 2)]
    have product : ‖η‖ ^ 2 * ‖S‖ ^ 2 ≤ ‖heightEnergy p k x‖ ^ 2 / restoringWeight p k *
        (waveNumber k ^ 2 * p.1.depth / p.1.density * ‖velocity p k x‖ ^ 2) := by
      have hη : ‖η‖ ^ 2 = ‖heightEnergy p k x‖ ^ 2 / restoringWeight p k := by
        rw [← height]
        field_simp
      rw [hη]
      exact mul_le_mul_of_nonneg_left slope (by positivity)
    calc (p.1.density / waveNumber k ^ 2 * (‖η‖ * ‖S‖)) ^ 2
        = (p.1.density / waveNumber k ^ 2) ^ 2 * (‖η‖ ^ 2 * ‖S‖ ^ 2) := by ring
      _ ≤ (p.1.density / waveNumber k ^ 2) ^ 2 * (‖heightEnergy p k x‖ ^ 2 / restoringWeight p k *
          (waveNumber k ^ 2 * p.1.depth / p.1.density * ‖velocity p k x‖ ^ 2)) := by gcongr
      _ = T ^ 2 / (4 * waveNumber k ^ 2) *
          (4 * (‖velocity p k x‖ ^ 2 * ‖heightEnergy p k x‖ ^ 2)) := by
          rw [T2]
          field_simp
      _ ≤ T ^ 2 / (4 * waveNumber k ^ 2) * (‖x‖ ^ 2) ^ 2 := by gcongr
      _ = (T / (2 * waveNumber k) * ‖x‖ ^ 2) ^ 2 := by
          field_simp
          ring
  rw [cVolume_slopes]
  have cauchy := turn_cauchy (liftReal p k l) (liftImag p k l) η S
  calc |windWave k * (p.1.density / waveNumber k ^ 2) *
        inner ℝ (outer (liftReal p k l) (-phaseTurn η) + outer (liftImag p k l) η) S|
      = |windWave k| * (p.1.density / waveNumber k ^ 2) *
          |inner ℝ (outer (liftReal p k l) (-phaseTurn η) + outer (liftImag p k l) η) S| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < p.1.density / waveNumber k ^ 2)]
    _ ≤ |windWave k| * (p.1.density / waveNumber k ^ 2) * (liftNorm p k l * ‖η‖ * ‖S‖) := by
        unfold liftNorm
        gcongr
    _ = |windWave k| * liftNorm p k l * (p.1.density / waveNumber k ^ 2 * (‖η‖ * ‖S‖)) := by ring
    _ ≤ |windWave k| * liftNorm p k l * (T / (2 * waveNumber k) * ‖x‖ ^ 2) := by
        have := Real.sqrt_nonneg (‖liftReal p k l‖ ^ 2 + ‖liftImag p k l‖ ^ 2)
        gcongr
    _ = liftRate p k (liftNorm p k l) * ‖x‖ ^ 2 := by
        unfold liftRate
        ring

private theorem young {x y e : ℝ} (positive : 0 < e) : x * y ≤ e * y ^ 2 + x ^ 2 / (4 * e) := by
  have square : e * y ^ 2 + x ^ 2 / (4 * e) - x * y = (x - 2 * e * y) ^ 2 / (4 * e) := by
    field_simp
    ring
  have : 0 ≤ (x - 2 * e * y) ^ 2 / (4 * e) := by positivity
  linarith

/-- The surface port: the tangential traction spends `e2` of the dissipation. -/
theorem tangential_le {e2 : ℝ} (share : 0 < e2) (s : ℝ) (w : W p k) :
    tangential p k s (formPhysicalHeight p k w) (formVelocity p k w) ≤
      e2 * ‖formVelocity p k w‖ ^ 2 + surfaceRate p k e2 s * ‖stateInclusion p k w‖ ^ 2 := by
  have q := waveNumber_pos k
  have μ := p.2.viscosity
  have R := restoringWeight_pos p k
  have trace := velocity_trace_bound p k (formVelocity p k w)
  have spent : 2 * p.1.viscosity * waveNumber k *
      ‖longitudinalVelocityTrace p k (formVelocity p k w)‖ ^ 2 ≤ ‖formVelocity p k w‖ ^ 2 := by
    nlinarith [sq_nonneg ‖normalVelocityTrace p k (formVelocity p k w)‖,
      sq_nonneg ‖transverseVelocityTrace p k (formVelocity p k w)‖,
      mul_pos (mul_pos μ q) (by norm_num : (0 : ℝ) < 2)]
  set η := formPhysicalHeight p k w
  set L := longitudinalVelocityTrace p k (formVelocity p k w)
  have height : restoringWeight p k * ‖η‖ ^ 2 ≤ ‖stateInclusion p k w‖ ^ 2 := by
    have scaled : heightScale p k • η = formHeightEnergy p k w := by
      change heightScale p k • ((heightScale p k)⁻¹ • formHeightEnergy p k w) = _
      rw [smul_smul, mul_inv_cancel₀ (heightScale_pos p k).ne', one_smul]
    have hη : restoringWeight p k * ‖η‖ ^ 2 = ‖formHeightEnergy p k w‖ ^ 2 := by
      rw [← scaled, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, heightScale_sq]
    rw [hη, state_norm_sq, stateInclusion_heightEnergy]
    nlinarith [sq_nonneg ‖velocity p k (stateInclusion p k w)‖]
  set A := |windWave k * p.1.viscosity * waveNumber k * s| * ‖η‖
  have pairing : tangential p k s η (formVelocity p k w) ≤ A * ‖L‖ := by
    rw [tangential_apply]
    have cauchy := abs_real_inner_le_norm η L
    calc windWave k * p.1.viscosity * waveNumber k * (s * inner ℝ η L)
        = windWave k * p.1.viscosity * waveNumber k * s * inner ℝ η L := by ring
      _ ≤ |windWave k * p.1.viscosity * waveNumber k * s * inner ℝ η L| := le_abs_self _
      _ = |windWave k * p.1.viscosity * waveNumber k * s| * |inner ℝ η L| := abs_mul _ _
      _ ≤ |windWave k * p.1.viscosity * waveNumber k * s| * (‖η‖ * ‖L‖) := by gcongr
      _ = A * ‖L‖ := by ring
  have e : 0 < e2 * (2 * p.1.viscosity * waveNumber k) := by positivity
  have split := young (x := A) (y := ‖L‖) e
  have square : A ^ 2 / (4 * (e2 * (2 * p.1.viscosity * waveNumber k))) =
      surfaceRate p k e2 s * (restoringWeight p k * ‖η‖ ^ 2) := by
    unfold surfaceRate
    rw [mul_pow, sq_abs]
    field_simp
    ring
  have rate : 0 ≤ surfaceRate p k e2 s := by
    unfold surfaceRate
    positivity
  have spentScaled := mul_le_mul_of_nonneg_left spent share.le
  have heightScaled := mul_le_mul_of_nonneg_left height rate
  nlinarith

end Work

/-! ### The port bound -/

section Port

variable (p : Point) (k : Frequency)

/-- A larger rate keeps a dissipative port bound. -/
theorem dissipative_rate_mono {a b ε : ℝ} {g : ℝ → StrongDual ℝ (V p k)} {e : ℝ → W p k}
    {κ κ' : ℝ → ℝ} (port : DissipativePortBound p k g e ε κ a b)
    (larger : ∀ᵐ t ∂timeMeasure a b, κ t ≤ κ' t) : DissipativePortBound p k g e ε κ' a b := by
  unfold DissipativePortBound at port ⊢
  filter_upwards [port, larger] with t bound le
  nlinarith [mul_le_mul_of_nonneg_right le (sq_nonneg ‖stateInclusion p k (e t)‖)]

/-- With a main bound almost everywhere on the cell, advection, shear and jet are a kinetic port
with share `ε` and rate `κ / 2` plus the jet rate. -/
theorem drift_kinetic_bound_of_main {a b ε : ℝ} {κ : ℝ → ℝ} {c : ℝ → DriftCoefficients}
    {e : ℝ → W p k} (fraction : 0 ≤ ε) (rate : ∀ t ∈ Icc a b, 0 ≤ κ t)
    (main : ∀ᵐ t ∂timeMeasure a b, MainBound p k (shear (c t)) ε (κ t)) :
    DissipativeKineticBound p k (fun t => driftKinetic p k (c t) (e t)) e ε
      (fun t => κ t / 2 + jetRate p k ‖jetKernel p k (jet (c t))‖) a b := by
  unfold DissipativeKineticBound
  filter_upwards [main, ae_restrict_mem measurableSet_Icc] with t bound member
  have production := shear_le_of_main p k fraction (rate t member) bound (e t)
  have port := jWork_le p k (jet (c t)) (inclusion p k (formVelocity p k (e t)))
  have absolute := le_abs_self (jVolume p k (jet (c t))
    (normalTrace p k (inclusion p k (formVelocity p k (e t)))) (inclusion p k (formVelocity p k (e t))))
  rw [driftKinetic_apply, kineticVolume_apply, stateInclusion_velocity, advection_skew]
  linarith

/-- Advection, shear and jet: a kinetic port with share `e1 (1 + θ)`. -/
theorem drift_kinetic_bound {a b e1 θ : ℝ} {c : ℝ → DriftCoefficients} {u : ℝ → ℝ → ℝ}
    {e : ℝ → W p k} (weight : 0 < e1) (split : 0 < θ)
    (profile : ∀ᵐ t ∂timeMeasure a b, SpeedOf p (shear (c t)) (u t)) :
    DissipativeKineticBound p k (fun t => driftKinetic p k (c t) (e t)) e (e1 * (1 + θ))
      (fun t => mainRate p k e1 θ (nativeMoment p.1.depth (u t)) +
        jetRate p k ‖jetKernel p k (jet (c t))‖) a b := by
  have general := drift_kinetic_bound_of_main p k (c := c) (e := e) (ε := e1 * (1 + θ))
    (κ := fun t => 2 * mainRate p k e1 θ (nativeMoment p.1.depth (u t))) (by positivity)
    (fun t _ => by
      have := mainRate_nonneg p k weight split (nativeMoment_nonneg p.1.depth (u t))
      linarith)
    (by
      filter_upwards [profile] with t speed
      exact mainBound_of_speed p k weight split speed)
  unfold DissipativeKineticBound at general ⊢
  filter_upwards [general] with t bound
  rwa [mul_div_cancel_left₀ _ two_ne_zero] at bound

/-- Lift and tangential traction: an energy port with share `e2`. -/
theorem drift_height_bound {a b e2 : ℝ} {c : ℝ → DriftCoefficients} {e : ℝ → W p k}
    (share : 0 < e2) :
    DissipativePortBound p k (fun t => driftHeight p k (c t) (e t)) e e2
      (fun t => liftRate p k (liftNorm p k (lift (c t))) + surfaceRate p k e2 (surface (c t))) a b := by
  unfold DissipativePortBound
  refine ae_of_all _ fun t => ?_
  have port := cWork_le p k (lift (c t)) (stateInclusion p k (e t))
  have traction := tangential_le p k share (surface (c t)) (e t)
  have absolute := le_abs_self (cVolume p k (lift (c t))
    (physicalHeight p k (stateInclusion p k (e t))) (velocity p k (stateInclusion p k (e t))))
  rw [driftHeight_apply, heightVolume_apply]
  change cVolume p k (lift (c t)) (physicalHeight p k (stateInclusion p k (e t)))
      (velocity p k (stateInclusion p k (e t))) + _ ≤ _
  linarith

/-- With a main bound almost everywhere on the cell, the drift load is a dissipative port: share
`ε + e2` of the dissipation and the supplied rate on the energy. The state need not be
poloidal. -/
theorem drift_port_bound_of_main {a b ε e2 : ℝ} {κ : ℝ → ℝ} {c : ℝ → DriftCoefficients}
    {e : ℝ → W p k} (fraction : 0 ≤ ε) (share : 0 < e2) (rate : ∀ t ∈ Icc a b, 0 ≤ κ t)
    (main : ∀ᵐ t ∂timeMeasure a b, MainBound p k (shear (c t)) ε (κ t)) :
    DissipativePortBound p k (fun t => driftLoad p k (c t) (e t)) e (ε + e2)
      (fun t => suppliedRate p k e2 (κ t) (c t)) a b := by
  have kinetic := dissipative_of_kinetic
    (drift_kinetic_bound_of_main p k (e := e) fraction rate main)
    (fun t member => by
      have := rate t member
      have := waveNumber_pos k
      have : 0 ≤ jetRate p k ‖jetKernel p k (jet (c t))‖ := by unfold jetRate; positivity
      linarith)
  have total := dissipative_budget kinetic (drift_height_bound p k (c := c) (e := e) share)
  unfold DissipativePortBound at total ⊢
  filter_upwards [total] with t bound
  simp only [Pi.add_apply, add_apply] at bound
  rw [driftLoad_apply]
  unfold suppliedRate suppliedCellRate
  linarith

/-- The drift load is a dissipative port: share `e1 (1 + θ) + e2` of the dissipation and the sum
of the four rates on the energy. The state need not be poloidal. -/
theorem drift_port_bound {a b e1 e2 θ : ℝ} {c : ℝ → DriftCoefficients} {u : ℝ → ℝ → ℝ}
    {e : ℝ → W p k} (weight : 0 < e1) (split : 0 < θ) (share : 0 < e2)
    (profile : ∀ᵐ t ∂timeMeasure a b, SpeedOf p (shear (c t)) (u t)) :
    DissipativePortBound p k (fun t => driftLoad p k (c t) (e t)) e (e1 * (1 + θ) + e2)
      (fun t => driftRate p k e1 e2 θ (c t) (u t)) a b := by
  apply dissipative_rate_mono p k (drift_port_bound_of_main p k (c := c) (e := e)
    (ε := e1 * (1 + θ)) (κ := fun t => 2 * mainRate p k e1 θ (nativeMoment p.1.depth (u t)))
    (by positivity) share
    (fun t _ => by
      have := mainRate_nonneg p k weight split (nativeMoment_nonneg p.1.depth (u t))
      linarith)
    (by
      filter_upwards [profile] with t speed
      exact mainBound_of_speed p k weight split speed))
  exact ae_of_all _ fun t => (driftRate_eq_supplied p k e1 e2 θ (c t) (u t)).ge

/-- The port bound with one cell word: premise bounds on the moment, the jet and lift kernel
norms and the surface speed over the cell give the constant rate `cellRate` of the words. -/
theorem drift_port_bound_word {a b e1 e2 θ M J C s : ℝ} {c : ℝ → DriftCoefficients}
    {u : ℝ → ℝ → ℝ} {e : ℝ → W p k} (weight : 0 < e1) (split : 0 < θ) (share : 0 < e2)
    (profile : ∀ᵐ t ∂timeMeasure a b, SpeedOf p (shear (c t)) (u t))
    (moment : ∀ᵐ t ∂timeMeasure a b, nativeMoment p.1.depth (u t) ≤ M)
    (jetWord : ∀ᵐ t ∂timeMeasure a b, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure a b, liftNorm p k (lift (c t)) ≤ C)
    (surfaceWord : ∀ᵐ t ∂timeMeasure a b, |surface (c t)| ≤ s) :
    DissipativePortBound p k (fun t => driftLoad p k (c t) (e t)) e (e1 * (1 + θ) + e2)
      (fun _ => cellRate p k e1 e2 θ M J C s) a b := by
  apply dissipative_rate_mono p k (drift_port_bound p k weight split share profile)
  filter_upwards [moment, jetWord, liftWord, surfaceWord] with t hM hJ hC hs
  exact cellRate_mono p k weight share hM hJ hC hs

/-- The port bound with one cell word and a main bound at one coefficient `K` over the cell:
premise bounds on the jet and lift kernel norms and the surface speed give the constant rate
`suppliedCellRate` of the words. -/
theorem drift_port_bound_word_of_main {a b ε e2 K J C s : ℝ} {c : ℝ → DriftCoefficients}
    {e : ℝ → W p k} (fraction : 0 ≤ ε) (share : 0 < e2) (rate : 0 ≤ K)
    (main : ∀ᵐ t ∂timeMeasure a b, MainBound p k (shear (c t)) ε K)
    (jetWord : ∀ᵐ t ∂timeMeasure a b, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure a b, liftNorm p k (lift (c t)) ≤ C)
    (surfaceWord : ∀ᵐ t ∂timeMeasure a b, |surface (c t)| ≤ s) :
    DissipativePortBound p k (fun t => driftLoad p k (c t) (e t)) e (ε + e2)
      (fun _ => suppliedCellRate p k e2 K J C s) a b := by
  apply dissipative_rate_mono p k
    (drift_port_bound_of_main p k (e := e) (κ := fun _ => K) fraction share (fun _ _ => rate) main)
  filter_upwards [jetWord, liftWord, surfaceWord] with t hJ hC hs
  exact suppliedCellRate_mono p k share le_rfl hJ hC hs

end Port

end

end Navier.Semantics.DriftPort

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftPort.SpeedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.SpeedOf

/-- info: 'Navier.Semantics.DriftPort.kinematic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.kinematic

/-- info: 'Navier.Semantics.DriftPort.jetKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.jetKernel

/-- info: 'Navier.Semantics.DriftPort.liftReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.liftReal

/-- info: 'Navier.Semantics.DriftPort.liftImag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.liftImag

/-- info: 'Navier.Semantics.DriftPort.liftNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.liftNorm

/-- info: 'Navier.Semantics.DriftPort.mainRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.mainRate

/-- info: 'Navier.Semantics.DriftPort.jetRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.jetRate

/-- info: 'Navier.Semantics.DriftPort.liftRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.liftRate

/-- info: 'Navier.Semantics.DriftPort.surfaceRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.surfaceRate

/-- info: 'Navier.Semantics.DriftPort.cellRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.cellRate

/-- info: 'Navier.Semantics.DriftPort.driftRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.driftRate

/-- info: 'Navier.Semantics.DriftPort.suppliedCellRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.suppliedCellRate

/-- info: 'Navier.Semantics.DriftPort.suppliedRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.suppliedRate

/-- info: 'Navier.Semantics.DriftPort.cellRate_eq_supplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.cellRate_eq_supplied

/-- info: 'Navier.Semantics.DriftPort.driftRate_eq_supplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.driftRate_eq_supplied

/-- info: 'Navier.Semantics.DriftPort.suppliedCellRate_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.suppliedCellRate_mono

/-- info: 'Navier.Semantics.DriftPort.MainBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.MainBound

/-- info: 'Navier.Semantics.DriftPort.mainBound_of_speed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.mainBound_of_speed

/-- info: 'Navier.Semantics.DriftPort.shear_le_of_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.shear_le_of_main

/-- info: 'Navier.Semantics.DriftPort.drift_kinetic_bound_of_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.drift_kinetic_bound_of_main

/-- info: 'Navier.Semantics.DriftPort.drift_port_bound_of_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.drift_port_bound_of_main

/-- info: 'Navier.Semantics.DriftPort.drift_port_bound_word_of_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.drift_port_bound_word_of_main

/-- info: 'Navier.Semantics.DriftPort.mainRate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.mainRate_nonneg

/-- info: 'Navier.Semantics.DriftPort.cellRate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.cellRate_nonneg

/-- info: 'Navier.Semantics.DriftPort.cellRate_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.cellRate_mono

/-- info: 'Navier.Semantics.DriftPort.mainRate_le_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.mainRate_le_of_check

/-- info: 'Navier.Semantics.DriftPort.advection_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.advection_skew

/-- info: 'Navier.Semantics.DriftPort.shearVolume_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.shearVolume_inclusion

/-- info: 'Navier.Semantics.DriftPort.shear_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.shear_le

/-- info: 'Navier.Semantics.DriftPort.jVolume_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.jVolume_diagonal

/-- info: 'Navier.Semantics.DriftPort.jWork_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.jWork_le

/-- info: 'Navier.Semantics.DriftPort.cVolume_slopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.cVolume_slopes

/-- info: 'Navier.Semantics.DriftPort.cWork_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.cWork_le

/-- info: 'Navier.Semantics.DriftPort.tangential_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.tangential_le

/-- info: 'Navier.Semantics.DriftPort.drift_kinetic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.drift_kinetic_bound

/-- info: 'Navier.Semantics.DriftPort.drift_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.drift_height_bound

/-- info: 'Navier.Semantics.DriftPort.drift_port_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.drift_port_bound

/-- info: 'Navier.Semantics.DriftPort.dissipative_rate_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.dissipative_rate_mono

/-- info: 'Navier.Semantics.DriftPort.drift_port_bound_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftPort.drift_port_bound_word
