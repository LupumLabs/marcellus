import Navier.Stokes3Analytic.Trace
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The physical identification of the Fourier traction.

The reconstructed velocity `u(x) = ∑_l z l e^{i kappa l · x}` and pressure
`p(x) = ∑_l p l e^{i kappa l · x}` converge absolutely and uniformly for `A0` finite. With a
finite first moment the field is differentiable with the termwise derivative series, so row `a` of
`grad u + grad u^T` is `∑_l i shear_a(z l) e^{i kappa l · x}`. The patch integral of a mode over
the rectangle is `Trace.patchIntegral` by Fubini, and the Bochner integral of the stress
`s (nu (grad u + grad u^T) e_a - p e_a)` over the rectangle commutes with the mode sum
(`integral_tsum_of_summable_integral_norm`), so it equals `Trace.traction`. The physical
pressure is the reconstruction of `pressure u u + f` (`momentumPressure`); that it is the
pressure of the momentum equation is `B_eq_convolve_add_gradient` at the coefficient level and
is proved on fields in `Momentum.lean` (`momentum_balance`, `pressure_is_physical`). The
termwise gradient is the true derivative (`gradient_eq_fderiv`), so the patch integral
`physicalTrue` of the stress built from `fderiv` is also `Trace.traction`. -/

namespace Navier.Stokes3Analytic.Physical

open MeasureTheory Set Trace Pressure Bilinear

/-! ### Reconstructed fields -/

/-- `kappa l · x`. -/
noncomputable def pairing (L : Lengths) (l : Mode) (x : Fin 3 → ℝ) : ℝ := ∑ i, kappa L l i * x i

/-- The mode `e^{i kappa l · x}`. -/
noncomputable def wave (L : Lengths) (l : Mode) (x : Fin 3 → ℝ) : ℂ := phase (pairing L l x)

theorem norm_wave (L : Lengths) (l : Mode) (x : Fin 3 → ℝ) : ‖wave L l x‖ = 1 := norm_phase _

theorem continuous_wave (L : Lengths) (l : Mode) : Continuous (wave L l) := by
  unfold wave phase pairing
  fun_prop

/-- The reconstructed velocity `∑_l z l e^{i kappa l · x}`. -/
noncomputable def field (L : Lengths) (z : Coeff) (x : Fin 3 → ℝ) : EuclideanSpace ℂ (Fin 3) :=
  ∑' l, wave L l x • z l

/-- The reconstructed scalar `∑_l p l e^{i kappa l · x}`. -/
noncomputable def pressureField (L : Lengths) (p : Scalar) (x : Fin 3 → ℝ) : ℂ :=
  ∑' l, wave L l x * p l

/-- The physical pressure of the momentum equation: the reconstruction of `pressure u u + f`.
That its gradient closes the Leray projection of the convection is
`B_eq_convolve_add_gradient` at the coefficient level; on fields it is
`Momentum.momentum_balance` and `Momentum.pressure_is_physical`, both for a forcing with
`f = 0`, which is the lane's solenoidal forcing. -/
noncomputable def momentumPressure (L : Lengths) (u : Coeff) (f : Scalar) (x : Fin 3 → ℝ) : ℂ :=
  pressureField L (pressure L u u + f) x

theorem norm_wave_smul (L : Lengths) (l : Mode) (x : Fin 3 → ℝ) (v : EuclideanSpace ℂ (Fin 3)) :
    ‖wave L l x • v‖ = weight 0 L l * ‖v‖ := by
  rw [norm_smul, norm_wave, weight_zero]

/-- Under `InX ρ`, `ρ ≥ 0`, the velocity series converges absolutely at every point. -/
theorem field_hasSum {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 ≤ ρ) (finite : InX ρ L z)
    (x : Fin 3 → ℝ) : HasSum (fun l => wave L l x • z l) (field L z x) :=
  (Summable.of_norm_bounded (inX_zero radius finite) fun l =>
    (norm_wave_smul L l x (z l)).le).hasSum

/-- The partial sums converge uniformly. -/
theorem field_tendstoUniformly {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 ≤ ρ)
    (finite : InX ρ L z) :
    TendstoUniformly (fun t : Finset Mode => fun x => ∑ l ∈ t, wave L l x • z l) (field L z)
      Filter.atTop :=
  tendstoUniformly_tsum (inX_zero radius finite) fun l x => (norm_wave_smul L l x (z l)).le

theorem continuous_field {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 ≤ ρ)
    (finite : InX ρ L z) : Continuous (field L z) :=
  continuous_tsum (fun l => (continuous_wave L l).smul continuous_const) (inX_zero radius finite)
    fun l x => (norm_wave_smul L l x (z l)).le

/-- `‖u(x)‖ ≤ A0(z)`. -/
theorem norm_field_le {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 ≤ ρ) (finite : InX ρ L z)
    (x : Fin 3 → ℝ) : ‖field L z x‖ ≤ normRho 0 L z :=
  tsum_of_norm_bounded (inX_zero radius finite).hasSum fun l => (norm_wave_smul L l x (z l)).le

theorem norm_wave_mul (L : Lengths) (l : Mode) (x : Fin 3 → ℝ) (c : ℂ) :
    ‖wave L l x * c‖ = weight 0 L l * ‖c‖ := by
  rw [norm_mul, norm_wave, weight_zero]

theorem pressureField_hasSum {L : Lengths} {p : Scalar} (finite : InS 0 L p) (x : Fin 3 → ℝ) :
    HasSum (fun l => wave L l x * p l) (pressureField L p x) :=
  (Summable.of_norm_bounded finite fun l => (norm_wave_mul L l x (p l)).le).hasSum

theorem continuous_pressureField {L : Lengths} {p : Scalar} (finite : InS 0 L p) :
    Continuous (pressureField L p) :=
  continuous_tsum (fun l => (continuous_wave L l).mul continuous_const) finite
    fun l x => (norm_wave_mul L l x (p l)).le

/-- `|p(x)| ≤ A0(p)`. -/
theorem norm_pressureField_le {L : Lengths} {p : Scalar} (finite : InS 0 L p) (x : Fin 3 → ℝ) :
    ‖pressureField L p x‖ ≤ normS 0 L p :=
  tsum_of_norm_bounded finite.hasSum fun l => (norm_wave_mul L l x (p l)).le

/-! ### Derivatives -/

/-- The termwise partial derivative `∂_j u = ∑_l i kappa_j z l e^{i kappa l · x}`. -/
noncomputable def gradient (L : Lengths) (z : Coeff) (j : Fin 3) (x : Fin 3 → ℝ) :
    EuclideanSpace ℂ (Fin 3) :=
  ∑' l, (Complex.I * ((kappa L l j : ℝ) : ℂ) * wave L l x) • z l

theorem pairing_line (L : Lengths) (l : Mode) (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    pairing L l (x + t • Pi.single j 1) = pairing L l x + t * kappa L l j := by
  simp only [pairing, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

theorem hasDerivAt_wave (L : Lengths) (l : Mode) (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => wave L l (x + s • Pi.single j 1))
      (Complex.I * ((kappa L l j : ℝ) : ℂ) * wave L l (x + t • Pi.single j 1)) t := by
  have line : (fun s : ℝ => wave L l (x + s • Pi.single j 1)) =
      fun s : ℝ => Complex.exp (((pairing L l x + s * kappa L l j : ℝ) : ℂ) * Complex.I) := by
    funext s
    rw [wave, pairing_line, phase]
  rw [line, wave, pairing_line, phase]
  exact ((((hasDerivAt_mul_const (kappa L l j)).const_add
    (pairing L l x)).ofReal_comp.mul_const Complex.I).cexp).congr_deriv (by ring)

theorem norm_kappa_apply_le (L : Lengths) (l : Mode) (j : Fin 3) : |kappa L l j| ≤ ‖kappa L l‖ := by
  simpa using PiLp.norm_apply_le (kappa L l) j

theorem norm_gradient_term_le (L : Lengths) (z : Coeff) (j : Fin 3) (l : Mode)
    (x : Fin 3 → ℝ) :
    ‖(Complex.I * ((kappa L l j : ℝ) : ℂ) * wave L l x) • z l‖ ≤ ‖kappa L l‖ * ‖z l‖ := by
  rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_wave, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_kappa_apply_le L l j) (norm_nonneg _)

theorem summable_moment {L : Lengths} {z : Coeff} (moment : InH 0 L z) :
    Summable fun l => ‖kappa L l‖ * ‖z l‖ := by
  simpa [InH, weight_zero] using moment

/-- With `A0` and the first moment finite, `u` has the termwise partial derivatives along each
coordinate line, at every `t` (`hasDerivAt_tsum` with the bound `|kappa| |z|`). -/
theorem hasDerivAt_field_line {L : Lengths} {z : Coeff} (finite : InX 0 L z)
    (moment : InH 0 L z) (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => field L z (x + s • Pi.single j 1))
      (gradient L z j (x + t • Pi.single j 1)) t :=
  hasDerivAt_tsum (summable_moment moment)
    (fun l s => (hasDerivAt_wave L l x j s).smul_const (z l))
    (fun l _ => norm_gradient_term_le L z j l _)
    (field_hasSum le_rfl finite (x + (0 : ℝ) • Pi.single j 1)).summable t

/-- `∂_j u (x)` is the termwise series. -/
theorem hasDerivAt_field {L : Lengths} {z : Coeff} (finite : InX 0 L z) (moment : InH 0 L z)
    (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s : ℝ => field L z (x + s • Pi.single j 1)) (gradient L z j x) 0 := by
  simpa using hasDerivAt_field_line finite moment x j 0

/-- `i kappa l · v` as a real-linear functional with complex values. -/
noncomputable def waveCLM (L : Lengths) (l : Mode) : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp (∑ i, kappa L l i • ContinuousLinearMap.proj i)

theorem waveCLM_apply (L : Lengths) (l : Mode) (v : Fin 3 → ℝ) :
    waveCLM L l v = Complex.I * pairing L l v := by
  simp [waveCLM, pairing]

theorem wave_eq_exp (L : Lengths) (l : Mode) (x : Fin 3 → ℝ) :
    wave L l x = Complex.exp (waveCLM L l x) := by
  rw [waveCLM_apply, wave, phase, mul_comm]

theorem norm_pairing_le (L : Lengths) (l : Mode) (v : Fin 3 → ℝ) :
    |pairing L l v| ≤ 3 * ‖kappa L l‖ * ‖v‖ := by
  calc |pairing L l v| ≤ ∑ i, |kappa L l i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖kappa L l‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, ← Real.norm_eq_abs (v i)]
        exact mul_le_mul (norm_kappa_apply_le L l i) (norm_le_pi_norm v i) (norm_nonneg _)
          (norm_nonneg _)
    _ = 3 * ‖kappa L l‖ * ‖v‖ := by simp; ring

/-- The Frechet derivative of the mode `z l e^{i kappa l · x}`. -/
noncomputable def termDeriv (L : Lengths) (z : Coeff) (l : Mode) (x : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 3) :=
  (Complex.exp (waveCLM L l x) • waveCLM L l).smulRight (z l)

theorem hasFDerivAt_term (L : Lengths) (z : Coeff) (l : Mode) (x : Fin 3 → ℝ) :
    HasFDerivAt (fun y => wave L l y • z l) (termDeriv L z l x) x := by
  have exp := (Complex.hasDerivAt_exp (waveCLM L l x)).comp_hasFDerivAt x
    (waveCLM L l).hasFDerivAt
  simp_rw [wave_eq_exp]
  exact exp.smul_const (z l)

theorem norm_termDeriv_le (L : Lengths) (z : Coeff) (l : Mode) (x : Fin 3 → ℝ) :
    ‖termDeriv L z l x‖ ≤ 3 * (‖kappa L l‖ * ‖z l‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [termDeriv, ContinuousLinearMap.smulRight_apply, norm_smul, smul_apply,
    smul_eq_mul, norm_mul, ← wave_eq_exp, norm_wave, one_mul, waveCLM_apply, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |pairing L l v| * ‖z l‖ ≤ 3 * ‖kappa L l‖ * ‖v‖ * ‖z l‖ :=
        mul_le_mul_of_nonneg_right (norm_pairing_le L l v) (norm_nonneg _)
    _ = 3 * (‖kappa L l‖ * ‖z l‖) * ‖v‖ := by ring

/-- With a finite first moment the velocity is differentiable (`differentiable_tsum` with the
bound `3 |kappa| |z|`). -/
theorem differentiable_field {L : Lengths} {z : Coeff} (moment : InH 0 L z) :
    Differentiable ℝ (field L z) :=
  differentiable_tsum ((summable_moment moment).mul_left 3) (hasFDerivAt_term L z)
    (norm_termDeriv_le L z)

/-- The Frechet derivative of `u` is the termwise series (`hasFDerivAt_tsum`). -/
theorem hasFDerivAt_field {L : Lengths} {z : Coeff} (finite : InX 0 L z) (moment : InH 0 L z)
    (x : Fin 3 → ℝ) : HasFDerivAt (field L z) (∑' l, termDeriv L z l x) x :=
  hasFDerivAt_tsum ((summable_moment moment).mul_left 3) (hasFDerivAt_term L z)
    (norm_termDeriv_le L z) (field_hasSum le_rfl finite x).summable x

/-- The termwise gradient is the true derivative: `D u(x) e_j = gradient L z j x`. -/
theorem gradient_eq_fderiv {L : Lengths} {z : Coeff} (finite : InX 0 L z) (moment : InH 0 L z)
    (x : Fin 3 → ℝ) (j : Fin 3) :
    fderiv ℝ (field L z) x (Pi.single j 1) = gradient L z j x := by
  have point : HasFDerivAt (field L z) (fderiv ℝ (field L z) x) (x + (0 : ℝ) • Pi.single j 1) :=
    by simpa using (hasFDerivAt_field finite moment x).differentiableAt.hasFDerivAt
  have line := point.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin 3 → ℝ)).const_add x)
  simp only [id, one_smul] at line
  exact line.unique (hasDerivAt_field finite moment x j)

theorem gradient_hasSum {L : Lengths} {z : Coeff} (moment : InH 0 L z) (j : Fin 3)
    (x : Fin 3 → ℝ) :
    HasSum (fun l => (Complex.I * ((kappa L l j : ℝ) : ℂ) * wave L l x) • z l)
      (gradient L z j x) :=
  (Summable.of_norm_bounded (summable_moment moment) fun l =>
    norm_gradient_term_le L z j l x).hasSum

theorem hasSum_toLp {f : Mode → EuclideanSpace ℂ (Fin 3)} {g : Fin 3 → ℂ}
    (h : ∀ i, HasSum (fun l => f l i) (g i)) : HasSum f (WithLp.toLp 2 g) :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin 3 => ℂ).symm.toContinuousLinearMap.hasSum
    (Pi.hasSum.mpr h)

/-- Row `a` of `grad u + grad u^T`: `(∂_a u_i + ∂_i u_a)_i`. -/
noncomputable def strain (L : Lengths) (z : Coeff) (a : Fin 3) (x : Fin 3 → ℝ) :
    EuclideanSpace ℂ (Fin 3) :=
  gradient L z a x + WithLp.toLp 2 fun i => gradient L z i x a

/-- The strain row is the mode sum of `Trace.shear`: `∑_l i shear_a(z l) e^{i kappa l · x}`. -/
theorem strain_hasSum {L : Lengths} {z : Coeff} (moment : InH 0 L z) (a : Fin 3)
    (x : Fin 3 → ℝ) :
    HasSum (fun l => (Complex.I * wave L l x) • shear L a l (z l)) (strain L z a x) := by
  have transpose : HasSum (fun l => WithLp.toLp 2 fun i =>
      (Complex.I * ((kappa L l i : ℝ) : ℂ) * wave L l x) * z l a)
      (WithLp.toLp 2 fun i => gradient L z i x a) :=
    hasSum_toLp fun i => by
      simpa only [PiLp.smul_apply, smul_eq_mul, PiLp.proj_apply] using
        (gradient_hasSum moment i x).mapL (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 3 => ℂ) a)
  have terms : (fun l => (Complex.I * wave L l x) • shear L a l (z l)) = fun l =>
      (Complex.I * ((kappa L l a : ℝ) : ℂ) * wave L l x) • z l + WithLp.toLp 2 fun i =>
        (Complex.I * ((kappa L l i : ℝ) : ℂ) * wave L l x) * z l a := by
    funext l
    ext i
    simp only [Trace.shear, kappaC, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [terms, strain]
  exact (gradient_hasSum moment a x).add transpose

theorem strain_eq {L : Lengths} {z : Coeff} (moment : InH 0 L z) (a : Fin 3) (x : Fin 3 → ℝ) :
    strain L z a x = ∑' l, (Complex.I * wave L l x) • shear L a l (z l) :=
  (strain_hasSum moment a x).tsum_eq.symm

/-! ### The rectangle -/

/-- The point of the patch plane with tangential coordinates `y`. -/
noncomputable def embed (P : Patch) (y : ℝ × ℝ) : Fin 3 → ℝ := fun i =>
  if i = P.axis then P.plane else if i = tangent P.axis 0 then y.1 else y.2

/-- The closed rectangle in the tangential coordinates. -/
def rectangle (P : Patch) : Set (ℝ × ℝ) :=
  Icc (P.start 0) (P.start 0 + P.span 0) ×ˢ Icc (P.start 1) (P.start 1 + P.span 1)

theorem continuous_embed (P : Patch) : Continuous (embed P) := by
  refine continuous_pi fun i => ?_
  unfold embed
  split_ifs
  · exact continuous_const
  · exact continuous_fst
  · exact continuous_snd

theorem isCompact_rectangle (P : Patch) : IsCompact (rectangle P) :=
  isCompact_Icc.prod isCompact_Icc

theorem sum_axis (a : Fin 3) (f : Fin 3 → ℝ) :
    ∑ i, f i = f a + f (tangent a 0) + f (tangent a 1) := by
  fin_cases a <;> simp [Fin.sum_univ_three, tangent] <;> ring

theorem tangent_ne (a : Fin 3) :
    tangent a 0 ≠ a ∧ tangent a 1 ≠ a ∧ tangent a 1 ≠ tangent a 0 := by
  fin_cases a <;> decide

theorem pairing_embed (L : Lengths) (P : Patch) (l : Mode) (y : ℝ × ℝ) :
    pairing L l (embed P y) = kappa L l P.axis * P.plane +
      kappa L l (tangent P.axis 0) * y.1 + kappa L l (tangent P.axis 1) * y.2 := by
  obtain ⟨h0, h1, h10⟩ := tangent_ne P.axis
  rw [pairing, sum_axis P.axis]
  simp [embed, h0, h1, h10]

theorem phase_add (θ φ : ℝ) : phase (θ + φ) = phase θ * phase φ := by
  rw [phase, phase, phase, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Fubini on the rectangle: the integral of a mode is `Trace.patchIntegral`. -/
theorem patchIntegral_eq (L : Lengths) (P : Patch) (l : Mode) :
    ∫ y in rectangle P, wave L l (embed P y) = patchIntegral L P l := by
  have split : ∀ y : ℝ × ℝ, wave L l (embed P y) = phase (kappa L l P.axis * P.plane) *
      (phase (kappa L l (tangent P.axis 0) * y.1) * phase (kappa L l (tangent P.axis 1) * y.2)) :=
    fun y => by rw [wave, pairing_embed, phase_add, phase_add, mul_assoc]
  simp_rw [split]
  rw [integral_const_mul, rectangle, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun s => phase (kappa L l (tangent P.axis 0) * s))
      (fun s => phase (kappa L l (tangent P.axis 1) * s)),
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right (P.span_nonneg 0)),
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right (P.span_nonneg 1)),
    patchIntegral, Trace.segment, Trace.segment, mul_assoc]

/-! ### The physical traction -/

/-- Cauchy stress applied to `e_a`: `nu (grad u + grad u^T) e_a - p e_a`, with the gradient the
termwise series; `stressTrue` uses `fderiv` and agrees with it (`gradient_eq_fderiv`). -/
noncomputable def stress (nu : ℝ) (L : Lengths) (z : Coeff) (p : Scalar) (a : Fin 3)
    (x : Fin 3 → ℝ) : EuclideanSpace ℂ (Fin 3) :=
  (nu : ℂ) • strain L z a x - pressureField L p x • EuclideanSpace.single a 1

/-- The physical traction: the Bochner integral over the rectangle of the stress applied to the
normal `s e_axis`. It equals `physicalTrue`, built from `fderiv` (`physicalTrue_eq_physical`). -/
noncomputable def physical (nu : ℝ) (L : Lengths) (P : Patch) (z : Coeff) (p : Scalar) :
    EuclideanSpace ℂ (Fin 3) :=
  ∫ y in rectangle P, P.sign • stress nu L z p P.axis (embed P y)

/-- The traction coefficient of mode `l`. -/
noncomputable def coefficient (nu : ℝ) (L : Lengths) (P : Patch) (z : Coeff) (p : Scalar)
    (l : Mode) : EuclideanSpace ℂ (Fin 3) :=
  P.sign • ((Complex.I * nu) • shear L P.axis l (z l) - p l • EuclideanSpace.single P.axis 1)

theorem stress_hasSum {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff} {p : Scalar}
    (moment : InH 0 L z) (finite : InS 0 L p) (x : Fin 3 → ℝ) :
    HasSum (fun l => wave L l x • coefficient nu L P z p l)
      (P.sign • stress nu L z p P.axis x) := by
  rw [stress]
  convert (((strain_hasSum moment P.axis x).const_smul (nu : ℂ)).sub
    ((pressureField_hasSum finite x).smul_const (EuclideanSpace.single P.axis 1))).const_smul
    P.sign using 1
  funext l
  simp only [coefficient]
  module

theorem norm_shear_le_two (L : Lengths) (a : Fin 3) (l : Mode) (v : EuclideanSpace ℂ (Fin 3)) :
    ‖shear L a l v‖ ≤ 2 * (‖kappa L l‖ * ‖v‖) := by
  have first : ‖((kappa L l a : ℝ) : ℂ) • v‖ ≤ ‖kappa L l‖ * ‖v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_kappa_apply_le L l a) (norm_nonneg _)
  have second : ‖v a • kappaC L l‖ ≤ ‖kappa L l‖ * ‖v‖ := by
    rw [norm_smul, norm_kappaC, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v a) (norm_nonneg _)
  exact (norm_add_le _ _).trans (by linarith)

theorem norm_coefficient_le (nu : ℝ) (L : Lengths) (P : Patch) (z : Coeff) (p : Scalar)
    (l : Mode) : ‖coefficient nu L P z p l‖ ≤
      ‖Complex.I * nu‖ * (2 * (‖kappa L l‖ * ‖z l‖)) + weight 0 L l * ‖p l‖ := by
  rw [coefficient, norm_smul, P.norm_sign, one_mul, weight_zero, one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_shear_le_two L _ l _) (norm_nonneg _)
  · rw [norm_smul, PiLp.norm_single, norm_one, mul_one]

theorem summable_coefficient (nu : ℝ) {L : Lengths} (P : Patch) {z : Coeff} {p : Scalar}
    (moment : InH 0 L z) (finite : InS 0 L p) :
    Summable fun l => ‖coefficient nu L P z p l‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_coefficient_le nu L P z p)
    ((((summable_moment moment).mul_left 2).mul_left _).add finite)

/-- The Fourier traction is the sum of the patch integrals against the mode coefficients. -/
theorem traction_hasSum {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff} {p : Scalar}
    (moment : InH 0 L z) (finite : InS 0 L p) :
    HasSum (fun l => patchIntegral L P l • coefficient nu L P z p l) (traction nu L P z p) := by
  have viscous_sum : Summable fun l =>
      (patchIntegral L P l * (Complex.I * nu)) • shear L P.axis l (z l) :=
    Summable.of_norm_bounded ((((summable_moment moment).mul_left 2).mul_left
      ‖Complex.I * nu‖).mul_left P.area) fun l => by
        rw [norm_smul, norm_mul, mul_assoc]
        exact mul_le_mul (patch_integral_norm_le L P l)
          (mul_le_mul_of_nonneg_left (norm_shear_le_two L _ l _) (norm_nonneg _))
          (by positivity) P.area_nonneg
  have pressure_sum : Summable fun l => patchIntegral L P l * p l :=
    Summable.of_norm_bounded (finite.mul_left P.area) (pressure_term_le L P p)
  convert (viscous_sum.hasSum.const_smul P.sign).sub
    ((pressure_sum.hasSum.mul_left P.sign).smul_const (EuclideanSpace.single P.axis 1)) using 1
  · funext l
    simp only [coefficient]
    module
  · rw [traction, viscous, pressureTraction, neg_smul, ← sub_eq_add_neg]

/-- The physical identification: for `InH 0` velocity coefficients and `InS 0` pressure
coefficients, the Bochner integral over the rectangle of the stress of the reconstructed fields
applied to the normal is `Trace.traction`. -/
theorem traction_eq_physical {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff} {p : Scalar}
    (moment : InH 0 L z) (finite : InS 0 L p) :
    physical nu L P z p = traction nu L P z p := by
  have pointwise : ∀ y, P.sign • stress nu L z p P.axis (embed P y) =
      ∑' l, wave L l (embed P y) • coefficient nu L P z p l := fun y =>
    (stress_hasSum P moment finite (embed P y)).tsum_eq.symm
  have integrable : ∀ l, Integrable (fun y => wave L l (embed P y) • coefficient nu L P z p l)
      (volume.restrict (rectangle P)) := fun l =>
    (((continuous_wave L l).comp (continuous_embed P)).smul
      continuous_const).continuousOn.integrableOn_compact (isCompact_rectangle P)
  have norms : Summable fun l =>
      ∫ y in rectangle P, ‖wave L l (embed P y) • coefficient nu L P z p l‖ := by
    simp_rw [norm_smul, norm_wave, one_mul, setIntegral_const, smul_eq_mul]
    exact (summable_coefficient nu P moment finite).mul_left _
  rw [physical, funext pointwise, ← integral_tsum_of_summable_integral_norm integrable norms,
    ← (traction_hasSum P moment finite).tsum_eq]
  exact tsum_congr fun l => by rw [integral_smul_const, patchIntegral_eq]

/-- Row `a` of `grad u + grad u^T` from the Frechet derivative of `u`. -/
noncomputable def strainTrue (L : Lengths) (z : Coeff) (a : Fin 3) (x : Fin 3 → ℝ) :
    EuclideanSpace ℂ (Fin 3) :=
  fderiv ℝ (field L z) x (Pi.single a 1) +
    WithLp.toLp 2 fun i => fderiv ℝ (field L z) x (Pi.single i 1) a

/-- The Cauchy stress applied to `e_a` with the true derivatives of `u`. -/
noncomputable def stressTrue (nu : ℝ) (L : Lengths) (z : Coeff) (p : Scalar) (a : Fin 3)
    (x : Fin 3 → ℝ) : EuclideanSpace ℂ (Fin 3) :=
  (nu : ℂ) • strainTrue L z a x - pressureField L p x • EuclideanSpace.single a 1

/-- The patch integral of `stressTrue` applied to the normal. -/
noncomputable def physicalTrue (nu : ℝ) (L : Lengths) (P : Patch) (z : Coeff) (p : Scalar) :
    EuclideanSpace ℂ (Fin 3) :=
  ∫ y in rectangle P, P.sign • stressTrue nu L z p P.axis (embed P y)

theorem strainTrue_eq {L : Lengths} {z : Coeff} (finite : InX 0 L z) (moment : InH 0 L z)
    (a : Fin 3) (x : Fin 3 → ℝ) : strainTrue L z a x = strain L z a x := by
  simp only [strainTrue, strain, gradient_eq_fderiv finite moment]

/-- Under `InX 0` and `InH 0` the true and termwise physical tractions agree. -/
theorem physicalTrue_eq_physical {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff} {p : Scalar}
    (finite : InX 0 L z) (moment : InH 0 L z) :
    physicalTrue nu L P z p = physical nu L P z p := by
  simp only [physicalTrue, physical, stressTrue, stress, strainTrue_eq finite moment]

/-- The identification with the true derivatives: `physicalTrue = Trace.traction`. -/
theorem traction_eq_physicalTrue {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff} {p : Scalar}
    (finite : InX 0 L z) (moment : InH 0 L z) (pressure_finite : InS 0 L p) :
    physicalTrue nu L P z p = traction nu L P z p := by
  rw [physicalTrue_eq_physical P finite moment, traction_eq_physical P moment pressure_finite]

/-! ### The physical bridge -/

/-- `rho > 0` and `A_rho` finite give a finite first moment: `|kappa| <= w_rho / (e rho)`. -/
theorem inH_zero {ρ : ℝ} {L : Lengths} {z : Coeff} (radius : 0 < ρ) (finite : InX ρ L z) :
    InH 0 L z :=
  (finite.mul_left (1 / (Real.exp 1 * ρ))).of_nonneg_of_le
    (fun l => mul_nonneg (mul_nonneg (weight_pos 0 L l).le (norm_nonneg _)) (norm_nonneg _))
    fun l => by
    rw [weight_zero, one_mul]
    have := le_exp_div radius ‖kappa L l‖
    calc ‖kappa L l‖ * ‖z l‖ ≤ weight ρ L l / (Real.exp 1 * ρ) * ‖z l‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = 1 / (Real.exp 1 * ρ) * (weight ρ L l * ‖z l‖) := by ring

theorem inS_momentum {ρ : ℝ} {L : Lengths} {u : Coeff} {f : Scalar} (radius : 0 ≤ ρ)
    (finite : InX ρ L u) (forcing : InS 0 L f) : InS 0 L (pressure L u u + f) :=
  (pressure_estimate le_rfl (inX_zero radius finite) (inX_zero radius finite)).2.1.add forcing

/-- `Trace.bridge_of` for the physical tractions, with pressure `pressure u u + f`
(`momentumPressure`): `‖physical u - physical v‖ <= area (nu/(e rho) R + Pm V0 R + q R^2)`. -/
theorem bridge_physical {nu ρ Pm q : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v)
    (hP : 0 ≤ Pm) (hq : 0 ≤ q)
    (multiplier : normS 0 L (pressure L u u - pressure L v v) ≤
      Pm * normRho 0 L v * normRho 0 L (u - v) + q * normRho 0 L (u - v) ^ 2) :
    ‖physical nu L P u (pressure L u u + f) - physical nu L P v (pressure L v v + f)‖ ≤
      P.area * (nu / (Real.exp 1 * ρ) * normRho ρ L (u - v) +
        Pm * normRho 0 L v * normRho ρ L (u - v) + q * normRho ρ L (u - v) ^ 2) := by
  rw [traction_eq_physical P (inH_zero radius finite_u) (inS_momentum radius.le finite_u forcing),
    traction_eq_physical P (inH_zero radius finite_v) (inS_momentum radius.le finite_v forcing)]
  exact bridge_of P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v hP hq
    multiplier

/-- The real physical bridge, `(Pm, q) = (1, 1/2)`, for real, solenoidal, mean-zero `u`, `v`. -/
theorem bridge_physical_real {nu ρ : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u) (finite_v : InX ρ L v)
    (forcing : InS 0 L f) (real_u : IsReal u) (real_v : IsReal v)
    (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u)
    (mean_v : MeanZero v) :
    ‖physical nu L P u (pressure L u u + f) - physical nu L P v (pressure L v v + f)‖ ≤
      P.area * (nu / (Real.exp 1 * ρ) * normRho ρ L (u - v) +
        1 * normRho 0 L v * normRho ρ L (u - v) + 1 / 2 * normRho ρ L (u - v) ^ 2) := by
  rw [traction_eq_physical P (inH_zero radius finite_u) (inS_momentum radius.le finite_u forcing),
    traction_eq_physical P (inH_zero radius finite_v) (inS_momentum radius.le finite_v forcing)]
  exact bridge_real P viscosity radius finite_u finite_v forcing real_u real_v solenoidal_u
    solenoidal_v mean_u mean_v

/-- `bridge_physical` for `physicalTrue`, under the hypotheses of `Trace.bridge_of`. -/
theorem bridge_physical_fderiv {nu ρ Pm q : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    {f : Scalar} (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u)
    (finite_v : InX ρ L v) (forcing : InS 0 L f) (solenoidal_u : Solenoidal L u)
    (solenoidal_v : Solenoidal L v) (hP : 0 ≤ Pm) (hq : 0 ≤ q)
    (multiplier : normS 0 L (pressure L u u - pressure L v v) ≤
      Pm * normRho 0 L v * normRho 0 L (u - v) + q * normRho 0 L (u - v) ^ 2) :
    ‖physicalTrue nu L P u (pressure L u u + f) - physicalTrue nu L P v (pressure L v v + f)‖ ≤
      P.area * (nu / (Real.exp 1 * ρ) * normRho ρ L (u - v) +
        Pm * normRho 0 L v * normRho ρ L (u - v) + q * normRho ρ L (u - v) ^ 2) := by
  rw [physicalTrue_eq_physical P (inX_zero radius.le finite_u) (inH_zero radius finite_u),
    physicalTrue_eq_physical P (inX_zero radius.le finite_v) (inH_zero radius finite_v)]
  exact bridge_physical P viscosity radius finite_u finite_v forcing solenoidal_u solenoidal_v
    hP hq multiplier

/-- `bridge_physical_real` for `physicalTrue`, under the hypotheses of `Trace.bridge_real`. -/
theorem bridge_physical_fderiv_real {nu ρ : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    {f : Scalar} (viscosity : 0 ≤ nu) (radius : 0 < ρ) (finite_u : InX ρ L u)
    (finite_v : InX ρ L v) (forcing : InS 0 L f) (real_u : IsReal u) (real_v : IsReal v)
    (solenoidal_u : Solenoidal L u) (solenoidal_v : Solenoidal L v) (mean_u : MeanZero u)
    (mean_v : MeanZero v) :
    ‖physicalTrue nu L P u (pressure L u u + f) - physicalTrue nu L P v (pressure L v v + f)‖ ≤
      P.area * (nu / (Real.exp 1 * ρ) * normRho ρ L (u - v) +
        1 * normRho 0 L v * normRho ρ L (u - v) + 1 / 2 * normRho ρ L (u - v) ^ 2) := by
  rw [physicalTrue_eq_physical P (inX_zero radius.le finite_u) (inH_zero radius finite_u),
    physicalTrue_eq_physical P (inX_zero radius.le finite_v) (inH_zero radius finite_v)]
  exact bridge_physical_real P viscosity radius finite_u finite_v forcing real_u real_v
    solenoidal_u solenoidal_v mean_u mean_v

end Navier.Stokes3Analytic.Physical

/-- info: 'Navier.Stokes3Analytic.Physical.norm_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.norm_wave

/-- info: 'Navier.Stokes3Analytic.Physical.continuous_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.continuous_wave

/-- info: 'Navier.Stokes3Analytic.Physical.norm_wave_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.norm_wave_smul

/-- info: 'Navier.Stokes3Analytic.Physical.field_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.field_hasSum

/-- info: 'Navier.Stokes3Analytic.Physical.field_tendstoUniformly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.field_tendstoUniformly

/-- info: 'Navier.Stokes3Analytic.Physical.continuous_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.continuous_field

/-- info: 'Navier.Stokes3Analytic.Physical.norm_field_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.norm_field_le

/-- info: 'Navier.Stokes3Analytic.Physical.norm_wave_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.norm_wave_mul

/-- info: 'Navier.Stokes3Analytic.Physical.pressureField_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.pressureField_hasSum

/-- info: 'Navier.Stokes3Analytic.Physical.continuous_pressureField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.continuous_pressureField

/-- info: 'Navier.Stokes3Analytic.Physical.norm_pressureField_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.norm_pressureField_le

/-- info: 'Navier.Stokes3Analytic.Physical.pairing_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.pairing_line

/-- info: 'Navier.Stokes3Analytic.Physical.hasDerivAt_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.hasDerivAt_wave

/-- info: 'Navier.Stokes3Analytic.Physical.norm_kappa_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.norm_kappa_apply_le

/-- info: 'Navier.Stokes3Analytic.Physical.norm_gradient_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.norm_gradient_term_le

/-- info: 'Navier.Stokes3Analytic.Physical.summable_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.summable_moment

/-- info: 'Navier.Stokes3Analytic.Physical.hasDerivAt_field_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.hasDerivAt_field_line

/-- info: 'Navier.Stokes3Analytic.Physical.hasDerivAt_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.hasDerivAt_field

/-- info: 'Navier.Stokes3Analytic.Physical.waveCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.waveCLM_apply

/-- info: 'Navier.Stokes3Analytic.Physical.wave_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.wave_eq_exp

/-- info: 'Navier.Stokes3Analytic.Physical.norm_pairing_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.norm_pairing_le

/-- info: 'Navier.Stokes3Analytic.Physical.hasFDerivAt_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.hasFDerivAt_term

/-- info: 'Navier.Stokes3Analytic.Physical.norm_termDeriv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.norm_termDeriv_le

/-- info: 'Navier.Stokes3Analytic.Physical.differentiable_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.differentiable_field

/-- info: 'Navier.Stokes3Analytic.Physical.hasFDerivAt_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.hasFDerivAt_field

/-- info: 'Navier.Stokes3Analytic.Physical.gradient_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.gradient_hasSum

/-- info: 'Navier.Stokes3Analytic.Physical.hasSum_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.hasSum_toLp

/-- info: 'Navier.Stokes3Analytic.Physical.strain_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.strain_hasSum

/-- info: 'Navier.Stokes3Analytic.Physical.strain_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.strain_eq

/-- info: 'Navier.Stokes3Analytic.Physical.continuous_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.continuous_embed

/-- info: 'Navier.Stokes3Analytic.Physical.isCompact_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.isCompact_rectangle

/-- info: 'Navier.Stokes3Analytic.Physical.sum_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.sum_axis

/-- info: 'Navier.Stokes3Analytic.Physical.tangent_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.tangent_ne

/-- info: 'Navier.Stokes3Analytic.Physical.pairing_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.pairing_embed

/-- info: 'Navier.Stokes3Analytic.Physical.phase_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.phase_add

/-- info: 'Navier.Stokes3Analytic.Physical.patchIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.patchIntegral_eq

/-- info: 'Navier.Stokes3Analytic.Physical.stress_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.stress_hasSum

/-- info: 'Navier.Stokes3Analytic.Physical.norm_shear_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.norm_shear_le_two

/-- info: 'Navier.Stokes3Analytic.Physical.norm_coefficient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.norm_coefficient_le

/-- info: 'Navier.Stokes3Analytic.Physical.summable_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.summable_coefficient

/-- info: 'Navier.Stokes3Analytic.Physical.traction_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.traction_hasSum

/-- info: 'Navier.Stokes3Analytic.Physical.traction_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.traction_eq_physical

/-- info: 'Navier.Stokes3Analytic.Physical.inH_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.inH_zero

/-- info: 'Navier.Stokes3Analytic.Physical.inS_momentum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.inS_momentum

/-- info: 'Navier.Stokes3Analytic.Physical.bridge_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.bridge_physical

/-- info: 'Navier.Stokes3Analytic.Physical.bridge_physical_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.bridge_physical_real

/-- info: 'Navier.Stokes3Analytic.Physical.gradient_eq_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.gradient_eq_fderiv

/-- info: 'Navier.Stokes3Analytic.Physical.strainTrue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.strainTrue_eq

/-- info: 'Navier.Stokes3Analytic.Physical.physicalTrue_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.physicalTrue_eq_physical

/-- info: 'Navier.Stokes3Analytic.Physical.traction_eq_physicalTrue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.traction_eq_physicalTrue

/-- info: 'Navier.Stokes3Analytic.Physical.bridge_physical_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.bridge_physical_fderiv

/-- info: 'Navier.Stokes3Analytic.Physical.bridge_physical_fderiv_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Physical.bridge_physical_fderiv_real
