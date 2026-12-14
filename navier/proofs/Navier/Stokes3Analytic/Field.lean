import Navier.Stokes3Analytic.Spectrum
import Mathlib.MeasureTheory.Integral.Pi

/-! Fourier inversion on the period box and the uniqueness of the pressure on fields.

On the box `∏_i [0, L_i]` the modes factor, `e^{i kappa m · x} = ∏_i e^{i 2π m_i x_i / L_i}`, so
by Fubini (`integral_fintype_prod_eq_prod`) and `∫_0^{L_i} e^{i 2π n x / L_i} dx = L_i δ_{n0}`
the integral of a mode is `|box| δ_{m0}` (`integral_wave`). The mode sum of an `InX 0` field
commutes with the integral (`integral_tsum_of_summable_integral_norm`), so the integral of
`e^{-i kappa l · x} u(x)` is `|box| z l` (`integral_wave_smul_field`): the reconstruction is
injective on `InX 0` coefficients (`field_injective`). With `gradCoeff_injective` two mean-zero
scalars with summable gradient coefficients and equal reconstructed gradients are equal
(`pressure_unique_field`), and the pressure is physical at field level: a mean-zero scalar
whose reconstructed gradient closes the momentum balance at every point is `pressure u u`
(`pressure_is_physical_field`, and `pressure_is_physical_class` without a majorant). -/

namespace Navier.Stokes3Analytic.Field

open Set MeasureTheory Bilinear Pressure Physical Mild Local Momentum Trace

/-- The period box `∏_i [0, L_i]`. -/
def box (L : Lengths) : Set (Fin 3 → ℝ) := univ.pi fun i => Icc 0 (L.L i)

theorem isCompact_box (L : Lengths) : IsCompact (box L) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- The volume `L_0 L_1 L_2` of the box. -/
noncomputable def cellVolume (L : Lengths) : ℂ := ∏ i, (L.L i : ℂ)

theorem cellVolume_ne_zero (L : Lengths) : cellVolume L ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (L.positive i).ne'

/-- `∫_0^a e^{i 2π n x / a} dx = a δ_{n0}`. -/
theorem integral_phase {a : ℝ} (positive : 0 < a) (n : ℤ) :
    ∫ x in Icc 0 a, phase (2 * Real.pi * n / a * x) = if n = 0 then (a : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le positive.le]
  split_ifs with zero
  · simp [zero, phase]
  set c : ℂ := ((2 * Real.pi * n / a : ℝ) : ℂ) * Complex.I with c_def
  have nonzero : c ≠ 0 := by
    rw [c_def]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
    have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr zero
    have := positive.ne'
    positivity
  have integrand : ∀ x : ℝ, phase (2 * Real.pi * n / a * x) = Complex.exp (c * x) := fun x => by
    rw [phase, c_def]
    push_cast
    ring_nf
  have period : c * a = n * (2 * Real.pi * Complex.I) := by
    have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr positive.ne'
    rw [c_def]
    push_cast
    field_simp
  simp_rw [integrand]
  rw [integral_exp_mul_complex nonzero, period, Complex.exp_int_mul_two_pi_mul_I]
  simp

theorem wave_eq_prod (L : Lengths) (m : Mode) (x : Fin 3 → ℝ) :
    wave L m x = ∏ i, phase (kappa L m i * x i) := by
  simp only [wave, pairing, phase, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

/-- Orthogonality on the box: `∫ e^{i kappa m · x} dx = |box| δ_{m0}`. -/
theorem integral_wave (L : Lengths) (m : Mode) :
    ∫ x in box L, wave L m x = if m = 0 then cellVolume L else 0 := by
  simp_rw [wave_eq_prod]
  rw [box, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i y => phase (kappa L m i * y))]
  simp_rw [kappa_apply, integral_phase (L.positive _)]
  by_cases zero : m = 0
  · simp [zero, cellVolume]
  rw [if_neg zero]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! all
    exact zero (funext all)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Fourier inversion: for `InX 0` coefficients, `∫_box e^{-i kappa l · x} u(x) dx = |box| z l`. -/
theorem integral_wave_smul_field {L : Lengths} {z : Coeff} (finite : InX 0 L z) (l : Mode) :
    ∫ x in box L, wave L (-l) x • field L z x = cellVolume L • z l := by
  have pointwise : ∀ x, wave L (-l) x • field L z x = ∑' m, wave L (m - l) x • z m := fun x => by
    rw [← ((field_hasSum le_rfl finite x).const_smul (wave L (-l) x)).tsum_eq]
    refine tsum_congr fun m => ?_
    rw [smul_smul, sub_eq_add_neg, wave_add, mul_comm]
  have integrable : ∀ m, Integrable (fun x => wave L (m - l) x • z m)
      (volume.restrict (box L)) := fun m =>
    ((continuous_wave L _).smul continuous_const).continuousOn.integrableOn_compact
      (isCompact_box L)
  have norms : Summable fun m => ∫ x in box L, ‖wave L (m - l) x • z m‖ := by
    simp_rw [norm_smul, norm_wave, one_mul, setIntegral_const, smul_eq_mul]
    exact (summable_norm_of_inX finite).mul_left _
  rw [funext pointwise, ← integral_tsum_of_summable_integral_norm integrable norms]
  simp_rw [integral_smul_const, integral_wave, sub_eq_zero]
  rw [tsum_eq_single l fun m hm => by rw [if_neg hm, zero_smul], if_pos rfl]

/-- The reconstruction is injective on `InX 0` coefficients. -/
theorem field_injective {L : Lengths} {z w : Coeff} (finite_z : InX 0 L z)
    (finite_w : InX 0 L w) (equal : ∀ x, field L z x = field L w x) : z = w := by
  funext l
  have hz := integral_wave_smul_field finite_z l
  have hw := integral_wave_smul_field finite_w l
  simp_rw [equal] at hz
  rw [hw] at hz
  exact (smul_right_injective _ (cellVolume_ne_zero L) hz).symm

/-- Uniqueness of the pressure on fields: two mean-zero scalars with summable gradient
coefficients and equal reconstructed gradients at every point are equal. -/
theorem pressure_unique_field {L : Lengths} {p q : Scalar} (mean_p : p 0 = 0) (mean_q : q 0 = 0)
    (finite_p : InX 0 L (gradCoeff L p)) (finite_q : InX 0 L (gradCoeff L q))
    (equal : ∀ x, pressureGradient L p x = pressureGradient L q x) : p = q :=
  gradCoeff_injective mean_p mean_q (field_injective finite_p finite_q equal)

/-- The pressure is physical on fields: under the hypotheses of `momentum_balance`, a mean-zero
scalar `q` with summable gradient coefficients closes
`∂_t u = ν Δu - (u · ∇) u - ∇q + g` at every `x` if and only if `q = pressure u u`. -/
theorem pressure_is_physical_field {nu δ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 < nu) (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {D : Mode → ℝ} (summable : Summable D)
    (bound : ∀ s ∈ Ioo 0 δ, ∀ l,
      nu * ‖kappa L l‖ ^ 2 * ‖u s l‖ + ‖g s l‖ + ‖B L (u s) (u s) l‖ ≤ D l)
    {t : ℝ} (ht : t ∈ Ioo 0 δ) (finite : InX 0 L (u t)) (solenoidal : Solenoidal L (u t))
    {q : Scalar} (mean : q 0 = 0) (finite_q : InX 0 L (gradCoeff L q)) :
    (∀ x, HasDerivAt (fun s => field L (u s) x)
      ((nu : ℂ) • laplacian L (u t) x - convection L (u t) (u t) x -
        pressureGradient L q x + field L (g t) x) t) ↔ q = pressure L (u t) (u t) := by
  have balance := momentum_balance viscous cg cB eu summable bound ht finite solenoidal
  constructor
  · intro closes
    have second : Summable fun l => ‖kappa L l‖ ^ 2 * ‖u t l‖ :=
      (summable.div_const nu).of_nonneg_of_le (fun l => by positivity) fun l => by
        rw [le_div_iff₀ viscous]
        linarith [bound t ht l, norm_nonneg (g t l), norm_nonneg (B L (u t) (u t) l)]
    have finite_p := (convection_eq_B_sub_grad finite (inH_of_second finite second)
      solenoidal 0).1
    refine pressure_unique_field mean (pressure_zero L _ _) finite_q finite_p fun x => ?_
    exact sub_right_inj.mp (add_right_cancel ((closes x).unique (balance x)))
  · rintro rfl
    exact balance

/-- The pressure is physical on fields for paths in the class: for `0 < ν`, `0 < ρ`, a mild
solution that is a path in `X_ρ` with a forcing path in `X_ρ`, at an interior time with
solenoidal `u t`, a mean-zero `q` with summable gradient coefficients closes the momentum
balance at every `x` if and only if `q = pressure u u`. -/
theorem pressure_is_physical_class {nu ρ δ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 < nu) (radius : 0 < ρ) (pu : PathIn ρ L δ u) (pg : PathIn ρ L δ g)
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {t : ℝ} (ht : t ∈ Ioo 0 δ)
    (solenoidal : Solenoidal L (u t)) {q : Scalar} (mean : q 0 = 0)
    (finite_q : InX 0 L (gradCoeff L q)) :
    (∀ x, HasDerivAt (fun s => field L (u s) x)
      ((nu : ℂ) • laplacian L (u t) x - convection L (u t) (u t) x -
        pressureGradient L q x + field L (g t) x) t) ↔ q = pressure L (u t) (u t) := by
  obtain ⟨D, summable, bound⟩ := Spectrum.majorant_of_class viscous.le radius pu pg
  exact pressure_is_physical_field viscous cg cB eu summable
    (fun s hs => bound s (Ioo_subset_Icc_self hs)) ht
    (inX_zero radius.le (pu.inX (Ioo_subset_Icc_self ht))) solenoidal mean finite_q

end Navier.Stokes3Analytic.Field

/-- info: 'Navier.Stokes3Analytic.Field.isCompact_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Field.isCompact_box

/-- info: 'Navier.Stokes3Analytic.Field.cellVolume_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Field.cellVolume_ne_zero

/-- info: 'Navier.Stokes3Analytic.Field.integral_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Field.integral_phase

/-- info: 'Navier.Stokes3Analytic.Field.wave_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Field.wave_eq_prod

/-- info: 'Navier.Stokes3Analytic.Field.integral_wave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Field.integral_wave

/-- info: 'Navier.Stokes3Analytic.Field.integral_wave_smul_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Field.integral_wave_smul_field

/-- info: 'Navier.Stokes3Analytic.Field.field_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Field.field_injective

/-- info: 'Navier.Stokes3Analytic.Field.pressure_unique_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Field.pressure_unique_field

/-- info: 'Navier.Stokes3Analytic.Field.pressure_is_physical_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Field.pressure_is_physical_field

/-- info: 'Navier.Stokes3Analytic.Field.pressure_is_physical_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Field.pressure_is_physical_class
