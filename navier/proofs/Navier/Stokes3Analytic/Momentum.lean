import Navier.Stokes3Analytic.Physical
import Navier.Stokes3Analytic.Dissipation

/-! The momentum balance of the reconstructed fields.

The physical convection `(a · ∇) b = ∑_i a_i ∂_i b` of two reconstructed fields is the
reconstruction of `Bilinear.convolve a b`: the product of the two absolutely convergent mode sums
is a sum over pairs `(p, q)`, `e^{i kappa p · x} e^{i kappa q · x} = e^{i kappa (p + q) · x}`, and
the shear `(p, q) ↦ (p + q, q)` regroups it by output mode (`convection_eq_convolve`). With
`B = convolve + i kappa pressure` the reconstructed `B a b` is the convection plus the gradient
of the reconstructed pressure, so `B` is the Leray projection of the convection in physical
space (`convection_eq_B_sub_grad`), and the termwise pressure gradient is the true derivative
(`hasDerivAt_pressureField`). Differentiating the Duhamel identity gives
`d/dt u_l = -ν |kappa l|^2 u_l + g_l - B(u, u)_l` at every interior time (`coeff_momentum`);
under a summable majorant of the three terms the reconstructed velocity satisfies
`∂_t u = ν Δu - (u · ∇) u - ∇p + g` pointwise (`momentum_balance`), with `Δ` the termwise
series, which is the sum of the true second partials under a summable second moment
(`laplacian_eq_second`); the termwise gradient is `fderiv` by `Physical.gradient_eq_fderiv`.
The mean-zero pressure closing the coefficientwise balance is unique and equals `pressure u u`
(`pressure_is_physical`). -/

namespace Navier.Stokes3Analytic.Momentum

open Set Filter Topology MeasureTheory Bilinear Pressure Physical Mild Local Dissipation

/-! ### Convection -/

/-- The physical convection `(a · ∇) b (x) = ∑_i a_i(x) ∂_i b(x)`, with the termwise gradient. -/
noncomputable def convection (L : Lengths) (a b : Coeff) (x : Fin 3 → ℝ) :
    EuclideanSpace ℂ (Fin 3) :=
  ∑ i, field L a x i • gradient L b i x

theorem pairing_add (L : Lengths) (p q : Mode) (x : Fin 3 → ℝ) :
    pairing L (p + q) x = pairing L p x + pairing L q x := by
  simp only [pairing, kappa_add, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

theorem wave_add (L : Lengths) (p q : Mode) (x : Fin 3 → ℝ) :
    wave L (p + q) x = wave L p x * wave L q x := by
  rw [wave, pairing_add, phase_add]
  rfl

theorem summable_norm_of_inX {L : Lengths} {z : Coeff} (finite : InX 0 L z) :
    Summable fun l => ‖z l‖ := by
  simpa [InX, Trace.weight_zero] using finite

theorem inX_zero_of_le {L : Lengths} {z : Coeff} {D : Mode → ℝ} (summable : Summable D)
    (le : ∀ l, ‖z l‖ ≤ D l) : InX 0 L z :=
  summable.of_nonneg_of_le (term_nonneg 0 L z) fun l => by rw [Trace.weight_zero, one_mul]; exact le l

/-- The pair summand regrouped by output mode. -/
theorem pair_summand (L : Lengths) (a b : Coeff) (p q : Mode) (x : Fin 3 → ℝ) :
    ∑ i, (wave L p x * a p i) • ((Complex.I * ((kappa L q i : ℝ) : ℂ) * wave L q x) • b q) =
      wave L (p + q) x • term L a b (p + q) q := by
  rw [term, add_sub_cancel_right, smul_smul, smul_smul, wave_add]
  simp_rw [smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  rw [dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Absolute convergence of the convection double sum over `(l, m)`. -/
theorem summable_term_prod {L : Lengths} {a b : Coeff} (finite : InX 0 L a)
    (moment : InH 0 L b) : Summable fun c : Mode × Mode => ‖term L a b c.1 c.2‖ := by
  have product : Summable fun c : Mode × Mode => ‖a c.1‖ * (‖kappa L c.2‖ * ‖b c.2‖) :=
    Summable.mul_of_nonneg (summable_norm_of_inX finite) (summable_moment moment)
      (fun _ => norm_nonneg _) fun _ => by positivity
  refine (shear.summable_iff.mpr product).of_nonneg_of_le (fun _ => norm_nonneg _) fun c => ?_
  simp only [shear, Equiv.coe_fn_mk, Function.comp_apply]
  exact (norm_term_le L a b c.1 c.2).trans_eq (by ring)

/-- Under `InX 0 a` and `InH 0 b` the convection coefficients are absolutely summable. -/
theorem inX_convolve {L : Lengths} {a b : Coeff} (finite : InX 0 L a) (moment : InH 0 L b) :
    InX 0 L (convolve L a b) := by
  have prod := summable_term_prod finite moment
  have inner : ∀ l, Summable fun m => ‖term L a b l m‖ := fun l => prod.prod_factor l
  exact inX_zero_of_le prod.prod fun l => norm_tsum_le_tsum_norm (inner l)

/-- The convection mode sum: `(a · ∇) b = ∑_l convolve a b l e^{i kappa l · x}`. -/
theorem convection_hasSum {L : Lengths} {a b : Coeff} (finite : InX 0 L a) (moment : InH 0 L b)
    (x : Fin 3 → ℝ) :
    HasSum (fun l => wave L l x • convolve L a b l) (convection L a b x) := by
  have coordinate : ∀ i, HasSum (fun p => wave L p x * a p i) (field L a x i) := fun i => by
    simpa only [PiLp.smul_apply, smul_eq_mul, PiLp.proj_apply] using
      (field_hasSum le_rfl finite x).mapL (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin 3 => ℂ) i)
  have pairs : ∀ i, HasSum (fun c : Mode × Mode => (wave L c.1 x * a c.1 i) •
      ((Complex.I * ((kappa L c.2 i : ℝ) : ℂ) * wave L c.2 x) • b c.2))
      (field L a x i • gradient L b i x) := fun i => by
    refine HasSum.smul (R := ℂ) (M := EuclideanSpace ℂ (Fin 3))
      (f := fun p => wave L p x * a p i)
      (g := fun q => (Complex.I * ((kappa L q i : ℝ) : ℂ) * wave L q x) • b q) (coordinate i)
      (gradient_hasSum moment i x) ?_
    refine Summable.of_norm_bounded (Summable.mul_of_nonneg (summable_norm_of_inX finite)
      (summable_moment moment) (fun _ => norm_nonneg _) fun _ => by positivity) fun c => ?_
    rw [norm_smul, norm_mul, norm_wave, one_mul]
    exact mul_le_mul (PiLp.norm_apply_le (a c.1) i) (norm_gradient_term_le L b i c.2 x)
      (norm_nonneg _) (norm_nonneg _)
  have total := hasSum_sum (s := Finset.univ) fun i _ => pairs i
  simp only [pair_summand] at total
  have sheared : HasSum (fun c : Mode × Mode => wave L c.1 x • term L a b c.1 c.2)
      (convection L a b x) := by
    rw [← shear.symm.hasSum_iff]
    exact total
  have inner : ∀ l, Summable fun m => term L a b l m := fun l =>
    ((summable_term_prod finite moment).prod_factor l).of_norm
  exact sheared.prod_fiberwise fun l => (inner l).hasSum.const_smul (wave L l x)

/-- The convection of the reconstructed fields is the reconstruction of `convolve`. -/
theorem convection_eq_convolve {L : Lengths} {a b : Coeff} (finite : InX 0 L a)
    (moment : InH 0 L b) (x : Fin 3 → ℝ) :
    convection L a b x = field L (convolve L a b) x :=
  (convection_hasSum finite moment x).tsum_eq.symm

/-! ### The pressure gradient -/

/-- Coefficients `i p l kappa l` of the gradient of a scalar. -/
noncomputable def gradCoeff (L : Lengths) (p : Scalar) : Coeff :=
  fun l => (Complex.I * p l) • kappaC L l

/-- The termwise gradient `∑_l i p l kappa l e^{i kappa l · x}` of the reconstructed scalar. -/
noncomputable def pressureGradient (L : Lengths) (p : Scalar) (x : Fin 3 → ℝ) :
    EuclideanSpace ℂ (Fin 3) :=
  field L (gradCoeff L p) x

theorem norm_gradCoeff (L : Lengths) (p : Scalar) (l : Mode) :
    ‖gradCoeff L p l‖ = ‖kappa L l‖ * ‖p l‖ := by
  rw [gradCoeff, norm_smul, norm_mul, Complex.norm_I, one_mul, norm_kappaC, mul_comm]

/-- `B a b = convolve a b + gradCoeff (pressure a b)` as coefficient fields. -/
theorem B_eq_convolve_add_gradCoeff {L : Lengths} {a b : Coeff} (solenoidal : Solenoidal L a)
    (summable : ∀ l, Summable fun m => ‖term L a b l m‖) :
    B L a b = convolve L a b + gradCoeff L (pressure L a b) := by
  funext l
  ext i
  rw [B_eq_convolve_add_gradient solenoidal summable l i]
  simp [gradCoeff, kappaC]

/-- Field form of `B = convolve + i kappa pressure`: the reconstructed `B a b` is the convection
plus the gradient of the reconstructed pressure, and the pressure gradient coefficients are
absolutely summable. -/
theorem convection_eq_B_sub_grad {L : Lengths} {a b : Coeff} (finite : InX 0 L a)
    (moment : InH 0 L b) (solenoidal : Solenoidal L a) (x : Fin 3 → ℝ) :
    InX 0 L (gradCoeff L (pressure L a b)) ∧
      convection L a b x = field L (B L a b) x - pressureGradient L (pressure L a b) x := by
  obtain ⟨summable, finite_B, -⟩ := bilinear_estimate le_rfl finite moment
  have identity := B_eq_convolve_add_gradCoeff solenoidal summable
  have finite_grad : InX 0 L (gradCoeff L (pressure L a b)) := by
    have difference := finite_B.sub (inX_convolve finite moment)
    rwa [identity, add_sub_cancel_left] at difference
  refine ⟨finite_grad, ?_⟩
  have sum := (convection_hasSum finite moment x).add (field_hasSum le_rfl finite_grad x)
  simp only [← smul_add] at sum
  rw [pressureGradient, eq_sub_iff_add_eq, field, identity]
  exact sum.tsum_eq.symm

theorem pressureGradient_apply {L : Lengths} {p : Scalar} (finite : InX 0 L (gradCoeff L p))
    (x : Fin 3 → ℝ) (j : Fin 3) :
    pressureGradient L p x j =
      ∑' l, Complex.I * ((kappa L l j : ℝ) : ℂ) * wave L l x * p l := by
  rw [pressureGradient, field, tsum_coordinate (field_hasSum le_rfl finite x).summable]
  refine tsum_congr fun l => ?_
  simp only [gradCoeff, kappaC, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The termwise pressure gradient is the true partial derivative of the reconstructed scalar. -/
theorem hasDerivAt_pressureField {L : Lengths} {p : Scalar} (finite : InS 0 L p)
    (moment : InX 0 L (gradCoeff L p)) (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s : ℝ => pressureField L p (x + s • Pi.single j 1))
      (pressureGradient L p x j) 0 := by
  have bound : Summable fun l => ‖kappa L l‖ * ‖p l‖ := by
    simpa [norm_gradCoeff] using summable_norm_of_inX moment
  have line := hasDerivAt_tsum bound
    (fun l s => (hasDerivAt_wave L l x j s).mul_const (p l))
    (fun l s => by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_wave, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (norm_kappa_apply_le L l j) (norm_nonneg _))
    (pressureField_hasSum finite (x + (0 : ℝ) • Pi.single j 1)).summable 0
  rw [pressureGradient_apply moment]
  simp only [zero_smul, add_zero] at line
  exact line

/-! ### The coefficientwise momentum balance -/

theorem heat_zero (nu : ℝ) (L : Lengths) (l : Mode) : heat nu 0 L l = 1 := by simp [heat]

theorem hasDerivAt_heat (nu : ℝ) (L : Lengths) (l : Mode) (t : ℝ) :
    HasDerivAt (fun s => (heat nu s L l : ℂ))
      (((-(nu * ‖kappa L l‖ ^ 2) * heat nu t L l : ℝ) : ℂ)) t := by
  have line : (fun s => heat nu s L l) = fun s => Real.exp (s * -(nu * ‖kappa L l‖ ^ 2)) :=
    funext fun s => by rw [heat]; ring_nf
  have real : HasDerivAt (fun s => heat nu s L l)
      (Real.exp (t * -(nu * ‖kappa L l‖ ^ 2)) * -(nu * ‖kappa L l‖ ^ 2)) t := by
    rw [line]
    exact (hasDerivAt_mul_const _).exp
  exact real.ofReal_comp.congr_deriv (by rw [heat]; congr 1; ring_nf)

/-- Each coefficient of a mild solution is differentiable at every interior time, with
`d/dt u_l = -ν |kappa l|^2 u_l + g_l - B(u, u)_l`. -/
theorem coeff_momentum {nu δ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {t : ℝ} (ht : t ∈ Ioo 0 δ) (l : Mode) :
    HasDerivAt (fun s => u s l)
      (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • u t l + (g t l - B L (u t) (u t) l)) t := by
  set f := fun τ => g τ l - B L (u τ) (u τ) l with f_def
  have cf : ContinuousOn (fun τ => (heat nu (-τ) L l : ℂ) • f τ) (Icc 0 δ) :=
    (Complex.continuous_ofReal.comp ((continuous_heat_time nu L l).comp
      continuous_neg)).continuousOn.smul ((cg l).sub (cB l))
  set F := fun s => u0 l + ∫ τ in (0 : ℝ)..s, (heat nu (-τ) L l : ℂ) • f τ with F_def
  have factor : ∀ s ∈ Icc 0 δ, u s l = (heat nu s L l : ℂ) • F s := fun s hs => by
    rw [coeff_mild cg cB eu hs l, F_def, smul_add, ← intervalIntegral.integral_smul]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [f_def]
    rw [smul_smul, ← Complex.ofReal_mul, heat_add, ← sub_eq_add_neg]
  have integral : HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, (heat nu (-τ) L l : ℂ) • f τ)
      ((heat nu (-t) L l : ℂ) • f t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((cf.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable)
      ((cf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (cf.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have product := (hasDerivAt_heat nu L l t).smul (integral.const_add (u0 l))
  have local_eq : (fun s => u s l) =ᶠ[𝓝 t] fun s => (heat nu s L l : ℂ) • F s :=
    Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) factor
  refine (product.congr_of_eventuallyEq local_eq).congr_deriv ?_
  rw [factor t (Ioo_subset_Icc_self ht), smul_smul, ← Complex.ofReal_mul, heat_add,
    add_neg_cancel, heat_zero, Complex.ofReal_one, one_smul, smul_smul, ← Complex.ofReal_mul,
    add_comm]

/-! ### The physical momentum balance -/

/-- Coefficients `-|kappa l|^2 z l` of the termwise Laplacian. -/
noncomputable def lapCoeff (L : Lengths) (z : Coeff) : Coeff :=
  fun l => ((-‖kappa L l‖ ^ 2 : ℝ) : ℂ) • z l

/-- The termwise Laplacian `-∑_l |kappa l|^2 z l e^{i kappa l · x}`. -/
noncomputable def laplacian (L : Lengths) (z : Coeff) (x : Fin 3 → ℝ) : EuclideanSpace ℂ (Fin 3) :=
  field L (lapCoeff L z) x

theorem norm_lapCoeff (L : Lengths) (z : Coeff) (l : Mode) :
    ‖lapCoeff L z l‖ = ‖kappa L l‖ ^ 2 * ‖z l‖ := by
  rw [lapCoeff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]

/-- A finite mass and a summable second moment give a finite first moment. -/
theorem inH_of_second {L : Lengths} {z : Coeff} (finite : InX 0 L z)
    (second : Summable fun l => ‖kappa L l‖ ^ 2 * ‖z l‖) : InH 0 L z :=
  ((summable_norm_of_inX finite).add second).of_nonneg_of_le
    (fun l => mul_nonneg (mul_nonneg (weight_pos 0 L l).le (norm_nonneg _)) (norm_nonneg _))
    fun l => by
    rw [Trace.weight_zero, one_mul, ← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖kappa L l‖ - 1)]) (norm_nonneg _)

/-- Coefficients `i kappa_j z l` of the termwise partial derivative `∂_j`. -/
noncomputable def partialCoeff (L : Lengths) (z : Coeff) (j : Fin 3) : Coeff :=
  fun l => (Complex.I * ((kappa L l j : ℝ) : ℂ)) • z l

theorem norm_partialCoeff_le (L : Lengths) (z : Coeff) (j : Fin 3) (l : Mode) :
    ‖partialCoeff L z j l‖ ≤ ‖kappa L l‖ * ‖z l‖ := by
  rw [partialCoeff, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_kappa_apply_le L l j) (norm_nonneg _)

theorem gradient_eq_field (L : Lengths) (z : Coeff) (j : Fin 3) (x : Fin 3 → ℝ) :
    gradient L z j x = field L (partialCoeff L z j) x :=
  tsum_congr fun l => by rw [partialCoeff, smul_smul, mul_comm (wave L l x)]

/-- With a summable second moment the termwise Laplacian is the sum of the true second partial
derivatives: `∂_j (∂_j u)` exists along each coordinate line and `Δu = ∑_j ∂_j ∂_j u`. -/
theorem laplacian_eq_second {L : Lengths} {z : Coeff} (moment : InH 0 L z)
    (second : Summable fun l => ‖kappa L l‖ ^ 2 * ‖z l‖) (x : Fin 3 → ℝ) :
    (∀ j, HasDerivAt (fun s : ℝ => gradient L z j (x + s • Pi.single j 1))
      (gradient L (partialCoeff L z j) j x) 0) ∧
      laplacian L z x = ∑ j, gradient L (partialCoeff L z j) j x := by
  have finite_j : ∀ j, InX 0 L (partialCoeff L z j) := fun j =>
    inX_zero_of_le (summable_moment moment) (norm_partialCoeff_le L z j)
  have moment_j : ∀ j, InH 0 L (partialCoeff L z j) := fun j =>
    second.of_nonneg_of_le
      (fun l => mul_nonneg (mul_nonneg (weight_pos 0 L l).le (norm_nonneg _)) (norm_nonneg _))
      fun l => by
      rw [Trace.weight_zero, one_mul, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_partialCoeff_le L z j l) (norm_nonneg _)
  refine ⟨fun j => ?_, ?_⟩
  · simp_rw [gradient_eq_field L z j]
    exact hasDerivAt_field (finite_j j) (moment_j j) x j
  have total := hasSum_sum (s := Finset.univ) fun j _ => gradient_hasSum (moment_j j) j x
  have finite_lap : InX 0 L (lapCoeff L z) :=
    inX_zero_of_le second fun l => (norm_lapCoeff L z l).le
  refine (field_hasSum le_rfl finite_lap x).unique (total.congr_fun fun l => ?_)
  simp only [partialCoeff, lapCoeff, smul_smul, ← Finset.sum_smul]
  congr 1
  have square : ‖kappa L l‖ ^ 2 = ∑ j, kappa L l j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [square]
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The momentum balance of the reconstructed fields: for a mild solution and a summable
majorant `D` of `ν |kappa l|^2 |u_l| + |g_l| + |B(u, u)_l|` on `(0, δ)`, at an interior time
with `InX 0 (u t)` and solenoidal `u t`, `∂_t u = ν Δu - (u · ∇) u - ∇p + g` at every `x`, with
`p` the reconstructed `pressure u u`, `∇p` its true gradient (`hasDerivAt_pressureField`) and
`Δ` the termwise series (the true Laplacian by `laplacian_eq_second`, whose second-moment
hypothesis follows from `D`). -/
theorem momentum_balance {nu δ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (viscous : 0 < nu) (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {D : Mode → ℝ} (summable : Summable D)
    (bound : ∀ s ∈ Ioo 0 δ, ∀ l,
      nu * ‖kappa L l‖ ^ 2 * ‖u s l‖ + ‖g s l‖ + ‖B L (u s) (u s) l‖ ≤ D l)
    {t : ℝ} (ht : t ∈ Ioo 0 δ) (finite : InX 0 L (u t)) (solenoidal : Solenoidal L (u t))
    (x : Fin 3 → ℝ) :
    HasDerivAt (fun s => field L (u s) x)
      ((nu : ℂ) • laplacian L (u t) x - convection L (u t) (u t) x -
        pressureGradient L (pressure L (u t) (u t)) x + field L (g t) x) t := by
  have norm_rate : ∀ l, ‖(((-(nu * ‖kappa L l‖ ^ 2)) : ℝ) : ℂ)‖ = nu * ‖kappa L l‖ ^ 2 := fun l => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  have main := hasDerivAt_tsum_of_isPreconnected summable isOpen_Ioo isPreconnected_Ioo
    (fun l s hs => (coeff_momentum cg cB eu hs l).const_smul (wave L l x))
    (fun l s hs => by
      rw [norm_smul, norm_wave, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_rate]
      linarith [bound s hs l, norm_sub_le (g s l) (B L (u s) (u s) l),
        norm_nonneg (u s l)])
    ht (field_hasSum le_rfl finite x).summable ht
  have nonneg : ∀ l, 0 ≤ nu * ‖kappa L l‖ ^ 2 * ‖u t l‖ := fun l => by positivity
  have second : Summable fun l => ‖kappa L l‖ ^ 2 * ‖u t l‖ :=
    (summable.div_const nu).of_nonneg_of_le (fun l => by positivity) fun l => by
      rw [le_div_iff₀ viscous]
      linarith [bound t ht l, norm_nonneg (g t l), norm_nonneg (B L (u t) (u t) l)]
  have moment := inH_of_second finite second
  have finite_g : InX 0 L (g t) := inX_zero_of_le summable fun l => by
    linarith [bound t ht l, nonneg l, norm_nonneg (B L (u t) (u t) l)]
  have finite_lap : InX 0 L (lapCoeff L (u t)) :=
    inX_zero_of_le second fun l => (norm_lapCoeff L (u t) l).le
  have finite_B := (bilinear_estimate le_rfl finite moment).2.1
  obtain ⟨-, identity⟩ := convection_eq_B_sub_grad finite moment solenoidal x
  have sum := ((field_hasSum le_rfl finite_lap x).const_smul (nu : ℂ)).add
    ((field_hasSum le_rfl finite_g x).sub (field_hasSum le_rfl finite_B x))
  refine main.congr_deriv ?_
  calc _ = ∑' l, ((nu : ℂ) • (wave L l x • lapCoeff L (u t) l) +
        (wave L l x • g t l - wave L l x • B L (u t) (u t) l)) := tsum_congr fun l => by
          simp only [lapCoeff, smul_add, smul_sub]
          push_cast
          module
    _ = _ := by
      rw [sum.tsum_eq, laplacian, identity]
      abel

/-! ### Uniqueness of the pressure -/

theorem kappaC_ne_zero (L : Lengths) {l : Mode} (nonzero : l ≠ 0) : kappaC L l ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_kappaC, norm_ne_zero_iff, Ne, kappa_eq_zero_iff]
  exact nonzero

/-- Two mean-zero scalars with equal gradient coefficients are equal. -/
theorem gradCoeff_injective {L : Lengths} {p q : Scalar} (mean_p : p 0 = 0) (mean_q : q 0 = 0)
    (equal : gradCoeff L p = gradCoeff L q) : p = q := by
  funext l
  by_cases zero : l = 0
  · rw [zero, mean_p, mean_q]
  have := smul_left_injective ℂ (kappaC_ne_zero L zero) (congrFun equal l)
  exact mul_left_cancel₀ Complex.I_ne_zero this

/-- The reconstructed pressure is physical: at an interior time of a mild solution, a
mean-zero scalar `q` closes the coefficientwise momentum balance
`d/dt u_l = -ν |kappa l|^2 u_l + g_l - (convolve(u, u)_l + i kappa l q_l)` if and only if
`q = pressure u u`. -/
theorem pressure_is_physical {nu δ : ℝ} {L : Lengths} {u0 : Coeff} {g u : ℝ → Coeff}
    (cg : ∀ l, ContinuousOn (fun s => g s l) (Icc 0 δ))
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (eu : ∀ t ∈ Icc 0 δ, u t = mild nu L u0 g u t) {t : ℝ} (ht : t ∈ Ioo 0 δ)
    (finite : InX 0 L (u t)) (moment : InH 0 L (u t)) (solenoidal : Solenoidal L (u t))
    {q : Scalar} (mean : q 0 = 0) :
    (∀ l, HasDerivAt (fun s => u s l) (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • u t l +
        (g t l - (convolve L (u t) (u t) l + gradCoeff L q l))) t) ↔
      q = pressure L (u t) (u t) := by
  have identity := B_eq_convolve_add_gradCoeff solenoidal
    (bilinear_estimate le_rfl finite moment).1
  constructor
  · intro balance
    refine gradCoeff_injective (L := L) mean (pressure_zero L _ _) (funext fun l => ?_)
    have equal := (coeff_momentum cg cB eu ht l).unique (balance l)
    rw [identity, Pi.add_apply, add_right_inj, sub_right_inj, add_right_inj] at equal
    exact equal.symm
  · rintro rfl l
    rw [← Pi.add_apply (convolve L (u t) (u t)), ← identity]
    exact coeff_momentum cg cB eu ht l

end Navier.Stokes3Analytic.Momentum

/-- info: 'Navier.Stokes3Analytic.Momentum.pairing_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.pairing_add

/-- info: 'Navier.Stokes3Analytic.Momentum.wave_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.wave_add

/-- info: 'Navier.Stokes3Analytic.Momentum.summable_norm_of_inX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.summable_norm_of_inX

/-- info: 'Navier.Stokes3Analytic.Momentum.inX_zero_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.inX_zero_of_le

/-- info: 'Navier.Stokes3Analytic.Momentum.pair_summand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.pair_summand

/-- info: 'Navier.Stokes3Analytic.Momentum.summable_term_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.summable_term_prod

/-- info: 'Navier.Stokes3Analytic.Momentum.inX_convolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.inX_convolve

/-- info: 'Navier.Stokes3Analytic.Momentum.convection_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.convection_hasSum

/-- info: 'Navier.Stokes3Analytic.Momentum.convection_eq_convolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.convection_eq_convolve

/-- info: 'Navier.Stokes3Analytic.Momentum.norm_gradCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.norm_gradCoeff

/-- info: 'Navier.Stokes3Analytic.Momentum.B_eq_convolve_add_gradCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.B_eq_convolve_add_gradCoeff

/-- info: 'Navier.Stokes3Analytic.Momentum.convection_eq_B_sub_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.convection_eq_B_sub_grad

/-- info: 'Navier.Stokes3Analytic.Momentum.pressureGradient_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.pressureGradient_apply

/-- info: 'Navier.Stokes3Analytic.Momentum.hasDerivAt_pressureField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.hasDerivAt_pressureField

/-- info: 'Navier.Stokes3Analytic.Momentum.heat_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.heat_zero

/-- info: 'Navier.Stokes3Analytic.Momentum.hasDerivAt_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.hasDerivAt_heat

/-- info: 'Navier.Stokes3Analytic.Momentum.coeff_momentum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.coeff_momentum

/-- info: 'Navier.Stokes3Analytic.Momentum.norm_lapCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.norm_lapCoeff

/-- info: 'Navier.Stokes3Analytic.Momentum.inH_of_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.inH_of_second

/-- info: 'Navier.Stokes3Analytic.Momentum.norm_partialCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.norm_partialCoeff_le

/-- info: 'Navier.Stokes3Analytic.Momentum.gradient_eq_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.gradient_eq_field

/-- info: 'Navier.Stokes3Analytic.Momentum.laplacian_eq_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.laplacian_eq_second

/-- info: 'Navier.Stokes3Analytic.Momentum.momentum_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.momentum_balance

/-- info: 'Navier.Stokes3Analytic.Momentum.kappaC_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.kappaC_ne_zero

/-- info: 'Navier.Stokes3Analytic.Momentum.gradCoeff_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.gradCoeff_injective

/-- info: 'Navier.Stokes3Analytic.Momentum.pressure_is_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Momentum.pressure_is_physical
