import Navier.Stokes3Analytic.Bilinear
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Heat multiplier, heat-bilinear estimate and the Duhamel bilinear term.

`S t` multiplies mode `l` by `exp(-ν |κ l|² t)`. For solenoidal `a` the derivative of the
convection sits on the output frequency, so `S t` absorbs it with the scalar bound
`r exp(-ν r² t) ≤ (2 e ν t)^(-1/2)` and only the undifferentiated norms of `a` and `b`
enter. The Duhamel term is defined coefficientwise by interval integrals; finite partial sums
over modes commute with the integral, which bounds the weighted sum without an interchange
theorem. Continuity in the upper endpoint follows from the short-time split with an explicit
`√h` modulus. -/

namespace Navier.Stokes3Analytic.Mild

open Set MeasureTheory Filter Topology Bilinear

/-- Heat multiplier `exp(-ν |κ l|² t)`. -/
noncomputable def heat (nu t : ℝ) (L : Lengths) (l : Mode) : ℝ :=
  Real.exp (-(nu * ‖kappa L l‖ ^ 2 * t))

theorem heat_pos (nu t : ℝ) (L : Lengths) (l : Mode) : 0 < heat nu t L l := Real.exp_pos _

theorem heat_le_one {nu t : ℝ} (viscous : 0 ≤ nu) (time : 0 ≤ t) (L : Lengths) (l : Mode) :
    heat nu t L l ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem heat_add (nu s t : ℝ) (L : Lengths) (l : Mode) :
    heat nu s L l * heat nu t L l = heat nu (s + t) L l := by
  rw [heat, heat, heat, ← Real.exp_add]
  ring_nf

theorem heat_neg (nu t : ℝ) (L : Lengths) (l : Mode) : heat nu t L (-l) = heat nu t L l := by
  simp [heat, kappa_neg]

theorem heat_anti {nu s t : ℝ} (viscous : 0 ≤ nu) (order : s ≤ t) (L : Lengths) (l : Mode) :
    heat nu t L l ≤ heat nu s L l := by
  unfold heat
  gcongr

theorem continuous_heat (nu : ℝ) (L : Lengths) (l : Mode) (T : ℝ) :
    Continuous fun s => heat nu (T - s) L l := by
  unfold heat
  fun_prop

theorem one_sub_heat_le (nu t : ℝ) (L : Lengths) (l : Mode) :
    1 - heat nu t L l ≤ nu * ‖kappa L l‖ ^ 2 * t := by
  have := Real.add_one_le_exp (-(nu * ‖kappa L l‖ ^ 2 * t))
  unfold heat
  linarith

/-- Scalar smoothing: `r exp(-ν r² t) ≤ (2 e ν t)^(-1/2)`. -/
theorem smoothing {nu t : ℝ} (viscous : 0 < nu) (time : 0 < t) (r : ℝ) :
    r * Real.exp (-(nu * r ^ 2 * t)) ≤ (2 * Real.exp 1 * nu * t) ^ (-1/2 : ℝ) := by
  set X := 2 * Real.exp 1 * nu * t with X_def
  have X_pos : 0 < X := by positivity
  set y := 2 * (nu * r ^ 2 * t) with y_def
  have tangent : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
  have scaled : X * r ^ 2 ≤ Real.exp y := by
    have : Real.exp y = Real.exp 1 * Real.exp (y - 1) := by rw [← Real.exp_add]; ring_nf
    rw [this]
    have : X * r ^ 2 = Real.exp 1 * y := by rw [X_def, y_def]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left tangent (Real.exp_pos 1).le
  have square : (r * Real.exp (-(nu * r ^ 2 * t))) ^ 2 ≤ X⁻¹ := by
    have expand : (r * Real.exp (-(nu * r ^ 2 * t))) ^ 2 = r ^ 2 * Real.exp (-y) := by
      rw [mul_pow, ← Real.exp_nat_mul, y_def]
      ring_nf
    rw [expand, ← one_div, le_div_iff₀ X_pos]
    calc r ^ 2 * Real.exp (-y) * X = (X * r ^ 2) * Real.exp (-y) := by ring
      _ ≤ Real.exp y * Real.exp (-y) :=
          mul_le_mul_of_nonneg_right scaled (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have root : X ^ (-1/2 : ℝ) = Real.sqrt X⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg X_pos.le]
    norm_num
  rw [root]
  exact (le_abs_self _).trans (Real.abs_le_sqrt square)

theorem integral_kernel_zero {nu h : ℝ} (viscous : 0 < nu) (length : 0 ≤ h) :
    ∫ u in (0 : ℝ)..h, (2 * Real.exp 1 * nu * u) ^ (-1/2 : ℝ) =
      Real.sqrt (2 * h / (Real.exp 1 * nu)) := by
  set c := 2 * Real.exp 1 * nu with c_def
  have c_pos : 0 < c := by positivity
  have split : EqOn (fun u => (c * u) ^ (-1/2 : ℝ)) (fun u => c ^ (-1/2 : ℝ) * u ^ (-1/2 : ℝ))
      (uIcc 0 h) := by
    intro u hu
    rw [uIcc_of_le length] at hu
    exact Real.mul_rpow c_pos.le hu.1
  rw [intervalIntegral.integral_congr split, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num))]
  have half : (-1/2 : ℝ) + 1 = 1/2 := by norm_num
  rw [half, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow,
    show (-1/2 : ℝ) = -(1/2) by norm_num, Real.rpow_neg c_pos.le, ← Real.sqrt_eq_rpow]
  have quotient : 2 * h / (Real.exp 1 * nu) = 2 ^ 2 * h / c := by
    rw [c_def]
    field_simp
  have four : Real.sqrt (2 ^ 2 * h) = 2 * Real.sqrt h := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [quotient, Real.sqrt_div (by positivity), four]
  have : 0 < Real.sqrt c := Real.sqrt_pos.mpr c_pos
  field_simp

theorem intervalIntegrable_kernel_zero {nu h : ℝ} (viscous : 0 < nu) (length : 0 ≤ h) :
    IntervalIntegrable (fun u => (2 * Real.exp 1 * nu * u) ^ (-1/2 : ℝ)) volume 0 h := by
  rcases length.eq_or_lt with zero | positive
  · rw [← zero]
  · apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
    rw [integral_kernel_zero viscous positive.le]
    exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- The kernel ending at `T`: `∫_{T-h}^T (2 e ν (T - s))^(-1/2) ds = √(2 h / (e ν))`. -/
theorem integral_kernel {nu h : ℝ} (viscous : 0 < nu) (length : 0 ≤ h) (T : ℝ) :
    ∫ s in (T - h)..T, (2 * Real.exp 1 * nu * (T - s)) ^ (-1/2 : ℝ) =
      Real.sqrt (2 * h / (Real.exp 1 * nu)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => (2 * Real.exp 1 * nu * u) ^ (-1/2 : ℝ)),
    sub_self, sub_sub_cancel, integral_kernel_zero viscous length]

theorem intervalIntegrable_kernel {nu h : ℝ} (viscous : 0 < nu) (length : 0 ≤ h) (T : ℝ) :
    IntervalIntegrable (fun s => (2 * Real.exp 1 * nu * (T - s)) ^ (-1/2 : ℝ)) volume
      (T - h) T := by
  have := (intervalIntegrable_kernel_zero viscous length).comp_sub_left T
  simpa using this.symm

/-- The smoothing integral of item (L3): `∫_0^h (2 e ν (h - s))^(-1/2) ds = √(2 h / (e ν))`. -/
theorem integral_smoothing {nu h : ℝ} (viscous : 0 < nu) (length : 0 ≤ h) :
    ∫ s in (0 : ℝ)..h, (2 * Real.exp 1 * nu * (h - s)) ^ (-1/2 : ℝ) =
      Real.sqrt (2 * h / (Real.exp 1 * nu)) := by
  simpa using integral_kernel viscous length h

/-- The cubed smoothing kernel at time `(T - s) / 3`. -/
noncomputable def cube (nu T s : ℝ) : ℝ :=
  ((2 * Real.exp 1 * nu * ((T - s) / 3)) ^ (-1/2 : ℝ)) ^ 3

theorem intervalIntegrable_cube {nu h T : ℝ} (viscous : 0 < nu) (positive : 0 < h)
    (order : h ≤ T) : IntervalIntegrable (cube nu T) volume 0 (T - h) := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.pow
  apply ContinuousOn.rpow_const (by fun_prop)
  intro s hs
  rw [uIcc_of_le (by linarith)] at hs
  left
  have : 0 < T - s := by linarith [hs.2]
  positivity

/-- `∫_0^{T-h} (2 e ν (T - s) / 3)^(-3/2) ds ≤ 2 (2 e ν / 3)^(-3/2) / √h`. -/
theorem integral_cube_le {nu h T : ℝ} (viscous : 0 < nu) (positive : 0 < h) (order : h ≤ T) :
    ∫ s in (0 : ℝ)..(T - h), cube nu T s ≤
      2 * (2 * Real.exp 1 * nu / 3) ^ (-3/2 : ℝ) / Real.sqrt h := by
  set c := 2 * Real.exp 1 * nu / 3 with c_def
  have c_pos : 0 < c := by positivity
  unfold cube
  rw [intervalIntegral.integral_comp_sub_left
      (fun u => ((2 * Real.exp 1 * nu * (u / 3)) ^ (-1/2 : ℝ)) ^ 3), sub_sub_cancel, sub_zero]
  have split : EqOn (fun u => ((2 * Real.exp 1 * nu * (u / 3)) ^ (-1/2 : ℝ)) ^ 3)
      (fun u => c ^ (-3/2 : ℝ) * u ^ (-3/2 : ℝ)) (uIcc h T) := by
    intro u hu
    rw [uIcc_of_le order] at hu
    have u_pos : 0 < u := positive.trans_le hu.1
    simp only
    rw [show 2 * Real.exp 1 * nu * (u / 3) = c * u by rw [c_def]; ring,
      ← Real.rpow_mul_natCast (by positivity), ← Real.mul_rpow c_pos.le u_pos.le]
    norm_num
  have outside : (0 : ℝ) ∉ uIcc h T := by
    rw [uIcc_of_le order]
    exact fun inside => absurd inside.1 (not_le.mpr positive)
  rw [intervalIntegral.integral_congr split, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by norm_num, outside⟩)]
  have exponent : (-3/2 : ℝ) + 1 = -(1/2) := by norm_num
  rw [exponent, Real.rpow_neg (positive.trans_le order).le, Real.rpow_neg positive.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have h_root : 0 < Real.sqrt h := Real.sqrt_pos.mpr positive
  have T_root : 0 < Real.sqrt T := Real.sqrt_pos.mpr (positive.trans_le order)
  have value : ((Real.sqrt T)⁻¹ - (Real.sqrt h)⁻¹) / -(1/2 : ℝ) =
      2 * (Real.sqrt h)⁻¹ - 2 * (Real.sqrt T)⁻¹ := by ring
  rw [value]
  have : 0 ≤ (Real.sqrt T)⁻¹ := inv_nonneg.mpr T_root.le
  have weight := Real.rpow_nonneg c_pos.le (-3 * 2⁻¹ : ℝ)
  calc _ ≤ c ^ (-3 * 2⁻¹ : ℝ) * (2 * (Real.sqrt h)⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith) weight
    _ = _ := by rw [div_eq_mul_inv, show (-3/2 : ℝ) = -3 * 2⁻¹ by norm_num]; ring

/-- Heat action on coefficient fields. -/
noncomputable def S (nu t : ℝ) (L : Lengths) (z : Coeff) : Coeff :=
  fun l => (heat nu t L l : ℂ) • z l

theorem norm_S (nu t : ℝ) (L : Lengths) (z : Coeff) (l : Mode) :
    ‖S nu t L z l‖ = heat nu t L l * ‖z l‖ := by
  rw [S, norm_smul, Complex.norm_real, Real.norm_of_nonneg (heat_pos nu t L l).le]

/-- `S` is a contraction of the weighted norm for `t ≥ 0`. -/
theorem normRho_S_le {nu t ρ : ℝ} (viscous : 0 ≤ nu) (time : 0 ≤ t) {L : Lengths} {z : Coeff}
    (finite : InX ρ L z) : InX ρ L (S nu t L z) ∧ normRho ρ L (S nu t L z) ≤ normRho ρ L z := by
  have term : ∀ l, weight ρ L l * ‖S nu t L z l‖ ≤ weight ρ L l * ‖z l‖ := fun l => by
    rw [norm_S]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (heat_le_one viscous time L l)) (weight_pos ρ L l).le
  have member : InX ρ L (S nu t L z) := finite.of_nonneg_of_le (term_nonneg ρ L _) term
  exact ⟨member, Summable.tsum_le_tsum term member finite⟩

theorem S_isReal (nu t : ℝ) (L : Lengths) {z : Coeff} (real : IsReal z) :
    IsReal (S nu t L z) := fun l i => by
  simp only [S, PiLp.smul_apply, smul_eq_mul, heat_neg, real l i, map_mul, Complex.conj_ofReal]

theorem S_meanZero (nu t : ℝ) (L : Lengths) {z : Coeff} (mean : MeanZero z) :
    MeanZero (S nu t L z) := by
  change (heat nu t L 0 : ℂ) • z 0 = 0
  rw [show z 0 = 0 from mean, smul_zero]

theorem S_solenoidal (nu t : ℝ) (L : Lengths) {z : Coeff} (solenoidal : Solenoidal L z) :
    Solenoidal L (S nu t L z) := fun l => by
  have factor : ∑ i, ((kappa L l i : ℝ) : ℂ) * S nu t L z l i =
      (heat nu t L l : ℂ) * ∑ i, ((kappa L l i : ℝ) : ℂ) * z l i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [S, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [factor, solenoidal l, mul_zero]

/-- Under solenoidality of `a` the summand carries the output wave vector. -/
theorem norm_term_le_output {L : Lengths} {a : Coeff} (solenoidal : Solenoidal L a) (b : Coeff)
    (l m : Mode) : ‖term L a b l m‖ ≤ ‖kappa L l‖ * (‖a (l - m)‖ * ‖b m‖) := by
  rw [term, norm_smul, Complex.norm_I, one_mul, norm_smul, dot_output_frequency solenoidal,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_dot_le L l _) (norm_nonneg _)

/-- Output-frequency bound: `‖B a b l‖ ≤ |κ l| ∑_m ‖a (l - m)‖ ‖b m‖`. -/
theorem norm_B_le_output {L : Lengths} {a : Coeff} (solenoidal : Solenoidal L a) (b : Coeff)
    (l : Mode) (summable : Summable fun m => ‖a (l - m)‖ * ‖b m‖) :
    (Summable fun m => ‖term L a b l m‖) ∧
      ‖B L a b l‖ ≤ ‖kappa L l‖ * ∑' m, ‖a (l - m)‖ * ‖b m‖ := by
  have inner : Summable fun m => ‖term L a b l m‖ :=
    (summable.mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_term_le_output solenoidal b l)
  refine ⟨inner, ?_⟩
  calc ‖B L a b l‖ ≤ ∑' m, ‖term L a b l m‖ :=
        (norm_leray_le L l _).trans (norm_tsum_le_tsum_norm inner)
    _ ≤ ∑' m, ‖kappa L l‖ * (‖a (l - m)‖ * ‖b m‖) :=
        Summable.tsum_le_tsum (norm_term_le_output solenoidal b l) inner (summable.mul_left _)
    _ = _ := tsum_mul_left

/-- Weighted output-frequency bound, by submultiplicativity of the weight. -/
theorem weighted_B_le {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {a : Coeff}
    (solenoidal : Solenoidal L a) (b : Coeff) (l : Mode)
    (summable : Summable fun m => (weight ρ L (l - m) * ‖a (l - m)‖) * (weight ρ L m * ‖b m‖)) :
    weight ρ L l * ‖B L a b l‖ ≤
      ‖kappa L l‖ * ∑' m, (weight ρ L (l - m) * ‖a (l - m)‖) * (weight ρ L m * ‖b m‖) := by
  have weights : ∀ m, weight ρ L l ≤ weight ρ L (l - m) * weight ρ L m := fun m => by
    have := weight_add_le radius L (l - m) m
    rwa [sub_add_cancel] at this
  have plain : Summable fun m => ‖a (l - m)‖ * ‖b m‖ :=
    summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun m =>
      mul_le_mul (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight radius L _))
        (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight radius L _)) (norm_nonneg _)
        (term_nonneg ρ L a _)
  have inner := (norm_B_le_output solenoidal b l plain).1
  have term_le : ∀ m, weight ρ L l * ‖term L a b l m‖ ≤
      ‖kappa L l‖ * ((weight ρ L (l - m) * ‖a (l - m)‖) * (weight ρ L m * ‖b m‖)) := fun m => by
    calc weight ρ L l * ‖term L a b l m‖
        ≤ (weight ρ L (l - m) * weight ρ L m) * (‖kappa L l‖ * (‖a (l - m)‖ * ‖b m‖)) :=
          mul_le_mul (weights m) (norm_term_le_output solenoidal b l m) (norm_nonneg _)
            (mul_nonneg (weight_pos ρ L _).le (weight_pos ρ L _).le)
      _ = _ := by ring
  calc weight ρ L l * ‖B L a b l‖ ≤ weight ρ L l * ∑' m, ‖term L a b l m‖ :=
        mul_le_mul_of_nonneg_left ((norm_leray_le L l _).trans (norm_tsum_le_tsum_norm inner))
          (weight_pos ρ L l).le
    _ = ∑' m, weight ρ L l * ‖term L a b l m‖ := tsum_mul_left.symm
    _ ≤ ∑' m, ‖kappa L l‖ * ((weight ρ L (l - m) * ‖a (l - m)‖) * (weight ρ L m * ‖b m‖)) :=
        Summable.tsum_le_tsum term_le (inner.mul_left _) (summable.mul_left _)
    _ = _ := tsum_mul_left

/-- The sheared convolution of two weighted fields is summable with sum the norm product. -/
theorem convolution {ρ : ℝ} {L : Lengths} {x y : Coeff} (fx : InX ρ L x) (fy : InX ρ L y) :
    Summable (fun p : Mode × Mode =>
      (weight ρ L (p.1 - p.2) * ‖x (p.1 - p.2)‖) * (weight ρ L p.2 * ‖y p.2‖)) ∧
    ∑' p : Mode × Mode, (weight ρ L (p.1 - p.2) * ‖x (p.1 - p.2)‖) * (weight ρ L p.2 * ‖y p.2‖) =
      normRho ρ L x * normRho ρ L y := by
  set G : Mode × Mode → ℝ := fun p => (weight ρ L p.1 * ‖x p.1‖) * (weight ρ L p.2 * ‖y p.2‖)
  have G_summable : Summable G :=
    Summable.mul_of_nonneg fx fy (term_nonneg ρ L x) (term_nonneg ρ L y)
  have G_sum : ∑' p, G p = normRho ρ L x * normRho ρ L y :=
    (Summable.tsum_mul_tsum fx fy G_summable).symm
  exact ⟨shear.summable_iff.mpr G_summable, (shear.tsum_eq G).trans G_sum⟩

/-- Multiplier form of the heat-bilinear estimate: if `c l |κ l| ≤ K` then
`∑ w_l c_l ‖B a b l‖ ≤ K ‖a‖_ρ ‖b‖_ρ`. -/
theorem multiplier_bound {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {a b : Coeff}
    (solenoidal : Solenoidal L a) (fa : InX ρ L a) (fb : InX ρ L b) {c : Mode → ℝ} {K : ℝ}
    (nonneg : ∀ l, 0 ≤ c l) (bound : ∀ l, c l * ‖kappa L l‖ ≤ K) :
    (∀ l, Summable fun m => ‖term L a b l m‖) ∧
      Summable (fun l => weight ρ L l * (c l * ‖B L a b l‖)) ∧
      ∑' l, weight ρ L l * (c l * ‖B L a b l‖) ≤ K * (normRho ρ L a * normRho ρ L b) := by
  obtain ⟨F_summable, F_sum⟩ := convolution fa fb
  set F : Mode × Mode → ℝ := fun p =>
    (weight ρ L (p.1 - p.2) * ‖a (p.1 - p.2)‖) * (weight ρ L p.2 * ‖b p.2‖) with F_def
  have F_nonneg : ∀ p, 0 ≤ F p := fun p => mul_nonneg (term_nonneg ρ L a _) (term_nonneg ρ L b _)
  have inner : ∀ l, Summable fun m => ‖term L a b l m‖ := fun l =>
    ((F_summable.prod_factor l).mul_left ‖kappa L l‖).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun m => (norm_term_le_output solenoidal b l m).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight radius L _))
          (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight radius L _)) (norm_nonneg _)
          (term_nonneg ρ L a _)) (norm_nonneg _))
  have mode_le : ∀ l, weight ρ L l * (c l * ‖B L a b l‖) ≤ K * ∑' m, F (l, m) := fun l => by
    have weighted := weighted_B_le radius solenoidal b l (F_summable.prod_factor l)
    have sum_nonneg : 0 ≤ ∑' m, F (l, m) := tsum_nonneg fun m => F_nonneg _
    calc weight ρ L l * (c l * ‖B L a b l‖) = c l * (weight ρ L l * ‖B L a b l‖) := by ring
      _ ≤ c l * (‖kappa L l‖ * ∑' m, F (l, m)) := mul_le_mul_of_nonneg_left weighted (nonneg l)
      _ = (c l * ‖kappa L l‖) * ∑' m, F (l, m) := by ring
      _ ≤ K * ∑' m, F (l, m) := mul_le_mul_of_nonneg_right (bound l) sum_nonneg
  have nonneg_term : ∀ l, 0 ≤ weight ρ L l * (c l * ‖B L a b l‖) := fun l =>
    mul_nonneg (weight_pos ρ L l).le (mul_nonneg (nonneg l) (norm_nonneg _))
  have majorant : Summable fun l => K * ∑' m, F (l, m) := F_summable.prod.mul_left K
  have member := majorant.of_nonneg_of_le nonneg_term mode_le
  refine ⟨inner, member, ?_⟩
  calc ∑' l, weight ρ L l * (c l * ‖B L a b l‖) ≤ ∑' l, K * ∑' m, F (l, m) :=
        Summable.tsum_le_tsum mode_le member majorant
    _ = K * (normRho ρ L a * normRho ρ L b) := by
        rw [tsum_mul_left, ← F_summable.tsum_prod, F_sum]

/-- The heat-bilinear coefficient bound: `‖S(t) B(a, b)‖_ρ ≤ (2 e ν t)^(-1/2) ‖a‖_ρ ‖b‖_ρ`.
Only the undifferentiated norm of `b` enters. -/
theorem heat_bilinear {nu t ρ : ℝ} (viscous : 0 < nu) (time : 0 < t) (radius : 0 ≤ ρ)
    {L : Lengths} {a b : Coeff} (solenoidal : Solenoidal L a) (fa : InX ρ L a)
    (fb : InX ρ L b) :
    InX ρ L (S nu t L (B L a b)) ∧
      normRho ρ L (S nu t L (B L a b)) ≤
        (2 * Real.exp 1 * nu * t) ^ (-1/2 : ℝ) * normRho ρ L a * normRho ρ L b := by
  obtain ⟨-, member, sum⟩ := multiplier_bound radius solenoidal fa fb
    (c := heat nu t L) (K := (2 * Real.exp 1 * nu * t) ^ (-1/2 : ℝ))
    (fun l => (heat_pos nu t L l).le) fun l => by
      rw [mul_comm]
      exact smoothing viscous time _
  have rewrite : (fun l => weight ρ L l * ‖S nu t L (B L a b) l‖) =
      fun l => weight ρ L l * (heat nu t L l * ‖B L a b l‖) := funext fun l => by rw [norm_S]
  refine ⟨?_, ?_⟩
  · change Summable (fun l => weight ρ L l * ‖S nu t L (B L a b) l‖)
    rw [rewrite]
    exact member
  · change ∑' l, weight ρ L l * ‖S nu t L (B L a b) l‖ ≤ _
    rw [rewrite, mul_assoc]
    exact sum

theorem toSeq_ofSeq (ρ : ℝ) (L : Lengths) (y : Seq) :
    toSeq ρ L (ofSeq ρ L y) (inX_ofSeq ρ L y) = y :=
  lp.ext (scale_ofSeq ρ L y)

theorem normRho_ofSeq_sub (ρ : ℝ) (L : Lengths) (y y' : Seq) :
    normRho ρ L (ofSeq ρ L y - ofSeq ρ L y') = dist y y' := by
  rw [← dist_toSeq (inX_ofSeq ρ L y) (inX_ofSeq ρ L y'), toSeq_ofSeq, toSeq_ofSeq]

/-- A coefficient path on `[0, δ]`, continuous through the scaled representation in `Seq`. -/
def PathIn (ρ : ℝ) (L : Lengths) (δ : ℝ) (a : ℝ → Coeff) : Prop :=
  ∃ y : ℝ → Seq, ContinuousOn y (Icc 0 δ) ∧ ∀ s ∈ Icc 0 δ, a s = ofSeq ρ L (y s)

theorem PathIn.inX {ρ δ : ℝ} {L : Lengths} {a : ℝ → Coeff} (path : PathIn ρ L δ a) {s : ℝ}
    (hs : s ∈ Icc 0 δ) : InX ρ L (a s) := by
  obtain ⟨y, -, eq⟩ := path
  rw [eq s hs]
  exact inX_ofSeq ρ L (y s)

/-- Hypotheses on the two paths of the Duhamel term. -/
structure Admissible (ρ : ℝ) (L : Lengths) (δ A Bb : ℝ) (a b : ℝ → Coeff) : Prop where
  radius : 0 ≤ ρ
  path_a : PathIn ρ L δ a
  path_b : PathIn ρ L δ b
  solenoidal : ∀ s ∈ Icc 0 δ, Solenoidal L (a s)
  bound_a : ∀ s ∈ Icc 0 δ, normRho ρ L (a s) ≤ A
  bound_b : ∀ s ∈ Icc 0 δ, normRho ρ L (b s) ≤ Bb

theorem dot_sub (L : Lengths) (m : Mode) (v w : EuclideanSpace ℂ (Fin 3)) :
    dot L m (v - w) = dot L m v - dot L m w := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

theorem term_sub (L : Lengths) (a a' b b' : Coeff) (l m : Mode) :
    term L a b l m - term L a' b' l m = term L (a - a') b l m + term L a' (b - b') l m := by
  simp only [term, Pi.sub_apply, dot_sub, sub_smul, smul_sub]
  abel

theorem leray_sub (L : Lengths) (l : Mode) (v w : EuclideanSpace ℂ (Fin 3)) :
    leray L l (v - w) = leray L l v - leray L l w := by
  by_cases zero : l = 0
  · simp [leray, zero]
  · rw [leray_eq_starProjection L zero, leray_eq_starProjection L zero,
      leray_eq_starProjection L zero, map_sub]

theorem Solenoidal.sub {L : Lengths} {a a' : Coeff} (ha : Solenoidal L a)
    (ha' : Solenoidal L a') : Solenoidal L (a - a') := fun l => by
  simp only [Pi.sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, ha l, ha' l,
    sub_zero]

theorem shift_sum_le {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {x y : Coeff} (fx : InX ρ L x)
    (fy : InX ρ L y) (l : Mode) :
    (Summable fun m => ‖x (l - m)‖ * ‖y m‖) ∧
      ∑' m, ‖x (l - m)‖ * ‖y m‖ ≤ normRho ρ L x * normRho ρ L y := by
  have bound : ∀ m, ‖x (l - m)‖ * ‖y m‖ ≤ normRho ρ L x * (weight ρ L m * ‖y m‖) := fun m =>
    mul_le_mul (norm_le_normRho radius fx _)
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight radius L _)) (norm_nonneg _)
      (normRho_nonneg ρ L x)
  have summable : Summable fun m => ‖x (l - m)‖ * ‖y m‖ :=
    (fy.mul_left _).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) bound
  refine ⟨summable, ?_⟩
  calc ∑' m, ‖x (l - m)‖ * ‖y m‖ ≤ ∑' m, normRho ρ L x * (weight ρ L m * ‖y m‖) :=
        Summable.tsum_le_tsum bound summable (fy.mul_left _)
    _ = _ := tsum_mul_left

/-- Coefficientwise Lipschitz bound of `B` in both arguments. -/
theorem norm_B_sub_le {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {a a' b b' : Coeff}
    (sa : Solenoidal L a) (sa' : Solenoidal L a') (fa : InX ρ L a) (fa' : InX ρ L a')
    (fb : InX ρ L b) (fb' : InX ρ L b') (l : Mode) :
    ‖B L a b l - B L a' b' l‖ ≤ ‖kappa L l‖ *
      (normRho ρ L (a - a') * normRho ρ L b + normRho ρ L a' * normRho ρ L (b - b')) := by
  obtain ⟨s1, t1⟩ := shift_sum_le radius (fa.sub fa') fb l
  obtain ⟨s2, t2⟩ := shift_sum_le radius fa' (fb.sub fb') l
  have i1 := (norm_B_le_output (Solenoidal.sub sa sa') b l s1).1
  have i2 := (norm_B_le_output sa' (b - b') l s2).1
  have iab := (norm_B_le_output sa b l (shift_sum_le radius fa fb l).1).1
  have iab' := (norm_B_le_output sa' b' l (shift_sum_le radius fa' fb' l).1).1
  have split : B L a b l - B L a' b' l =
      leray L l (∑' m, (term L (a - a') b l m + term L a' (b - b') l m)) := by
    rw [B, B, ← leray_sub, convolve, convolve, ← Summable.tsum_sub iab.of_norm iab'.of_norm]
    congr 1
    exact tsum_congr fun m => term_sub L a a' b b' l m
  have pair : Summable fun m => ‖term L (a - a') b l m + term L a' (b - b') l m‖ :=
    (i1.add i2).of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => norm_add_le _ _
  rw [split]
  calc ‖leray L l (∑' m, (term L (a - a') b l m + term L a' (b - b') l m))‖
      ≤ ∑' m, ‖term L (a - a') b l m + term L a' (b - b') l m‖ :=
        (norm_leray_le L l _).trans (norm_tsum_le_tsum_norm pair)
    _ ≤ ∑' m, (‖kappa L l‖ * (‖(a - a') (l - m)‖ * ‖b m‖) +
          ‖kappa L l‖ * (‖a' (l - m)‖ * ‖(b - b') m‖)) :=
        Summable.tsum_le_tsum (fun m => (norm_add_le _ _).trans
          (add_le_add (norm_term_le_output (Solenoidal.sub sa sa') b l m)
            (norm_term_le_output sa' (b - b') l m))) pair ((s1.mul_left _).add (s2.mul_left _))
    _ = ‖kappa L l‖ * (∑' m, ‖(a - a') (l - m)‖ * ‖b m‖ +
          ∑' m, ‖a' (l - m)‖ * ‖(b - b') m‖) := by
        rw [Summable.tsum_add (s1.mul_left _) (s2.mul_left _), tsum_mul_left, tsum_mul_left,
          mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add t1 t2) (norm_nonneg _)

theorem Admissible.inX_a {ρ δ A Bb : ℝ} {L : Lengths} {a b : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) {s : ℝ} (hs : s ∈ Icc 0 δ) : InX ρ L (a s) :=
  adm.path_a.inX hs

theorem Admissible.inX_b {ρ δ A Bb : ℝ} {L : Lengths} {a b : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) {s : ℝ} (hs : s ∈ Icc 0 δ) : InX ρ L (b s) :=
  adm.path_b.inX hs

/-- Each output coefficient of `B (a s) (b s)` is continuous on `[0, δ]`. -/
theorem Admissible.continuousOn_B {ρ δ A Bb : ℝ} {L : Lengths} {a b : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) (l : Mode) :
    ContinuousOn (fun s => B L (a s) (b s) l) (Icc 0 δ) := by
  obtain ⟨ya, cya, ea⟩ := adm.path_a
  obtain ⟨yb, cyb, eb⟩ := adm.path_b
  intro s0 hs0
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have da := tendsto_iff_dist_tendsto_zero.mp (cya s0 hs0)
  have db := tendsto_iff_dist_tendsto_zero.mp (cyb s0 hs0)
  have limit : Tendsto (fun s => ‖kappa L l‖ *
      (dist (ya s) (ya s0) * Bb + A * dist (yb s) (yb s0))) (𝓝[Icc 0 δ] s0) (𝓝 0) := by
    simpa using ((da.mul_const Bb).add (db.const_mul A)).const_mul ‖kappa L l‖
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ limit
  filter_upwards [self_mem_nhdsWithin] with s hs
  have ka : normRho ρ L (a s - a s0) = dist (ya s) (ya s0) := by
    rw [ea s hs, ea s0 hs0, normRho_ofSeq_sub]
  have kb : normRho ρ L (b s - b s0) = dist (yb s) (yb s0) := by
    rw [eb s hs, eb s0 hs0, normRho_ofSeq_sub]
  rw [dist_eq_norm]
  refine (norm_B_sub_le adm.radius (adm.solenoidal s hs) (adm.solenoidal s0 hs0) (adm.inX_a hs)
    (adm.inX_a hs0) (adm.inX_b hs) (adm.inX_b hs0) l).trans ?_
  rw [ka, kb]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (adm.bound_b s hs) dist_nonneg)
    (mul_le_mul_of_nonneg_right (adm.bound_a s0 hs0) dist_nonneg)) (norm_nonneg _)

/-- Summed weighted bound for one time integral of a heat-damped coefficient: if
`c l s |κ l| ≤ K s` on `(α, β)`, the weighted sum of coefficient integrals is at most
`(∫ K) A B`. Finite partial sums commute with the integral; no interchange theorem is used. -/
theorem Admissible.piece_bound {ρ δ A Bb : ℝ} {L : Lengths} {a b : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ δ)
    {c : Mode → ℝ → ℝ} (cont : ∀ l, Continuous (c l)) (nonneg : ∀ l s, 0 ≤ c l s)
    {K : ℝ → ℝ} (Kint : IntervalIntegrable K volume α β)
    (bound : ∀ l, ∀ s ∈ Ioo α β, c l s * ‖kappa L l‖ ≤ K s) :
    (∀ l, IntervalIntegrable (fun s => (c l s : ℂ) • B L (a s) (b s) l) volume α β) ∧
      Summable (fun l => weight ρ L l * ‖∫ s in α..β, (c l s : ℂ) • B L (a s) (b s) l‖) ∧
      ∑' l, weight ρ L l * ‖∫ s in α..β, (c l s : ℂ) • B L (a s) (b s) l‖ ≤
        (∫ s in α..β, K s) * (A * Bb) := by
  have sub : Icc α β ⊆ Icc 0 δ := Icc_subset_Icc hα hβ
  have contB : ∀ l, ContinuousOn (fun s => B L (a s) (b s) l) (Icc α β) := fun l =>
    (adm.continuousOn_B l).mono sub
  have gint : ∀ l, IntervalIntegrable (fun s => (c l s : ℂ) • B L (a s) (b s) l) volume α β :=
    fun l => by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hαβ]
      exact (Complex.continuous_ofReal.comp (cont l)).continuousOn.smul (contB l)
  set f : Mode → ℝ → ℝ := fun l s => weight ρ L l * (c l s * ‖B L (a s) (b s) l‖) with f_def
  have f_nonneg : ∀ l s, 0 ≤ f l s := fun l s =>
    mul_nonneg (weight_pos ρ L l).le (mul_nonneg (nonneg l s) (norm_nonneg _))
  have fcont : ∀ l, ContinuousOn (f l) (Icc α β) := fun l =>
    continuousOn_const.mul ((cont l).continuousOn.mul (contB l).norm)
  have fint : ∀ l, IntervalIntegrable (f l) volume α β := fun l => by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hαβ]
    exact fcont l
  have norm_le : ∀ l, weight ρ L l * ‖∫ s in α..β, (c l s : ℂ) • B L (a s) (b s) l‖ ≤
      ∫ s in α..β, f l s := fun l => by
    have pointwise : (fun s => ‖(c l s : ℂ) • B L (a s) (b s) l‖) =
        fun s => c l s * ‖B L (a s) (b s) l‖ := funext fun s => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (nonneg l s)]
    have := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s => (c l s : ℂ) • B L (a s) (b s) l) hαβ
    rw [pointwise] at this
    rw [f_def, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left this (weight_pos ρ L l).le
  have A_nonneg : 0 ≤ A := (normRho_nonneg ρ L (a α)).trans (adm.bound_a α ⟨hα, hαβ.trans hβ⟩)
  have at_time : ∀ s ∈ Ioo α β, Summable (fun l => f l s) ∧ ∑' l, f l s ≤ K s * (A * Bb) := by
    intro s hs
    have hs' : s ∈ Icc 0 δ := sub (Ioo_subset_Icc_self hs)
    obtain ⟨-, member, sum⟩ := multiplier_bound adm.radius (adm.solenoidal s hs')
      (adm.inX_a hs') (adm.inX_b hs') (c := fun l => c l s) (K := K s) (fun l => nonneg l s)
      fun l => bound l s hs
    have K_nonneg : 0 ≤ K s :=
      (mul_nonneg (nonneg 0 s) (norm_nonneg _)).trans (bound 0 s hs)
    refine ⟨member, sum.trans (mul_le_mul_of_nonneg_left ?_ K_nonneg)⟩
    exact mul_le_mul (adm.bound_a s hs') (adm.bound_b s hs') (normRho_nonneg ρ L _) A_nonneg
  have finite : ∀ F : Finset Mode, ∑ l ∈ F, ∫ s in α..β, f l s ≤ (∫ s in α..β, K s) * (A * Bb) :=
    fun F => by
      rw [← intervalIntegral.integral_finsetSum fun l _ => fint l,
        ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on_of_le_Ioo hαβ
        (by
          apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hαβ]
          exact continuousOn_finsetSum F fun l _ => fcont l)
        (Kint.mul_const _) fun s hs => ?_
      obtain ⟨member, sum⟩ := at_time s hs
      exact (member.sum_le_tsum F fun l _ => f_nonneg l s).trans sum
  have integral_nonneg : 0 ≤ fun l => ∫ s in α..β, f l s := fun l =>
    intervalIntegral.integral_nonneg hαβ fun s _ => f_nonneg l s
  have summable := summable_of_sum_le integral_nonneg finite
  have total := Real.tsum_le_of_sum_le integral_nonneg finite
  have member : Summable (fun l => weight ρ L l *
      ‖∫ s in α..β, (c l s : ℂ) • B L (a s) (b s) l‖) :=
    summable.of_nonneg_of_le (fun l => mul_nonneg (weight_pos ρ L l).le (norm_nonneg _)) norm_le
  exact ⟨gint, member, (Summable.tsum_le_tsum norm_le member summable).trans total⟩

/-- Coefficientwise Duhamel bilinear term `∫_0^t S(t - s) B(a s, b s) ds`. -/
noncomputable def duhamel (nu : ℝ) (L : Lengths) (a b : ℝ → Coeff) (t : ℝ) : Coeff :=
  fun l => ∫ s in (0 : ℝ)..t, (heat nu (t - s) L l : ℂ) • B L (a s) (b s) l

/-- The constant `J_δ = √(2 δ / (e ν))`. -/
noncomputable def J (nu δ : ℝ) : ℝ := Real.sqrt (2 * δ / (Real.exp 1 * nu))

theorem heat_kernel_bound {nu T : ℝ} (viscous : 0 < nu) (L : Lengths) (l : Mode) {s : ℝ}
    (hs : s < T) :
    heat nu (T - s) L l * ‖kappa L l‖ ≤ (2 * Real.exp 1 * nu * (T - s)) ^ (-1/2 : ℝ) := by
  rw [mul_comm]
  exact smoothing viscous (sub_pos.mpr hs) _

/-- Integrability of the Duhamel integrand on `[0, t]`. -/
theorem Admissible.intervalIntegrable_duhamel {nu ρ δ A Bb : ℝ} {L : Lengths}
    {a b : ℝ → Coeff} (adm : Admissible ρ L δ A Bb a b) (viscous : 0 < nu) {t : ℝ}
    (ht : t ∈ Icc 0 δ) (l : Mode) :
    IntervalIntegrable (fun s => (heat nu (t - s) L l : ℂ) • B L (a s) (b s) l) volume 0 t :=
  (adm.piece_bound le_rfl ht.1 ht.2 (c := fun l s => heat nu (t - s) L l)
    (fun l => continuous_heat nu L l t) (fun l s => (heat_pos _ _ L l).le)
    (by simpa using intervalIntegrable_kernel viscous ht.1 t)
    fun l s hs => heat_kernel_bound viscous L l hs.2).1 l

/-- The Duhamel norm bound: `‖∫_0^t S(t - s) B(a, b) ds‖_ρ ≤ √(2 t / (e ν)) A B`. -/
theorem Admissible.duhamel_bound {nu ρ δ A Bb : ℝ} {L : Lengths} {a b : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) (viscous : 0 < nu) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    InX ρ L (duhamel nu L a b t) ∧
      normRho ρ L (duhamel nu L a b t) ≤ Real.sqrt (2 * t / (Real.exp 1 * nu)) * A * Bb := by
  obtain ⟨-, member, sum⟩ := adm.piece_bound le_rfl ht.1 ht.2
    (c := fun l s => heat nu (t - s) L l) (fun l => continuous_heat nu L l t)
    (fun l s => (heat_pos _ _ L l).le) (by simpa using intervalIntegrable_kernel viscous ht.1 t)
    fun l s hs => heat_kernel_bound viscous L l hs.2
  rw [integral_smoothing viscous ht.1, ← mul_assoc] at sum
  exact ⟨member, sum⟩

/-- At `t = δ` the Duhamel constant is `J_δ`. -/
theorem Admissible.duhamel_bound_J {nu ρ δ A Bb : ℝ} {L : Lengths} {a b : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) (viscous : 0 < nu) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    normRho ρ L (duhamel nu L a b t) ≤ J nu δ * A * Bb := by
  have A_nonneg : 0 ≤ A := (normRho_nonneg ρ L _).trans (adm.bound_a t ht)
  have B_nonneg : 0 ≤ Bb := (normRho_nonneg ρ L _).trans (adm.bound_b t ht)
  refine (adm.duhamel_bound viscous ht).2.trans ?_
  unfold J
  gcongr
  exact ht.2

theorem duhamel_meanZero (nu : ℝ) (L : Lengths) (a b : ℝ → Coeff) (t : ℝ) :
    MeanZero (duhamel nu L a b t) := by
  have zero : ∀ s, B L (a s) (b s) 0 = 0 := fun s => B_meanZero L (a s) (b s)
  simp only [MeanZero, duhamel, zero, smul_zero, intervalIntegral.integral_zero]

theorem Admissible.duhamel_solenoidal {nu ρ δ A Bb : ℝ} {L : Lengths} {a b : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) (viscous : 0 < nu) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    Solenoidal L (duhamel nu L a b t) := fun l => by
  change dot L l (duhamel nu L a b t l) = 0
  rw [dot_eq_inner, ← innerSL_apply_apply, duhamel,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ (adm.intervalIntegrable_duhamel viscous ht l)]
  have zero : ∀ s, innerSL ℂ (kappaC L l) ((heat nu (t - s) L l : ℂ) • B L (a s) (b s) l) = 0 :=
    fun s => by
      rw [innerSL_apply_apply, inner_smul_right, ← dot_eq_inner]
      rw [show dot L l (B L (a s) (b s) l) = 0 from B_solenoidal L (a s) (b s) l, mul_zero]
  simp only [zero, intervalIntegral.integral_zero]

theorem Admissible.duhamel_isReal {nu ρ δ A Bb : ℝ} {L : Lengths} {a b : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) (viscous : 0 < nu)
    (real_a : ∀ s ∈ Icc 0 δ, IsReal (a s)) (real_b : ∀ s ∈ Icc 0 δ, IsReal (b s)) {t : ℝ}
    (ht : t ∈ Icc 0 δ) : IsReal (duhamel nu L a b t) := fun l i => by
  have coordinate : ∀ l, duhamel nu L a b t l i =
      ∫ s in (0 : ℝ)..t, ((heat nu (t - s) L l : ℂ) • B L (a s) (b s) l) i := fun l => by
    have := (EuclideanSpace.proj (𝕜 := ℂ) i).intervalIntegral_comp_comm
      (adm.intervalIntegrable_duhamel viscous ht l)
    simpa [duhamel] using this.symm
  rw [coordinate, coordinate, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  have hs' : s ∈ Icc 0 δ := ⟨hs.1, hs.2.trans ht.2⟩
  have inner := (multiplier_bound adm.radius (adm.solenoidal s hs') (adm.inX_a hs')
    (adm.inX_b hs') (c := fun _ => 0) (K := 0) (fun _ => le_rfl) fun _ => by simp).1
  have real := B_isReal (real_a s hs') (real_b s hs') inner l i
  simp only [PiLp.smul_apply, smul_eq_mul, heat_neg, real, map_mul, Complex.conj_ofReal]

/-- Heat difference against the output wave vector: for `τ > 0`, `h ≥ 0`,
`(S(τ) - S(τ + h)) |κ| ≤ ν h (2 e ν τ / 3)^(-3/2)` coefficientwise, through
`1 - e^(-x) ≤ x` and the smoothing bound at time `τ / 3`. -/
theorem heat_diff_bound {nu : ℝ} (viscous : 0 < nu) (L : Lengths) (l : Mode) {h τ : ℝ}
    (hh : 0 ≤ h) (hτ : 0 < τ) :
    (heat nu τ L l - heat nu (τ + h) L l) * ‖kappa L l‖ ≤
      nu * h * ((2 * Real.exp 1 * nu * (τ / 3)) ^ (-1/2 : ℝ)) ^ 3 := by
  set k := ‖kappa L l‖
  have k_nonneg : 0 ≤ k := norm_nonneg _
  have product : heat nu τ L l - heat nu (τ + h) L l = heat nu τ L l * (1 - heat nu h L l) := by
    rw [← heat_add]
    ring
  have third : heat nu τ L l = heat nu (τ / 3) L l ^ 3 := by
    rw [heat, heat, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have small := smoothing viscous (by positivity : 0 < τ / 3) k
  have cubed := pow_le_pow_left₀ (mul_nonneg k_nonneg (heat_pos nu (τ / 3) L l).le) small 3
  rw [product]
  calc heat nu τ L l * (1 - heat nu h L l) * k
      ≤ heat nu τ L l * (nu * k ^ 2 * h) * k := by
        gcongr
        · exact (heat_pos nu τ L l).le
        · exact one_sub_heat_le nu h L l
    _ = nu * h * (k * heat nu (τ / 3) L l) ^ 3 := by rw [third]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cubed (by positivity)

theorem weighted_three_le {w : ℝ} (hw : 0 ≤ w) (P Q R : EuclideanSpace ℂ (Fin 3)) :
    w * ‖P - (Q + R)‖ ≤ w * ‖P‖ + w * ‖Q‖ + w * ‖R‖ := by
  have := norm_sub_le P (Q + R)
  have := norm_add_le Q R
  nlinarith

/-- Modulus of continuity of the Duhamel path, to be multiplied by `A B`. -/
noncomputable def modulus (nu h : ℝ) : ℝ :=
  2 * Real.sqrt (2 * h / (Real.exp 1 * nu)) +
    2 * nu * (2 * Real.exp 1 * nu / 3) ^ (-3/2 : ℝ) * Real.sqrt h

theorem modulus_nonneg {nu : ℝ} (viscous : 0 < nu) (h : ℝ) : 0 ≤ modulus nu h := by
  unfold modulus
  have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1 * nu / 3) (-3/2 : ℝ)
  positivity

/-- The short-time split: for `0 ≤ t' ≤ t ≤ δ`,
`‖D(t) - D(t')‖_ρ ≤ (2 √(2 h / (e ν)) + 2 ν (2 e ν / 3)^(-3/2) √h) A B` with `h = t - t'`. -/
theorem Admissible.duhamel_modulus {nu ρ δ A Bb : ℝ} {L : Lengths} {a b : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) (viscous : 0 < nu) {t' t : ℝ} (ht' : t' ∈ Icc 0 δ)
    (ht : t ∈ Icc 0 δ) (order : t' ≤ t) :
    normRho ρ L (duhamel nu L a b t - duhamel nu L a b t') ≤ modulus nu (t - t') * (A * Bb) := by
  have A_nonneg : 0 ≤ A := (normRho_nonneg ρ L _).trans (adm.bound_a t ht)
  have B_nonneg : 0 ≤ Bb := (normRho_nonneg ρ L _).trans (adm.bound_b t ht)
  have AB : 0 ≤ A * Bb := mul_nonneg A_nonneg B_nonneg
  rcases order.eq_or_lt with same | strict
  · rw [same, sub_self]
    have : normRho ρ L (0 : Coeff) = 0 := by simp [normRho]
    rw [this]
    exact mul_nonneg (modulus_nonneg viscous _) AB
  set h := t - t' with h_def
  have hh : 0 < h := sub_pos.mpr strict
  set gP : Mode → ℝ → EuclideanSpace ℂ (Fin 3) :=
    fun l s => (heat nu (t - s) L l : ℂ) • B L (a s) (b s) l with gP_def
  set cQ : Mode → ℝ → ℝ := fun l s => heat nu (t' - s) L l - heat nu (t - s) L l with cQ_def
  have cQ_cont : ∀ l, Continuous (cQ l) := fun l =>
    (continuous_heat nu L l t').sub (continuous_heat nu L l t)
  have cQ_nonneg : ∀ l s, 0 ≤ cQ l s := fun l s =>
    sub_nonneg.mpr (heat_anti viscous.le (by linarith) L l)
  have whole := fun l => adm.intervalIntegrable_duhamel viscous ht l
  have earlier := fun l => adm.intervalIntegrable_duhamel viscous ht' l
  have decompose : ∀ l, (duhamel nu L a b t - duhamel nu L a b t') l =
      (∫ s in t'..t, gP l s) - ∫ s in (0 : ℝ)..t', (cQ l s : ℂ) • B L (a s) (b s) l := fun l => by
    have left : IntervalIntegrable (gP l) volume 0 t' := (whole l).mono_set (by
      rw [uIcc_of_le ht'.1, uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl order)
    have right : IntervalIntegrable (gP l) volume t' t := (whole l).mono_set (by
      rw [uIcc_of_le order, uIcc_of_le ht.1]
      exact Icc_subset_Icc ht'.1 le_rfl)
    have diff : (∫ s in (0 : ℝ)..t', gP l s) -
        (∫ s in (0 : ℝ)..t', (heat nu (t' - s) L l : ℂ) • B L (a s) (b s) l) =
          -∫ s in (0 : ℝ)..t', (cQ l s : ℂ) • B L (a s) (b s) l := by
      rw [← intervalIntegral.integral_sub left (earlier l), ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [gP_def, cQ_def, Complex.ofReal_sub, sub_smul, neg_sub]
    change (∫ s in (0 : ℝ)..t, gP l s) -
      (∫ s in (0 : ℝ)..t', (heat nu (t' - s) L l : ℂ) • B L (a s) (b s) l) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals left right, add_sub_right_comm, diff,
      neg_add_eq_sub]
  have member : Summable fun l => weight ρ L l * ‖(duhamel nu L a b t - duhamel nu L a b t') l‖ :=
    InX.sub (adm.duhamel_bound viscous ht).1 (adm.duhamel_bound viscous ht').1
  have start : t - h = t' := by rw [h_def]; ring
  have kernel_t := intervalIntegrable_kernel viscous hh.le t
  rw [start] at kernel_t
  obtain ⟨-, sP, tP⟩ := adm.piece_bound ht'.1 order ht.2 (c := fun l s => heat nu (t - s) L l)
    (fun l => continuous_heat nu L l t) (fun l s => (heat_pos _ _ L l).le) kernel_t
    fun l s hs => heat_kernel_bound viscous L l hs.2
  have iP : ∫ s in t'..t, (2 * Real.exp 1 * nu * (t - s)) ^ (-1/2 : ℝ) =
      Real.sqrt (2 * h / (Real.exp 1 * nu)) := by
    rw [← start]
    exact integral_kernel viscous hh.le t
  rw [iP] at tP
  have cQ_kernel : ∀ l s, s < t' →
      cQ l s * ‖kappa L l‖ ≤ (2 * Real.exp 1 * nu * (t' - s)) ^ (-1/2 : ℝ) := fun l s hs =>
    (mul_le_mul_of_nonneg_right (sub_le_self _ (heat_pos _ _ L l).le) (norm_nonneg _)).trans
      (heat_kernel_bound viscous L l hs)
  set c := 2 * Real.exp 1 * nu / 3 with c_def
  have extra : 0 ≤ 2 * nu * c ^ (-3/2 : ℝ) * Real.sqrt h * (A * Bb) := by
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ c) (-3/2 : ℝ)
    positivity
  by_cases small : t' ≤ h
  · obtain ⟨-, sQ, tQ⟩ := adm.piece_bound le_rfl ht'.1 ht'.2 (c := cQ) cQ_cont cQ_nonneg
      (by simpa using intervalIntegrable_kernel viscous ht'.1 t') fun l s hs => cQ_kernel l s hs.2
    rw [integral_smoothing viscous ht'.1] at tQ
    have shorter : Real.sqrt (2 * t' / (Real.exp 1 * nu)) ≤ Real.sqrt (2 * h / (Real.exp 1 * nu)) :=
      Real.sqrt_le_sqrt (by gcongr)
    calc normRho ρ L (duhamel nu L a b t - duhamel nu L a b t')
        ≤ ∑' l, (weight ρ L l * ‖∫ s in t'..t, gP l s‖ +
            weight ρ L l * ‖∫ s in (0 : ℝ)..t', (cQ l s : ℂ) • B L (a s) (b s) l‖) :=
          Summable.tsum_le_tsum (fun l => by
            rw [decompose l, ← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos ρ L l).le)
            member (sP.add sQ)
      _ = (∑' l, weight ρ L l * ‖∫ s in t'..t, gP l s‖) +
            ∑' l, weight ρ L l * ‖∫ s in (0 : ℝ)..t', (cQ l s : ℂ) • B L (a s) (b s) l‖ :=
          Summable.tsum_add sP sQ
      _ ≤ Real.sqrt (2 * h / (Real.exp 1 * nu)) * (A * Bb) +
            Real.sqrt (2 * t' / (Real.exp 1 * nu)) * (A * Bb) := add_le_add tP tQ
      _ ≤ Real.sqrt (2 * h / (Real.exp 1 * nu)) * (A * Bb) +
            Real.sqrt (2 * h / (Real.exp 1 * nu)) * (A * Bb) +
            2 * nu * c ^ (-3/2 : ℝ) * Real.sqrt h * (A * Bb) := by
          nlinarith [mul_le_mul_of_nonneg_right shorter AB]
      _ = modulus nu h * (A * Bb) := by unfold modulus; ring
  · have before : h ≤ t' := (not_le.mp small).le
    set p := t' - h with p_def
    have hp : 0 ≤ p := sub_nonneg.mpr before
    have hpt : p ≤ t' := sub_le_self _ hh.le
    obtain ⟨iQ1, sQ1, tQ1⟩ := adm.piece_bound le_rfl hp (hpt.trans ht'.2) (c := cQ) cQ_cont
      cQ_nonneg (K := fun s => nu * h * cube nu t' s)
      ((intervalIntegrable_cube viscous hh before).const_mul (nu * h)) fun l s hs => by
        have split : t - s = (t' - s) + h := by rw [h_def]; ring
        simp only [cQ_def, split]
        exact heat_diff_bound viscous L l hh.le (by linarith [hs.2])
    obtain ⟨iQ2, sQ2, tQ2⟩ := adm.piece_bound hp hpt ht'.2 (c := cQ) cQ_cont cQ_nonneg
      (intervalIntegrable_kernel viscous hh.le t') fun l s hs => cQ_kernel l s hs.2
    rw [integral_kernel viscous hh.le t'] at tQ2
    rw [intervalIntegral.integral_const_mul] at tQ1
    have cube_part : nu * h * ∫ s in (0 : ℝ)..p, cube nu t' s ≤
        2 * nu * c ^ (-3/2 : ℝ) * Real.sqrt h := by
      calc nu * h * ∫ s in (0 : ℝ)..p, cube nu t' s
          ≤ nu * h * (2 * c ^ (-3/2 : ℝ) / Real.sqrt h) :=
            mul_le_mul_of_nonneg_left (integral_cube_le viscous hh before) (by positivity)
        _ = 2 * nu * c ^ (-3/2 : ℝ) * (h / Real.sqrt h) := by ring
        _ = _ := by rw [Real.div_sqrt]
    have splitQ : ∀ l, ∫ s in (0 : ℝ)..t', (cQ l s : ℂ) • B L (a s) (b s) l =
        (∫ s in (0 : ℝ)..p, (cQ l s : ℂ) • B L (a s) (b s) l) +
          ∫ s in p..t', (cQ l s : ℂ) • B L (a s) (b s) l := fun l =>
      (intervalIntegral.integral_add_adjacent_intervals (iQ1 l) (iQ2 l)).symm
    calc normRho ρ L (duhamel nu L a b t - duhamel nu L a b t')
        ≤ ∑' l, (weight ρ L l * ‖∫ s in t'..t, gP l s‖ +
            weight ρ L l * ‖∫ s in (0 : ℝ)..p, (cQ l s : ℂ) • B L (a s) (b s) l‖ +
            weight ρ L l * ‖∫ s in p..t', (cQ l s : ℂ) • B L (a s) (b s) l‖) :=
          Summable.tsum_le_tsum (fun l => by
            rw [decompose l, splitQ l]
            exact weighted_three_le (weight_pos ρ L l).le _ _ _)
            member ((sP.add sQ1).add sQ2)
      _ = (∑' l, weight ρ L l * ‖∫ s in t'..t, gP l s‖) +
            (∑' l, weight ρ L l * ‖∫ s in (0 : ℝ)..p, (cQ l s : ℂ) • B L (a s) (b s) l‖) +
            ∑' l, weight ρ L l * ‖∫ s in p..t', (cQ l s : ℂ) • B L (a s) (b s) l‖ := by
          rw [Summable.tsum_add (sP.add sQ1) sQ2, Summable.tsum_add sP sQ1]
      _ ≤ Real.sqrt (2 * h / (Real.exp 1 * nu)) * (A * Bb) +
            (nu * h * ∫ s in (0 : ℝ)..p, cube nu t' s) * (A * Bb) +
            Real.sqrt (2 * h / (Real.exp 1 * nu)) * (A * Bb) := add_le_add (add_le_add tP tQ1) tQ2
      _ ≤ Real.sqrt (2 * h / (Real.exp 1 * nu)) * (A * Bb) +
            (2 * nu * c ^ (-3/2 : ℝ) * Real.sqrt h) * (A * Bb) +
            Real.sqrt (2 * h / (Real.exp 1 * nu)) * (A * Bb) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right cube_part AB)) le_rfl
      _ = modulus nu h * (A * Bb) := by unfold modulus; ring

theorem continuous_modulus (nu t0 : ℝ) : Continuous fun t => modulus nu |t - t0| := by
  unfold modulus
  fun_prop

/-- The Duhamel term is again a path: `t ↦ D(t)` is continuous `[0, δ] → Seq` through the
scaled representation, with the modulus `modulus nu |t - t'| A B`. -/
theorem Admissible.duhamel_path {nu ρ δ A Bb : ℝ} {L : Lengths} {a b : ℝ → Coeff}
    (adm : Admissible ρ L δ A Bb a b) (viscous : 0 < nu) : PathIn ρ L δ (duhamel nu L a b) := by
  classical
  let y : ℝ → Seq := fun t =>
    if member : InX ρ L (duhamel nu L a b t) then toSeq ρ L _ member else 0
  have y_eq : ∀ t (ht : t ∈ Icc 0 δ),
      y t = toSeq ρ L (duhamel nu L a b t) (adm.duhamel_bound viscous ht).1 := fun t ht =>
    dif_pos (adm.duhamel_bound viscous ht).1
  have close : ∀ t ∈ Icc 0 δ, ∀ t0 ∈ Icc 0 δ,
      dist (y t) (y t0) ≤ modulus nu |t - t0| * (A * Bb) := by
    intro t ht t0 ht0
    rw [y_eq t ht, y_eq t0 ht0]
    rcases le_total t0 t with order | order
    · rw [dist_toSeq, abs_of_nonneg (sub_nonneg.mpr order)]
      exact adm.duhamel_modulus viscous ht0 ht order
    · rw [dist_comm, dist_toSeq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr order)]
      exact adm.duhamel_modulus viscous ht ht0 order
  refine ⟨y, fun t0 ht0 => ?_, fun t ht => by rw [y_eq t ht, ofSeq_scale]⟩
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have limit : Tendsto (fun t => modulus nu |t - t0| * (A * Bb)) (𝓝[Icc 0 δ] t0) (𝓝 0) := by
    have := ((continuous_modulus nu t0).tendsto t0).mul_const (A * Bb)
    simp only [sub_self, abs_zero] at this
    have zero : modulus nu 0 = 0 := by simp [modulus]
    rw [zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ limit
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact close t ht t0 ht0

theorem J_fixture : J (1/20) (1/500) = Real.sqrt (2 / (25 * Real.exp 1)) := by
  unfold J
  congr 1
  field_simp
  ring

/-- The fixture's `J_δ = √(2 / (25 e)) ≈ 0.17155` is below `1/5`. -/
theorem J_fixture_lt_one_fifth : Real.sqrt (2 / (25 * Real.exp 1)) < 1/5 := by
  have e : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
  nlinarith

end Navier.Stokes3Analytic.Mild

/-- info: 'Navier.Stokes3Analytic.Mild.smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.smoothing

/-- info: 'Navier.Stokes3Analytic.Mild.integral_smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.integral_smoothing

/-- info: 'Navier.Stokes3Analytic.Mild.normRho_S_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.normRho_S_le

/-- info: 'Navier.Stokes3Analytic.Mild.norm_B_le_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.norm_B_le_output

/-- info: 'Navier.Stokes3Analytic.Mild.weighted_B_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.weighted_B_le

/-- info: 'Navier.Stokes3Analytic.Mild.multiplier_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.multiplier_bound

/-- info: 'Navier.Stokes3Analytic.Mild.heat_bilinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.heat_bilinear

/-- info: 'Navier.Stokes3Analytic.Mild.norm_B_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.norm_B_sub_le

/-- info: 'Navier.Stokes3Analytic.Mild.Admissible.intervalIntegrable_duhamel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.Admissible.intervalIntegrable_duhamel

/-- info: 'Navier.Stokes3Analytic.Mild.Admissible.duhamel_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.Admissible.duhamel_bound

/-- info: 'Navier.Stokes3Analytic.Mild.Admissible.duhamel_bound_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.Admissible.duhamel_bound_J

/-- info: 'Navier.Stokes3Analytic.Mild.duhamel_meanZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.duhamel_meanZero

/-- info: 'Navier.Stokes3Analytic.Mild.Admissible.duhamel_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.Admissible.duhamel_solenoidal

/-- info: 'Navier.Stokes3Analytic.Mild.Admissible.duhamel_isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.Admissible.duhamel_isReal

/-- info: 'Navier.Stokes3Analytic.Mild.Admissible.duhamel_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.Admissible.duhamel_modulus

/-- info: 'Navier.Stokes3Analytic.Mild.Admissible.duhamel_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.Admissible.duhamel_path

/-- info: 'Navier.Stokes3Analytic.Mild.J_fixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.J_fixture

/-- info: 'Navier.Stokes3Analytic.Mild.J_fixture_lt_one_fifth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Mild.J_fixture_lt_one_fifth
