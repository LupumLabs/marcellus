import Navier.Stokes3Analytic.Local
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Integrated regularity of the Picard sequence.

The first weighted moment `H` is integrated in time in `ℝ≥0∞`, where no summability is
assumed. The heat action gains one derivative at the integrable rate `(2 e ν r)^(-1/2)`, so
`∫_0^δ H(S r y) ≤ J_δ ‖y‖_ρ`; the Duhamel term gains it after Tonelli on the triangle
`0 < s < r ≤ δ`. Along the Picard iterates of the mild map this yields
`L (n + 1) ≤ J_δ (A + M L n)` with `A = K0 + δ G`, hence `L n ≤ 2 J_δ A` when `2 M J_δ ≤ 1`, and
Fatou's lemma passes the bound to the fixed point. -/

namespace Navier.Stokes3Analytic.Regularity

open Set MeasureTheory Filter Topology Bilinear Mild Local
open scoped ENNReal

/-! ### Weighted sums in `ℝ≥0∞` -/

/-- Weighted norm in `ℝ≥0∞`. -/
noncomputable def mass (ρ : ℝ) (L : Lengths) (z : Coeff) : ℝ≥0∞ :=
  ∑' l, ENNReal.ofReal (weight ρ L l * ‖z l‖)

/-- First weighted moment `H` in `ℝ≥0∞`. -/
noncomputable def moment (ρ : ℝ) (L : Lengths) (z : Coeff) : ℝ≥0∞ :=
  ∑' l, ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ * ‖z l‖)

theorem moment_term_nonneg (ρ : ℝ) (L : Lengths) (z : Coeff) (l : Mode) :
    0 ≤ weight ρ L l * ‖kappa L l‖ * ‖z l‖ :=
  mul_nonneg (mul_nonneg (weight_pos ρ L l).le (norm_nonneg _)) (norm_nonneg _)

theorem mass_eq {ρ : ℝ} {L : Lengths} {z : Coeff} (finite : InX ρ L z) :
    mass ρ L z = ENNReal.ofReal (normRho ρ L z) :=
  (ENNReal.ofReal_tsum_of_nonneg (term_nonneg ρ L z) finite).symm

theorem moment_eq {ρ : ℝ} {L : Lengths} {z : Coeff} (finite : InH ρ L z) :
    moment ρ L z = ENNReal.ofReal (H ρ L z) :=
  (ENNReal.ofReal_tsum_of_nonneg (moment_term_nonneg ρ L z) finite).symm

theorem moment_eq_top {ρ : ℝ} {L : Lengths} {z : Coeff} (infinite : ¬InH ρ L z) :
    moment ρ L z = ∞ := by
  by_contra finite
  exact infinite ((ENNReal.summable_toReal finite).congr fun l =>
    ENNReal.toReal_ofReal (moment_term_nonneg ρ L z l))

/-- The bilinear estimate in `ℝ≥0∞`: `‖B a b‖_ρ ≤ ‖a‖_ρ H(b)` with no moment hypothesis on
`b`. -/
theorem mass_B_le {ρ : ℝ} (radius : 0 ≤ ρ) {L : Lengths} {a b : Coeff} (finite : InX ρ L a) :
    mass ρ L (B L a b) ≤ mass ρ L a * moment ρ L b := by
  by_cases hb : InH ρ L b
  · obtain ⟨-, member, bound⟩ := bilinear_estimate radius finite hb
    rw [mass_eq member, mass_eq finite, moment_eq hb, ← ENNReal.ofReal_mul (normRho_nonneg ρ L a)]
    exact ENNReal.ofReal_le_ofReal bound
  · rw [moment_eq_top hb]
    by_cases zero : normRho ρ L a = 0
    · obtain rfl : a = 0 := (normRho_eq_zero_iff finite).mp zero
      simp [mass, B_zero_left]
    · rw [mass_eq finite, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
        (lt_of_le_of_ne (normRho_nonneg ρ L a) (Ne.symm zero))).ne']
      exact le_top

theorem measurable_moment {ρ : ℝ} {L : Lengths} {c : ℝ → Coeff}
    (cont : ∀ l, Continuous fun s => c s l) : Measurable fun s => moment ρ L (c s) :=
  Measurable.tsum fun l =>
    ENNReal.measurable_ofReal.comp (continuous_const.mul (cont l).norm).measurable

theorem moment_add_sub_le (ρ : ℝ) (L : Lengths) (a b c : Coeff) :
    moment ρ L (a + b - c) ≤ moment ρ L a + moment ρ L b + moment ρ L c := by
  unfold moment
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun l => ?_
  rw [← ENNReal.ofReal_add (moment_term_nonneg ρ L a l) (moment_term_nonneg ρ L b l),
    ← ENNReal.ofReal_add (add_nonneg (moment_term_nonneg ρ L a l) (moment_term_nonneg ρ L b l))
      (moment_term_nonneg ρ L c l)]
  refine ENNReal.ofReal_le_ofReal ?_
  have wk := mul_nonneg (weight_pos ρ L l).le (norm_nonneg (kappa L l))
  have h1 := norm_sub_le (a l + b l) (c l)
  have h2 := norm_add_le (a l) (b l)
  simp only [Pi.add_apply, Pi.sub_apply]
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 le_rfl)) wk]

/-! ### Integrated heat smoothing -/

/-- Per-mode kernel bound: `∫_a^b |κ| e^(-ν |κ|² (r - a)) dr ≤ J_(b - a)`. -/
theorem lintegral_kernel_le {nu : ℝ} (viscous : 0 < nu) (L : Lengths) (l : Mode) {a b : ℝ}
    (order : a ≤ b) :
    ∫⁻ r in Ioc a b, ENNReal.ofReal (‖kappa L l‖ * heat nu (r - a) L l) ≤
      ENNReal.ofReal (J nu (b - a)) := by
  have integrable : IntegrableOn (fun r => (2 * Real.exp 1 * nu * (r - a)) ^ (-1/2 : ℝ))
      (Ioc a b) := by
    have := (intervalIntegrable_kernel_zero viscous (sub_nonneg.mpr order)).comp_sub_right a
    simp only [zero_add, sub_add_cancel] at this
    exact this.1
  calc ∫⁻ r in Ioc a b, ENNReal.ofReal (‖kappa L l‖ * heat nu (r - a) L l)
      ≤ ∫⁻ r in Ioc a b, ENNReal.ofReal ((2 * Real.exp 1 * nu * (r - a)) ^ (-1/2 : ℝ)) :=
        setLIntegral_mono' measurableSet_Ioc fun r hr =>
          ENNReal.ofReal_le_ofReal (smoothing viscous (sub_pos.mpr hr.1) _)
    _ = ENNReal.ofReal (∫ r in a..b, (2 * Real.exp 1 * nu * (r - a)) ^ (-1/2 : ℝ)) := by
        rw [intervalIntegral.integral_of_le order]
        exact (ofReal_integral_eq_lintegral_ofReal integrable
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr =>
            Real.rpow_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr.1.le)) _))).symm
    _ = ENNReal.ofReal (J nu (b - a)) := by
        rw [intervalIntegral.integral_comp_sub_right
          (fun u => (2 * Real.exp 1 * nu * u) ^ (-1/2 : ℝ)) a, sub_self,
          integral_kernel_zero viscous (sub_nonneg.mpr order)]
        rfl

/-- Integrated heat smoothing in `ℝ≥0∞`: `∫_0^δ H(S r y) dr ≤ J_δ ‖y‖_ρ`. -/
theorem integral_H_heat {nu ρ δ : ℝ} (viscous : 0 < nu) (length : 0 ≤ δ) {L : Lengths}
    {y : Coeff} (finite : InX ρ L y) :
    ∫⁻ r in Ioc 0 δ, moment ρ L (S nu r L y) ≤ ENNReal.ofReal (J nu δ * normRho ρ L y) := by
  have term : ∀ r l, ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ * ‖S nu r L y l‖) =
      ENNReal.ofReal (weight ρ L l * ‖y l‖) *
        ENNReal.ofReal (‖kappa L l‖ * heat nu (r - 0) L l) := by
    intro r l
    rw [← ENNReal.ofReal_mul (term_nonneg ρ L y l), norm_S, sub_zero]
    congr 1
    ring
  have meas : ∀ l, Measurable fun r => ENNReal.ofReal (‖kappa L l‖ * heat nu (r - 0) L l) :=
    fun l => ENNReal.measurable_ofReal.comp (continuous_const.mul
      ((continuous_heat_time nu L l).comp (continuous_id.sub continuous_const))).measurable
  simp only [moment, term]
  rw [lintegral_tsum fun l => ((meas l).const_mul _).aemeasurable]
  calc ∑' l, ∫⁻ r in Ioc 0 δ, ENNReal.ofReal (weight ρ L l * ‖y l‖) *
        ENNReal.ofReal (‖kappa L l‖ * heat nu (r - 0) L l)
      = ∑' l, ENNReal.ofReal (weight ρ L l * ‖y l‖) *
          ∫⁻ r in Ioc 0 δ, ENNReal.ofReal (‖kappa L l‖ * heat nu (r - 0) L l) :=
        tsum_congr fun l => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∑' l, ENNReal.ofReal (weight ρ L l * ‖y l‖) * ENNReal.ofReal (J nu (δ - 0)) :=
        ENNReal.tsum_le_tsum fun l => mul_le_mul_right (lintegral_kernel_le viscous L l length) _
    _ = _ := by
        rw [ENNReal.tsum_mul_right, sub_zero, ← mass, mass_eq finite,
          ← ENNReal.ofReal_mul (normRho_nonneg ρ L y), mul_comm]

/-- Real form: `H(S r y)` is finite for `r > 0`, interval integrable on `[0, δ]`, and
`∫_0^δ H(S r y) dr ≤ J_δ ‖y‖_ρ`. -/
theorem integral_H_heat_real {nu ρ δ : ℝ} (viscous : 0 < nu) (length : 0 ≤ δ) {L : Lengths}
    {y : Coeff} (finite : InX ρ L y) :
    (∀ r, 0 < r → InH ρ L (S nu r L y)) ∧
      IntervalIntegrable (fun r => H ρ L (S nu r L y)) volume 0 δ ∧
      ∫ r in (0 : ℝ)..δ, H ρ L (S nu r L y) ≤ J nu δ * normRho ρ L y := by
  have summable : ∀ r, 0 < r → InH ρ L (S nu r L y) := fun r hr => by
    refine (finite.mul_left ((2 * Real.exp 1 * nu * r) ^ (-1/2 : ℝ))).of_nonneg_of_le
      (moment_term_nonneg ρ L _) fun l => ?_
    rw [norm_S]
    calc weight ρ L l * ‖kappa L l‖ * (heat nu r L l * ‖y l‖)
        = (‖kappa L l‖ * heat nu r L l) * (weight ρ L l * ‖y l‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (smoothing viscous hr _) (term_nonneg ρ L y l)
  have meas : Measurable fun r => moment ρ L (S nu r L y) := measurable_moment fun l =>
    (Complex.continuous_ofReal.comp (continuous_heat_time nu L l)).smul continuous_const
  have bound := integral_H_heat viscous length finite
  have eq : EqOn (fun r => (moment ρ L (S nu r L y)).toReal) (fun r => H ρ L (S nu r L y))
      (Ioc 0 δ) := fun r hr => by
    simp only
    rw [moment_eq (summable r hr.1)]
    exact ENNReal.toReal_ofReal (tsum_nonneg (moment_term_nonneg ρ L _))
  have integrable : IntegrableOn (fun r => H ρ L (S nu r L y)) (Ioc 0 δ) :=
    IntegrableOn.congr_fun (integrable_toReal_of_lintegral_ne_top meas.aemeasurable
      (bound.trans_lt ENNReal.ofReal_lt_top).ne) eq measurableSet_Ioc
  refine ⟨summable, (intervalIntegrable_iff_integrableOn_Ioc_of_le length).mpr integrable, ?_⟩
  rw [intervalIntegral.integral_of_le length, ← setIntegral_congr_fun measurableSet_Ioc eq,
    integral_toReal meas.aemeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun r hr => by
        rw [moment_eq (summable r hr.1)]
        exact ENNReal.ofReal_lt_top))]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (Real.sqrt_nonneg _) (normRho_nonneg ρ L y)) bound

/-! ### Integrated Duhamel smoothing -/

/-- The Duhamel integrand on the triangle `s < r`, with the path clamped to `[0, δ]`. -/
noncomputable def triangle (nu ρ δ : ℝ) (hδ : 0 ≤ δ) (L : Lengths) (f : ℝ → Coeff) (l : Mode)
    (p : ℝ × ℝ) : ℝ≥0∞ :=
  if p.2 < p.1 then ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ * heat nu (p.1 - p.2) L l *
    ‖f (projIcc 0 δ hδ p.2) l‖) else 0

/-- A measurable majorant of `r ↦ H(∫_0^r S(r - s) f s ds)` on `(0, δ]` whose integral is at
most `J_δ ∫_0^δ ‖f s‖_ρ ds`, by Tonelli on the triangle. -/
theorem duhamel_majorant {nu ρ δ : ℝ} (viscous : 0 < nu) (hδ : 0 ≤ δ) {L : Lengths}
    {f : ℝ → Coeff} (cont : ∀ l, ContinuousOn (fun s => f s l) (Icc 0 δ)) :
    ∃ Y : ℝ → ℝ≥0∞, Measurable Y ∧
      (∀ r ∈ Ioc 0 δ, moment ρ L (forcing nu L f r) ≤ Y r) ∧
      ∫⁻ r in Ioc 0 δ, Y r ≤ ENNReal.ofReal (J nu δ) * ∫⁻ s in Ioc 0 δ, mass ρ L (f s) := by
  have clamp : ∀ s ∈ Icc 0 δ, f (projIcc 0 δ hδ s) = f s := fun s hs => by
    rw [projIcc_of_mem _ hs]
  have cfc : ∀ l, Continuous fun s => f (projIcc 0 δ hδ s) l := fun l =>
    (cont l).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s => (projIcc 0 δ hδ s).2
  have hΦ : ∀ l, Measurable (triangle nu ρ δ hδ L f l) := fun l =>
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (ENNReal.measurable_ofReal.comp (Continuous.measurable
        ((continuous_const.mul ((continuous_heat_time nu L l).comp
          (continuous_fst.sub continuous_snd))).mul ((cfc l).comp continuous_snd).norm)))
      measurable_const
  refine ⟨fun r => ∑' l, ∫⁻ s in Ioc 0 δ, triangle nu ρ δ hδ L f l (r, s),
    Measurable.tsum fun l => (hΦ l).lintegral_prod_right', ?_, ?_⟩
  · intro r hr
    refine ENNReal.tsum_le_tsum fun l => ?_
    have c0 := mul_nonneg (weight_pos ρ L l).le (norm_nonneg (kappa L l))
    calc ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ * ‖forcing nu L f r l‖)
        = ENNReal.ofReal (weight ρ L l * ‖kappa L l‖) * ‖forcing nu L f r l‖ₑ := by
          rw [ENNReal.ofReal_mul c0, ofReal_norm]
      _ ≤ ENNReal.ofReal (weight ρ L l * ‖kappa L l‖) *
            ∫⁻ s in Ioc 0 r, ‖(heat nu (r - s) L l : ℂ) • f s l‖ₑ := by
          refine mul_le_mul_right ?_ _
          change ‖∫ s in (0 : ℝ)..r, (heat nu (r - s) L l : ℂ) • f s l‖ₑ ≤ _
          rw [intervalIntegral.integral_of_le hr.1.le]
          exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ s in Ioc 0 r, ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ * heat nu (r - s) L l *
            ‖f (projIcc 0 δ hδ s) l‖) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          rw [clamp s ⟨hs.1.le, hs.2.trans hr.2⟩, ← ofReal_norm, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (heat_pos nu _ L l).le, ← ENNReal.ofReal_mul c0]
          congr 1
          ring
      _ = ∫⁻ s in Ioo 0 r, ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ * heat nu (r - s) L l *
            ‖f (projIcc 0 δ hδ s) l‖) := (setLIntegral_congr Ioo_ae_eq_Ioc).symm
      _ = ∫⁻ s in Ioo 0 r, triangle nu ρ δ hδ L f l (r, s) :=
          setLIntegral_congr_fun measurableSet_Ioo fun s hs => by
            simp only [triangle, if_pos hs.2]
      _ ≤ ∫⁻ s in Ioc 0 δ, triangle nu ρ δ hδ L f l (r, s) :=
          lintegral_mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hr.2))
  · have inner : ∀ l, ∀ s ∈ Ioc 0 δ, ∫⁻ r in Ioc 0 δ, triangle nu ρ δ hδ L f l (r, s) ≤
        ENNReal.ofReal (J nu δ) * ENNReal.ofReal (weight ρ L l * ‖f (projIcc 0 δ hδ s) l‖) := by
      intro l s hs
      set c := weight ρ L l * ‖f (projIcc 0 δ hδ s) l‖ with c_def
      have c0 : 0 ≤ c := term_nonneg ρ L _ l
      calc ∫⁻ r in Ioc 0 δ, triangle nu ρ δ hδ L f l (r, s)
          ≤ ∫⁻ r in Ioc 0 δ, (Ioc s δ).indicator
              (fun r => ENNReal.ofReal c * ENNReal.ofReal (‖kappa L l‖ * heat nu (r - s) L l)) r :=
            setLIntegral_mono' measurableSet_Ioc fun r hr => by
              by_cases lt : s < r
              · rw [indicator_of_mem (show r ∈ Ioc s δ from ⟨lt, hr.2⟩)]
                simp only [triangle, if_pos lt]
                rw [← ENNReal.ofReal_mul c0, c_def]
                exact le_of_eq (congrArg ENNReal.ofReal (by ring))
              · simp only [triangle, if_neg lt]
                exact zero_le
        _ ≤ ∫⁻ r, (Ioc s δ).indicator
              (fun r => ENNReal.ofReal c * ENNReal.ofReal (‖kappa L l‖ * heat nu (r - s) L l)) r :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ r in Ioc s δ, ENNReal.ofReal c *
              ENNReal.ofReal (‖kappa L l‖ * heat nu (r - s) L l) :=
            lintegral_indicator measurableSet_Ioc _
        _ = ENNReal.ofReal c *
              ∫⁻ r in Ioc s δ, ENNReal.ofReal (‖kappa L l‖ * heat nu (r - s) L l) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal c * ENNReal.ofReal (J nu δ) :=
            mul_le_mul_right ((lintegral_kernel_le viscous L l hs.2).trans
              (ENNReal.ofReal_le_ofReal (J_mono viscous (by linarith [hs.1])))) _
        _ = _ := mul_comm _ _
    have mfc : ∀ l, Measurable fun s => ENNReal.ofReal (weight ρ L l * ‖f (projIcc 0 δ hδ s) l‖) :=
      fun l => ENNReal.measurable_ofReal.comp (continuous_const.mul (cfc l).norm).measurable
    rw [lintegral_tsum fun l => (hΦ l).lintegral_prod_right'.aemeasurable]
    calc ∑' l, ∫⁻ r in Ioc 0 δ, ∫⁻ s in Ioc 0 δ, triangle nu ρ δ hδ L f l (r, s)
        = ∑' l, ∫⁻ s in Ioc 0 δ, ∫⁻ r in Ioc 0 δ, triangle nu ρ δ hδ L f l (r, s) :=
          tsum_congr fun l => lintegral_lintegral_swap (hΦ l).aemeasurable
      _ ≤ ∑' l, ∫⁻ s in Ioc 0 δ, ENNReal.ofReal (J nu δ) *
            ENNReal.ofReal (weight ρ L l * ‖f (projIcc 0 δ hδ s) l‖) :=
          ENNReal.tsum_le_tsum fun l => setLIntegral_mono' measurableSet_Ioc (inner l)
      _ = ENNReal.ofReal (J nu δ) * ∫⁻ s in Ioc 0 δ, ∑' l,
            ENNReal.ofReal (weight ρ L l * ‖f (projIcc 0 δ hδ s) l‖) := by
          rw [lintegral_tsum fun l => (mfc l).aemeasurable, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun l => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          simp only [mass, clamp s (Ioc_subset_Icc_self hs)]

/-- The Duhamel term is the forcing integral of `s ↦ B (a s) (b s)`. -/
theorem duhamel_eq_forcing (nu : ℝ) (L : Lengths) (a b : ℝ → Coeff) :
    duhamel nu L a b = forcing nu L (fun s => B L (a s) (b s)) := rfl

/-- Integrated Duhamel smoothing:
`∫_0^δ H(∫_0^r S(r - s) f s ds) dr ≤ J_δ ∫_0^δ ‖f s‖_ρ ds` in `ℝ≥0∞`. -/
theorem integral_H_duhamel {nu ρ δ : ℝ} (viscous : 0 < nu) (hδ : 0 ≤ δ) {L : Lengths}
    {f : ℝ → Coeff} (cont : ∀ l, ContinuousOn (fun s => f s l) (Icc 0 δ)) :
    ∫⁻ r in Ioc 0 δ, moment ρ L (forcing nu L f r) ≤
      ENNReal.ofReal (J nu δ) * ∫⁻ s in Ioc 0 δ, mass ρ L (f s) := by
  obtain ⟨Y, -, pointwise, integral⟩ := duhamel_majorant (ρ := ρ) (L := L) viscous hδ cont
  exact (setLIntegral_mono' measurableSet_Ioc pointwise).trans integral

/-! ### The Picard sequence -/

/-- The zero path in the ball. -/
noncomputable def origin (p : Problem) : p.Ball :=
  ⟨0, fun _ => ⟨zero_mem_classSet p.L, by simpa using p.M_nonneg⟩⟩

/-- Picard iterates `u 0 = 0`, `u (n + 1) = T (u n)` of the mild map, as coefficient paths. -/
noncomputable def picard (p : Problem) (n : ℕ) : ℝ → Coeff :=
  p.coeffs (p.next^[n] (origin p))

theorem picard_zero (p : Problem) (t : ℝ) : picard p 0 t = 0 := by
  funext l
  simp [picard, origin, Problem.coeffs, ofSeq]

theorem picard_succ (p : Problem) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 p.δ) :
    picard p (n + 1) t = mild p.nu p.L p.u0 p.g (picard p n) t := by
  have facts := (p.mild_facts (p.coeffs_admissible (p.next^[n] (origin p))) fun s _ =>
    (p.coeffs_class _ s).1).2 t ht
  rw [picard, Function.iterate_succ_apply']
  show ofSeq p.ρ p.L ((p.next (p.next^[n] (origin p))).1 (projIcc 0 p.δ p.length.le t)) = _
  rw [projIcc_of_mem _ ht]
  exact ofSeq_lift facts.1

theorem continuous_coeffs (p : Problem) (y : p.Ball) (l : Mode) :
    Continuous fun s => p.coeffs y s l :=
  continuous_const.smul
    ((lp.evalCLM ℂ (fun _ : Mode => EuclideanSpace ℂ (Fin 3)) 1 l).continuous.comp
      (y.1.continuous.comp continuous_projIcc))

theorem continuous_coeffs_ball (p : Problem) (r : ℝ) (l : Mode) :
    Continuous fun y : p.Ball => p.coeffs y r l :=
  continuous_const.smul
    ((lp.evalCLM ℂ (fun _ : Mode => EuclideanSpace ℂ (Fin 3)) 1 l).continuous.comp
      ((continuous_eval_const _).comp continuous_subtype_val))

/-- Coefficientwise convergence of the Picard iterates to the fixed point, from uniform
convergence in the ball. -/
theorem picard_tendsto (p : Problem) (r : ℝ) (l : Mode) :
    Tendsto (fun n => picard p n r l) atTop (𝓝 (p.solution r l)) :=
  ((continuous_coeffs_ball p r l).tendsto _).comp
    (p.contracting.tendsto_iterate_fixedPoint (origin p))

/-- Lower semicontinuity of `H` under coefficientwise convergence. -/
theorem moment_le_liminf {ρ : ℝ} {L : Lengths} {z : ℕ → Coeff} {w : Coeff}
    (limit : ∀ l, Tendsto (fun n => z n l) atTop (𝓝 (w l))) :
    moment ρ L w ≤ liminf (fun n => moment ρ L (z n)) atTop := by
  rw [moment, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have each : Tendsto (fun n => ∑ l ∈ F, ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ * ‖z n l‖))
      atTop (𝓝 (∑ l ∈ F, ENNReal.ofReal (weight ρ L l * ‖kappa L l‖ * ‖w l‖))) :=
    tendsto_finsetSum F fun l _ =>
      (ENNReal.continuous_ofReal.tendsto _).comp (((limit l).norm).const_mul _)
  rw [← each.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n => ENNReal.sum_le_tsum F)

/-- Lemma M2 recurrence: with `L n = ∫_0^δ H(u n)`, `L (n + 1) ≤ J_δ (K0 + δ G + M L n)`. -/
theorem picard_step (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) (n : ℕ) :
    ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (picard p (n + 1) r) ≤
      ENNReal.ofReal (J p.nu p.δ) * (ENNReal.ofReal (K0 + p.δ * p.G) +
        ENNReal.ofReal p.M * ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (picard p n r)) := by
  have hδ := p.length.le
  have K0_nonneg : 0 ≤ K0 := (normRho_nonneg _ _ _).trans initial
  obtain ⟨Yg, mYg, pYg, iYg⟩ := duhamel_majorant (ρ := p.ρ) (L := p.L) p.viscous hδ
    (f := p.g) fun l => PathIn.continuousOn_coeff p.source.path l
  obtain ⟨Yd, mYd, pYd, iYd⟩ := duhamel_majorant (ρ := p.ρ) (L := p.L) p.viscous hδ
    (f := fun s => B p.L (picard p n s) (picard p n s))
    fun l => (p.coeffs_admissible (p.next^[n] (origin p))).continuousOn_B l
  have mX : Measurable fun r => moment p.ρ p.L (S p.nu r p.L p.u0) := measurable_moment fun l =>
    (Complex.continuous_ofReal.comp (continuous_heat_time p.nu p.L l)).smul continuous_const
  have mXY : Measurable fun r => moment p.ρ p.L (S p.nu r p.L p.u0) + Yg r := mX.add mYg
  have pointwise : ∀ r ∈ Ioc 0 p.δ, moment p.ρ p.L (picard p (n + 1) r) ≤
      moment p.ρ p.L (S p.nu r p.L p.u0) + Yg r + Yd r := fun r hr => by
    rw [picard_succ p n (Ioc_subset_Icc_self hr)]
    exact (moment_add_sub_le _ _ _ _ _).trans (add_le_add (add_le_add le_rfl (pYg r hr)) (pYd r hr))
  have forcingMass : ∫⁻ s in Ioc 0 p.δ, mass p.ρ p.L (p.g s) ≤ ENNReal.ofReal (p.δ * p.G) := by
    calc ∫⁻ s in Ioc 0 p.δ, mass p.ρ p.L (p.g s) ≤ ∫⁻ _ in Ioc 0 p.δ, ENNReal.ofReal p.G :=
          setLIntegral_mono' measurableSet_Ioc fun s hs => by
            rw [mass_eq (p.source.path.inX (Ioc_subset_Icc_self hs))]
            exact ENNReal.ofReal_le_ofReal (p.source.bound s (Ioc_subset_Icc_self hs))
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul p.G_nonneg,
            mul_comm]
  have bilinearMass : ∫⁻ s in Ioc 0 p.δ, mass p.ρ p.L (B p.L (picard p n s) (picard p n s)) ≤
      ENNReal.ofReal p.M * ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (picard p n r) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s => (mass_B_le p.radius (inX_ofSeq _ _ _)).trans ?_
    rw [mass_eq (inX_ofSeq _ _ _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (p.coeffs_class (p.next^[n] (origin p)) s).2.2.2) _
  calc ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (picard p (n + 1) r)
      ≤ ∫⁻ r in Ioc 0 p.δ, (moment p.ρ p.L (S p.nu r p.L p.u0) + Yg r + Yd r) :=
        setLIntegral_mono' measurableSet_Ioc pointwise
    _ = (∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (S p.nu r p.L p.u0)) + (∫⁻ r in Ioc 0 p.δ, Yg r) +
          ∫⁻ r in Ioc 0 p.δ, Yd r := by
        rw [lintegral_add_left mXY, lintegral_add_left mX]
    _ ≤ ENNReal.ofReal (J p.nu p.δ) * ENNReal.ofReal K0 +
          ENNReal.ofReal (J p.nu p.δ) * ENNReal.ofReal (p.δ * p.G) +
          ENNReal.ofReal (J p.nu p.δ) *
            (ENNReal.ofReal p.M * ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (picard p n r)) := by
        refine add_le_add (add_le_add ?_ (iYg.trans (mul_le_mul_right forcingMass _)))
          (iYd.trans (mul_le_mul_right bilinearMass _))
        rw [← ENNReal.ofReal_mul p.J_nonneg]
        exact (integral_H_heat p.viscous hδ p.finite).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left initial p.J_nonneg))
    _ = _ := by
        rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add K0_nonneg (mul_nonneg hδ p.G_nonneg)]

/-- Lemma M2 bound along the sequence: `L n ≤ 2 J_δ (K0 + δ G)` for every `n`. -/
theorem picard_bound (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) (n : ℕ) :
    ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (picard p n r) ≤
      ENNReal.ofReal (2 * J p.nu p.δ * (K0 + p.δ * p.G)) := by
  have A0 : 0 ≤ K0 + p.δ * p.G :=
    add_nonneg ((normRho_nonneg _ _ _).trans initial) (mul_nonneg p.length.le p.G_nonneg)
  have J0 := p.J_nonneg
  have M0 := p.M_nonneg
  induction n with
  | zero => simp [picard_zero, moment]
  | succ n ih =>
    refine (picard_step p initial n).trans ?_
    calc ENNReal.ofReal (J p.nu p.δ) * (ENNReal.ofReal (K0 + p.δ * p.G) +
          ENNReal.ofReal p.M * ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (picard p n r))
        ≤ ENNReal.ofReal (J p.nu p.δ) * (ENNReal.ofReal (K0 + p.δ * p.G) +
          ENNReal.ofReal p.M * ENNReal.ofReal (2 * J p.nu p.δ * (K0 + p.δ * p.G))) := by
          gcongr
      _ = ENNReal.ofReal (J p.nu p.δ * ((K0 + p.δ * p.G) +
            p.M * (2 * J p.nu p.δ * (K0 + p.δ * p.G)))) := by
          rw [← ENNReal.ofReal_mul M0, ← ENNReal.ofReal_add A0 (by positivity),
            ← ENNReal.ofReal_mul J0]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_nonneg (mul_nonneg J0 A0)
            (by linarith [p.contraction] : 0 ≤ 1 - 2 * p.M * J p.nu p.δ)])

/-- The integrated first moment of the Picard iterates and of the mild solution
is at most `2 J_δ (K0 + δ G)`, and the integrated weighted norm of `B(u, u)` at most `M` times
that. -/
theorem picard_integrated_H (p : Problem) {K0 : ℝ} (initial : normRho p.ρ p.L p.u0 ≤ K0) :
    (∀ n, ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (picard p n r) ≤
      ENNReal.ofReal (2 * J p.nu p.δ * (K0 + p.δ * p.G))) ∧
    ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (p.solution r) ≤
      ENNReal.ofReal (2 * J p.nu p.δ * (K0 + p.δ * p.G)) ∧
    ∫⁻ r in Ioc 0 p.δ, mass p.ρ p.L (B p.L (p.solution r) (p.solution r)) ≤
      ENNReal.ofReal p.M * ENNReal.ofReal (2 * J p.nu p.δ * (K0 + p.δ * p.G)) := by
  have bound := picard_bound p initial
  have limit : ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (p.solution r) ≤
      ENNReal.ofReal (2 * J p.nu p.δ * (K0 + p.δ * p.G)) :=
    calc ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (p.solution r)
        ≤ ∫⁻ r in Ioc 0 p.δ, liminf (fun n => moment p.ρ p.L (picard p n r)) atTop :=
          lintegral_mono fun r => moment_le_liminf fun l => picard_tendsto p r l
      _ ≤ liminf (fun n => ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (picard p n r)) atTop :=
          lintegral_liminf_le' fun n =>
            (measurable_moment fun l => continuous_coeffs p _ l).aemeasurable
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall bound)
  refine ⟨bound, limit, ?_⟩
  calc ∫⁻ r in Ioc 0 p.δ, mass p.ρ p.L (B p.L (p.solution r) (p.solution r))
      ≤ ∫⁻ r in Ioc 0 p.δ, ENNReal.ofReal p.M * moment p.ρ p.L (p.solution r) :=
        lintegral_mono fun r => (mass_B_le p.radius (inX_ofSeq _ _ _)).trans (by
          rw [mass_eq (inX_ofSeq _ _ _)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (p.coeffs_class (p.contracting.fixedPoint p.next) r).2.2.2) _)
    _ = ENNReal.ofReal p.M * ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (p.solution r) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right limit _

/-- Lemma M2 for any continuous solenoidal mild solution of the problem on `[0, δ]`, which
coincides with `p.solution` by `unique_ambient`. -/
theorem picard_integrated_H_of_solves (p : Problem) {K0 : ℝ}
    (initial : normRho p.ρ p.L p.u0 ≤ K0) {u : ℝ → Coeff} (pu : PathIn p.ρ p.L p.δ u)
    (su : ∀ s ∈ Icc 0 p.δ, Solenoidal p.L (u s))
    (eu : ∀ t ∈ Icc 0 p.δ, u t = mild p.nu p.L p.u0 p.g u t) :
    ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (u r) ≤
      ENNReal.ofReal (2 * J p.nu p.δ * (K0 + p.δ * p.G)) := by
  have same := unique_ambient p.viscous p.radius pu p.solution_spec.1 su
    (fun s hs => (p.solution_spec.2 s hs).2.2.1) eu fun t ht => (p.solution_spec.2 t ht).2.2.2.2
  calc ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (u r)
      = ∫⁻ r in Ioc 0 p.δ, moment p.ρ p.L (p.solution r) :=
        setLIntegral_congr_fun measurableSet_Ioc fun r hr => by
          simp only [same r (Ioc_subset_Icc_self hr)]
    _ ≤ _ := (picard_integrated_H p initial).2.1

/-- The fixture (`ν = 1/20`, `δ = 1/500`, `M = 2`, `K0 = 1`, `G = 453/250`): the mild solution
has `∫_0^δ H(u) ≤ 2 J (1 + δ G) ≤ (2/5)(125453/125000)`. -/
theorem picard_integrated_H_fixture {ρ : ℝ} {L : Lengths} {u0 : Coeff} {g : ℝ → Coeff}
    (radius : 0 ≤ ρ) (finite : InX ρ L u0) (real : IsReal u0) (mean : MeanZero u0)
    (solenoidal : Solenoidal L u0) (initial : normRho ρ L u0 ≤ 1)
    (source : ForcingPath ρ L (1/500) (453/250) g) :
    ∃ u : ℝ → Coeff, PathIn ρ L (1/500) u ∧ (∀ t ∈ Icc 0 (1/500 : ℝ),
      IsReal (u t) ∧ MeanZero (u t) ∧ Solenoidal L (u t) ∧ normRho ρ L (u t) ≤ 2 ∧
        u t = mild (1/20) L u0 g u t) ∧
      ∫⁻ r in Ioc 0 (1/500), moment ρ L (u r) ≤
        ENNReal.ofReal (2 * J (1/20) (1/500) * (1 + 1/500 * (453/250))) ∧
      ∫⁻ r in Ioc 0 (1/500), moment ρ L (u r) ≤ ENNReal.ofReal (2/5 * (125453/125000)) := by
  obtain ⟨small, -, -, -, -, -⟩ := fixture_constants
  have selfMap : normRho ρ L u0 + 1/500 * (453/250) + J (1/20) (1/500) * 2 ^ 2 ≤ 2 := by
    norm_num
    linarith
  let p : Problem := ⟨1/20, ρ, 1/500, 2, 453/250, L, u0, g, by norm_num, radius, by norm_num,
    finite, real, mean, solenoidal, source, selfMap, by linarith⟩
  obtain ⟨-, bound, -⟩ := picard_integrated_H p initial
  refine ⟨p.solution, p.solution_spec.1, p.solution_spec.2, bound,
    bound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  change 2 * J (1/20) (1/500) * (1 + 1/500 * (453/250)) ≤ 2/5 * (125453/125000)
  linarith

/-- The fixture bound for any continuous solenoidal mild solution on `[0, 1/500]`. -/
theorem picard_integrated_H_fixture_of_solves {ρ : ℝ} {L : Lengths} {u0 : Coeff}
    {g u : ℝ → Coeff} (radius : 0 ≤ ρ) (finite : InX ρ L u0) (real : IsReal u0)
    (mean : MeanZero u0) (solenoidal : Solenoidal L u0) (initial : normRho ρ L u0 ≤ 1)
    (source : ForcingPath ρ L (1/500) (453/250) g) (pu : PathIn ρ L (1/500) u)
    (su : ∀ s ∈ Icc 0 (1/500 : ℝ), Solenoidal L (u s))
    (eu : ∀ t ∈ Icc 0 (1/500 : ℝ), u t = mild (1/20) L u0 g u t) :
    ∫⁻ r in Ioc 0 (1/500), moment ρ L (u r) ≤ ENNReal.ofReal (2/5 * (125453/125000)) := by
  obtain ⟨small, -, -, -, -, -⟩ := fixture_constants
  have selfMap : normRho ρ L u0 + 1/500 * (453/250) + J (1/20) (1/500) * 2 ^ 2 ≤ 2 := by
    norm_num
    linarith
  let p : Problem := ⟨1/20, ρ, 1/500, 2, 453/250, L, u0, g, by norm_num, radius, by norm_num,
    finite, real, mean, solenoidal, source, selfMap, by linarith⟩
  refine (picard_integrated_H_of_solves p initial pu su eu).trans
    (ENNReal.ofReal_le_ofReal ?_)
  change 2 * J (1/20) (1/500) * (1 + 1/500 * (453/250)) ≤ 2/5 * (125453/125000)
  linarith

end Navier.Stokes3Analytic.Regularity

/-- info: 'Navier.Stokes3Analytic.Regularity.moment_term_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.moment_term_nonneg

/-- info: 'Navier.Stokes3Analytic.Regularity.mass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.mass_eq

/-- info: 'Navier.Stokes3Analytic.Regularity.moment_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.moment_eq

/-- info: 'Navier.Stokes3Analytic.Regularity.moment_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.moment_eq_top

/-- info: 'Navier.Stokes3Analytic.Regularity.mass_B_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.mass_B_le

/-- info: 'Navier.Stokes3Analytic.Regularity.measurable_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.measurable_moment

/-- info: 'Navier.Stokes3Analytic.Regularity.moment_add_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.moment_add_sub_le

/-- info: 'Navier.Stokes3Analytic.Regularity.lintegral_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.lintegral_kernel_le

/-- info: 'Navier.Stokes3Analytic.Regularity.integral_H_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.integral_H_heat

/-- info: 'Navier.Stokes3Analytic.Regularity.integral_H_heat_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.integral_H_heat_real

/-- info: 'Navier.Stokes3Analytic.Regularity.duhamel_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.duhamel_majorant

/-- info: 'Navier.Stokes3Analytic.Regularity.integral_H_duhamel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.integral_H_duhamel

/-- info: 'Navier.Stokes3Analytic.Regularity.picard_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.picard_zero

/-- info: 'Navier.Stokes3Analytic.Regularity.picard_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.picard_succ

/-- info: 'Navier.Stokes3Analytic.Regularity.continuous_coeffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.continuous_coeffs

/-- info: 'Navier.Stokes3Analytic.Regularity.continuous_coeffs_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.continuous_coeffs_ball

/-- info: 'Navier.Stokes3Analytic.Regularity.picard_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.picard_tendsto

/-- info: 'Navier.Stokes3Analytic.Regularity.moment_le_liminf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.moment_le_liminf

/-- info: 'Navier.Stokes3Analytic.Regularity.picard_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.picard_step

/-- info: 'Navier.Stokes3Analytic.Regularity.picard_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.picard_bound

/-- info: 'Navier.Stokes3Analytic.Regularity.picard_integrated_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.picard_integrated_H

/-- info: 'Navier.Stokes3Analytic.Regularity.picard_integrated_H_fixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.picard_integrated_H_fixture

/-- info: 'Navier.Stokes3Analytic.Regularity.duhamel_eq_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.duhamel_eq_forcing

/-- info: 'Navier.Stokes3Analytic.Regularity.picard_integrated_H_of_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.picard_integrated_H_of_solves

/-- info: 'Navier.Stokes3Analytic.Regularity.picard_integrated_H_fixture_of_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Regularity.picard_integrated_H_fixture_of_solves
