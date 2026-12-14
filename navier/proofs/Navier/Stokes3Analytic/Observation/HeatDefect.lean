import Navier.Stokes3Analytic.Observation.HeatIntegral

/-! The finite defect contribution of a single cell to the terminal viscous observation. -/

namespace Navier.Stokes3Analytic.Observation.HeatDefect

open Set MeasureTheory Bilinear Mild Trace HeatBilinear HeatIntegral

/-- Rational upper bound for the time integral of a decaying mode over a cell. -/
noncomputable def cellFactor (c h : ℝ) : ℝ := h * ((1 + c * h / 2) / (1 + c * h))

theorem integral_exp_le_cellFactor {c s t : ℝ} (rate : 0 ≤ c) (order : s ≤ t) :
    (∫ τ in s..t, Real.exp (-c * (t - τ))) ≤ cellFactor c (t - s) := by
  rcases order.eq_or_lt with eq | lt
  · simp [eq, cellFactor]
  let h := t - s
  have h_pos : 0 < h := sub_pos.mpr lt
  have top : t / h - s / h = 1 := by rw [← sub_div, show t - s = h from rfl, div_self h_pos.ne']
  have scaled := intervalIntegral.integral_comp_sub_div
    (fun u : ℝ => Real.exp (-(c * h) * u)) (a := s) (b := t) h_pos.ne' (t / h)
  have integral_eq : (∫ τ in s..t, Real.exp (-c * (t - τ))) =
      h * ∫ u in (0 : ℝ)..1, Real.exp (-(c * h) * u) := by
    rw [sub_self, top, smul_eq_mul] at scaled
    rw [← scaled]
    refine intervalIntegral.integral_congr fun τ _ => congrArg Real.exp ?_
    field_simp [h_pos.ne']
  rw [integral_eq]
  exact mul_le_mul_of_nonneg_left (HeatWeight.integral_exp_neg_mul_le (mul_nonneg rate h_pos.le)) h_pos.le

/-- The lower frequency controls heat decay and the defect bound controls the integrand norm. -/
theorem coefficient_le {nu s t T lo B E : ℝ} {L : Lengths} {d : ℝ → Coeff} (l : Mode)
    (viscosity : 0 ≤ nu) (order : s ≤ t) (terminal : t ≤ T) (lo_nonneg : 0 ≤ lo)
    (lo_le : lo ≤ ‖kappa L l‖) (cont : ContinuousOn (fun τ => d τ l) (Icc s t))
    (bound : ∀ τ ∈ Icc s t, ‖d τ l‖ ≤ B) (decay : Real.exp (-(nu * lo ^ 2 * (T - t))) ≤ E) :
    ‖heatIntegral nu L T s t d l‖ ≤ B * E * cellFactor (nu * lo ^ 2) (t - s) := by
  have B_nonneg : 0 ≤ B := (norm_nonneg _).trans (bound s ⟨le_rfl, order⟩)
  have E_nonneg : 0 ≤ E := (Real.exp_nonneg _).trans decay
  have integrable : IntervalIntegrable (fun τ => S nu (T - τ) L (d τ) l) volume s t :=
    Error.integrable_heat cont le_rfl order le_rfl T
  have majorant_cont : Continuous (fun τ : ℝ => (B * E) * Real.exp (-(nu * lo ^ 2) * (t - τ))) := by
    fun_prop
  have pointwise (τ : ℝ) (hτ : τ ∈ Icc s t) : ‖S nu (T - τ) L (d τ) l‖ ≤
      (B * E) * Real.exp (-(nu * lo ^ 2) * (t - τ)) := by
    have heat_le : heat nu (T - τ) L l ≤ E * Real.exp (-(nu * lo ^ 2) * (t - τ)) := calc
      _ ≤ Real.exp (-(nu * lo ^ 2 * (T - τ))) := by
        rw [heat, Real.exp_le_exp, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo_nonneg lo_le 2)
          viscosity) (sub_nonneg.mpr (hτ.2.trans terminal))
      _ = Real.exp (-(nu * lo ^ 2 * (T - t))) * Real.exp (-(nu * lo ^ 2) * (t - τ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right decay (Real.exp_nonneg _)
    rw [norm_S]
    calc
      _ ≤ heat nu (T - τ) L l * B := mul_le_mul_of_nonneg_left (bound τ hτ) (heat_pos _ _ _ _).le
      _ ≤ (E * Real.exp (-(nu * lo ^ 2) * (t - τ))) * B := mul_le_mul_of_nonneg_right heat_le B_nonneg
      _ = _ := by ring
  calc
    _ ≤ ∫ τ in s..t, ‖S nu (T - τ) L (d τ) l‖ := intervalIntegral.norm_integral_le_integral_norm order
    _ ≤ ∫ τ in s..t, (B * E) * Real.exp (-(nu * lo ^ 2) * (t - τ)) :=
      intervalIntegral.integral_mono_on order integrable.norm (majorant_cont.intervalIntegrable _ _) pointwise
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_exp_le_cellFactor (mul_nonneg viscosity (sq_nonneg lo)) order)
        (mul_nonneg B_nonneg E_nonneg)

theorem heatIntegral_solenoidal {nu s t T : ℝ} {L : Lengths} {d : ℝ → Coeff} (order : s ≤ t)
    (cont : ∀ l, ContinuousOn (fun τ => d τ l) (Icc s t)) (solenoidal : ∀ τ ∈ Icc s t, Solenoidal L (d τ)) :
    Solenoidal L (heatIntegral nu L T s t d) := fun l => by
  have integrable : IntervalIntegrable (fun τ => S nu (T - τ) L (d τ) l) volume s t :=
    Error.integrable_heat (cont l) le_rfl order le_rfl T
  change dot L l (heatIntegral nu L T s t d l) = 0
  rw [dot_eq_inner, ← innerSL_apply_apply, heatIntegral, ← ContinuousLinearMap.intervalIntegral_comp_comm _ integrable,
    intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun τ hτ => ?_, intervalIntegral.integral_zero]
  rw [uIcc_of_le order] at hτ
  rw [innerSL_apply_apply, ← dot_eq_inner]
  exact S_solenoidal nu (T - τ) L (solenoidal τ hτ) l

theorem heatIntegral_eq_zero_off {nu s t T : ℝ} {L : Lengths} {J : Finset Mode} {d : ℝ → Coeff}
    (order : s ≤ t) (support : ∀ τ ∈ Icc s t, ∀ l ∉ J, d τ l = 0) {l : Mode} (outside : l ∉ J) :
    heatIntegral nu L T s t d l = 0 := by
  unfold heatIntegral
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : EuclideanSpace ℂ (Fin 3))) fun τ hτ => ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_le order] at hτ
  simp only [S, support τ hτ l outside, smul_zero]

/-- Bound the two tangential viscous components from a finite, solenoidal defect on a closed cell.
Each Fourier term uses its own patch modulus and physical frequency enclosures. -/
theorem tangential_le {nu s t T : ℝ} {L : Lengths} (P : Patch) (J : Finset Mode)
    {d : ℝ → Coeff} {lo hi W B E : Mode → ℝ} (viscosity : 0 ≤ nu) (order : s ≤ t) (terminal : t ≤ T)
    (cont : ∀ l, ContinuousOn (fun τ => d τ l) (Icc s t)) (solenoidal : ∀ τ ∈ Icc s t, Solenoidal L (d τ))
    (support : ∀ τ ∈ Icc s t, ∀ l ∉ J, d τ l = 0)
    (lower : ∀ l ∈ J, 0 ≤ lo l ∧ lo l ≤ ‖kappa L l‖) (upper : ∀ l ∈ J, ‖kappa L l‖ ≤ hi l)
    (patch : ∀ l ∈ J, ‖patchIntegral L P l‖ ≤ W l) (defect : ∀ τ ∈ Icc s t, ∀ l ∈ J, ‖d τ l‖ ≤ B l)
    (decay : ∀ l ∈ J, Real.exp (-(nu * lo l ^ 2 * (T - t))) ≤ E l) :
    ‖tangentialPart P.axis (viscous nu L P (heatIntegral nu L T s t d))‖ ≤
      nu * ∑ l ∈ J, W l * hi l * B l * E l * cellFactor (nu * lo l ^ 2) (t - s) := by
  let z := heatIntegral nu L T s t d
  have sz : Solenoidal L z := heatIntegral_solenoidal order cont solenoidal
  apply (norm_tangentialPart_le P.axis _).trans
  have sum_eq : (∑' l, (patchIntegral L P l * (Complex.I * nu)) • Trace.shear L P.axis l (z l)) =
      ∑ l ∈ J, (patchIntegral L P l * (Complex.I * nu)) • Trace.shear L P.axis l (z l) := by
    apply tsum_eq_sum
    intro l hl
    simp [show z l = 0 from heatIntegral_eq_zero_off order support hl, Trace.shear]
  change ‖viscous nu L P z‖ ≤ _
  rw [viscous, norm_smul, P.norm_sign, one_mul, sum_eq, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg viscosity]
  have coefficient := coefficient_le l viscosity order terminal (lower l hl).1 (lower l hl).2 (cont l)
    (fun τ hτ => defect τ hτ l hl) (decay l hl)
  have norm_shear := (norm_shear_le L P.axis l (sz l)).trans
    (mul_le_mul (upper l hl) coefficient (norm_nonneg _) ((norm_nonneg _).trans (upper l hl)))
  calc
    _ ≤ W l * nu * (hi l * (B l * E l * cellFactor (nu * lo l ^ 2) (t - s))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (patch l hl) viscosity) norm_shear (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans (patch l hl)) viscosity)
    _ = _ := by ring

end Navier.Stokes3Analytic.Observation.HeatDefect

/-- info: 'Navier.Stokes3Analytic.Observation.HeatDefect.integral_exp_le_cellFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatDefect.integral_exp_le_cellFactor

/-- info: 'Navier.Stokes3Analytic.Observation.HeatDefect.coefficient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatDefect.coefficient_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatDefect.tangential_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatDefect.tangential_le
