import Max.Hypotheses.Electrostatics.PolarNormalization

/-! # From measured Legendre moments to errors on polynomial tests -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Finset Latitude.Circle.Legendre

/-- Uniform probability on the height interval. -/
def mean : ℝ[X] →ₗ[ℝ] ℝ :=
  (2:ℝ)⁻¹ • Latitude.integralMoment (fun _ => 1) continuousOn_const

theorem mean_apply (p : ℝ[X]) : mean p = (∫ t in (-1:ℝ)..1, p.eval t) / 2 := by
  simp [mean, Latitude.integralMoment, div_eq_inv_mul]

/-- The measured rows use value one at the pole, independently of the
leading coefficient chosen for interpolation. -/
def normalized (d : ℕ) := ((basis d).eval 1)⁻¹ • basis d

theorem normalized_spec (d : ℕ) :
    Eigen d (normalized d) ∧ (normalized d).eval 1 = 1 := by
  have hp := (basis_spec d).2.2.1
  have ne := Meridian.Tail.pole_ne_zero hp (basis_spec d).2.1.ne_zero
  constructor
  · unfold normalized Eigen flux
    unfold Eigen flux at hp
    rw [map_smul, mul_smul_comm, map_smul, hp, mul_smul_comm]
  · rw [normalized, eval_smul, smul_eq_mul, inv_mul_cancel₀ ne]

theorem normalized_zero : normalized 0 = 1 := by
  have h := (eigen_spec (normalized_spec 0).1).1
  have ev := (normalized_spec 0).2
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h), eval_C] at ev
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h), ev, map_one]

theorem normalized_le (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    |(normalized d).eval x| ≤ 1 := by
  simpa only [(normalized_spec d).2, abs_one] using eigen_bound (normalized_spec d).1 hx

theorem sum_mode_weights (n : ℕ) :
    ∑ d ∈ range n, (2*(d:ℝ)+1) = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

variable {m D : ℕ} {L : ℝ[X] →ₗ[ℝ] ℝ} {R b : ℝ}

/-- Total weighted magnitude of the observed band. No low row is charged. -/
def residual (L : ℝ[X] →ₗ[ℝ] ℝ) (m D : ℕ) :=
  ∑ d ∈ Ico (m+1) (D+1), (2*(d:ℝ)+1) * |L (normalized d)|

theorem residual_nonneg (L : ℝ[X] →ₗ[ℝ] ℝ) (m D : ℕ) : 0 ≤ residual L m D :=
  sum_nonneg fun _ _ => by positivity

theorem residual_le {ε : ℕ → ℝ}
    (rows : ∀ d, m < d → d ≤ D → |L (normalized d)| ≤ ε d) :
    residual L m D ≤ ∑ d ∈ Ico (m+1) (D+1), (2*(d:ℝ)+1) * ε d := by
  refine sum_le_sum fun d hd => ?_
  obtain ⟨lo, hi⟩ := mem_Ico.mp hd
  exact mul_le_mul_of_nonneg_left (rows d lo (by omega)) (by positivity)

/-- A certified reading includes both its magnitude and its uncertainty. -/
theorem reading_bound {reading error : ℕ → ℝ}
    (measured : ∀ d, m < d → d ≤ D → |L (normalized d) - reading d| ≤ error d) :
    residual L m D ≤ ∑ d ∈ Ico (m+1) (D+1), (2*(d:ℝ)+1) * (|reading d| + error d) := by
  apply residual_le (ε := fun d => |reading d| + error d)
  intro d lo hi
  have h := (abs_sub_abs_le_abs_sub _ _).trans (measured d lo hi)
  linarith

theorem mode_eval (L : ℝ[X] →ₗ[ℝ] ℝ) (d : ℕ) (a : ℝ) :
    (mode L d).eval a = (2*(d:ℝ)+1) * L (normalized d) * (normalized d).eval a := by
  have hp := (basis_spec d).2.2.1
  have ne := Meridian.Tail.pole_ne_zero hp (basis_spec d).2.1.ne_zero
  rw [mode, pair_apply, eigen_norm hp, normalized, map_smul, eval_smul, eval_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem density_tail (hm : m ≤ D) {a : ℝ} (ha : a ∈ Set.Icc (-1:ℝ) 1) :
    |(density L D - density L m).eval a| ≤ residual L m D := by
  rw [density, density, ← sum_range_add_sum_Ico _ (Nat.succ_le_succ hm),
    add_sub_cancel_left, eval_finsetSum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  have h := eigen_bound (normalized_spec d).1 ha
  rw [(normalized_spec d).2, abs_one] at h
  rw [mode_eval, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2*(d:ℝ)+1)]
  exact mul_le_of_le_one_right (by positivity) h

theorem mean_mono {p q : ℝ[X]}
    (le : ∀ a ∈ Set.Icc (-1:ℝ) 1, p.eval a ≤ q.eval a) : mean p ≤ mean q := by
  rw [mean_apply, mean_apply]
  exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (by norm_num)
    (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _) le) (by norm_num)

/-- A polynomial majorant for the absolute test gives a bound relative
to its uniform mean. The measurement functional itself need not be positive. -/
theorem transfer (hm : m ≤ D) (budget : residual L m D ≤ R)
    {g F : ℝ[X]} (dg : g.natDegree ≤ D)
    (majorant : ∀ a ∈ Set.Icc (-1:ℝ) 1, |g.eval a| ≤ F.eval a) :
    |L g - mean (g * density L m)| ≤ R * mean F := by
  have eq : L g = mean (g * density L D) := by rw [mean_apply, density_exact L D g dg]
  rw [eq, ← map_sub, ← mul_sub, ← smul_eq_mul R, ← map_smul]
  have point (a : ℝ) (ha : a ∈ Set.Icc (-1:ℝ) 1) :
      |(g*(density L D - density L m)).eval a| ≤ (R • F).eval a := by
    rw [eval_mul, abs_mul, eval_smul, smul_eq_mul, mul_comm R]
    exact mul_le_mul (majorant a ha) ((density_tail hm ha).trans budget)
      (abs_nonneg _) ((abs_nonneg _).trans (majorant a ha))
  refine abs_le.mpr ⟨?_, mean_mono fun a ha => (abs_le.mp (point a ha)).2⟩
  rw [← map_neg]
  exact mean_mono fun a ha => by rw [eval_neg]; exact (abs_le.mp (point a ha)).1

theorem square_error (hm : m ≤ D) (budget : residual L m D ≤ R)
    (f : ℝ[X]) (hf : 2*f.natDegree ≤ D) :
    |L (f^2) - mean (f^2*density L m)| ≤ R * mean (f^2) :=
  transfer hm budget (natDegree_pow_le.trans hf) fun a _ => by
    rw [eval_pow, abs_of_nonneg (sq_nonneg _)]

theorem localized_error (hm : m ≤ D) (budget : residual L m D ≤ R) (b : ℝ)
    (f : ℝ[X]) (hf : 2*f.natDegree+1 ≤ D) :
    |L ((C b-X)*f^2) - mean ((C b-X)*f^2*density L m)| ≤ (1+|b|)*R * mean (f^2) := by
  have dx : (C b-X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have df : (f^2).natDegree ≤ 2*f.natDegree := natDegree_pow_le
  rw [mul_comm (1+|b|), mul_assoc R, ← smul_eq_mul (1+|b|), ← map_smul]
  refine transfer hm budget (natDegree_mul_le.trans (by omega)) fun a ha => ?_
  rw [eval_mul, eval_sub, eval_C, eval_X, eval_pow, abs_mul,
    abs_of_nonneg (sq_nonneg (f.eval a)), eval_smul, eval_pow, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [abs_le.mpr ha]))
    (sq_nonneg _)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
