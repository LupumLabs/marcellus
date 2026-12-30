import Max.Hypotheses.Electrostatics.CommonCapPair

/-! # Weighted localization for a common cap

Using the same squared kernel in both outer tests scales the error
and the energy by the mass of the neighborhood of the pole.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial

/-- The kernel's height and decay give an integrable rational majorant
whose integral is at most twice the cap height. -/
theorem kernel_mass {H : ℝ[X]} {h : ℝ} (hh : 0 < h)
    (kernel : ∀ x ∈ Set.Icc (-1:ℝ) 1,
      0 ≤ H.eval x ∧ H.eval x ≤ 1 ∧ 32 * (1-x) * H.eval x ≤ h) :
    mean (H^2) ≤ h := by
  let g (x : ℝ) := 2*h^2 / (h+1-x)^2
  let G (x : ℝ) := 2*h^2 / (h+1-x)
  have den (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : 0 < h+1-x := by
    linarith [hx.2]
  have major (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : (H^2).eval x ≤ g x := by
    obtain ⟨lo, hi, decay⟩ := kernel x hx
    have bound : H.eval x * (h+1-x) ≤ 33/32*h := by
      linarith only [decay, mul_le_mul_of_nonneg_left hi hh.le]
    unfold g
    rw [eval_pow, le_div_iff₀ (pow_pos (den x hx) 2), ← mul_pow]
    refine (pow_le_pow_left₀ (mul_nonneg lo (den x hx).le) bound 2).trans ?_
    linarith only [sq_nonneg h]
  have ne (x : ℝ) (hx : x ∈ Set.uIcc (-1:ℝ) 1) : h+1-x ≠ 0 := by
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
    exact (den x hx).ne'
  have integrable : IntervalIntegrable g MeasureTheory.volume (-1) 1 :=
    (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun x hx => pow_ne_zero 2 (ne x hx))).intervalIntegrable
  have deriv (x : ℝ) (hx : x ∈ Set.uIcc (-1:ℝ) 1) : HasDerivAt G (g x) x := by
    have hd := (hasDerivAt_const x (2*h^2)).div ((hasDerivAt_id' x).const_sub (h+1)) (ne x hx)
    rw [zero_mul, mul_neg, mul_one, zero_sub, neg_neg] at hd
    exact hd
  have integral := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    ((H^2).continuous.intervalIntegrable _ _) integrable major
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv integrable] at integral
  have top : G 1 = 2*h := by
    unfold G
    rw [add_sub_cancel_right]
    field_simp
  have bottom : 0 ≤ G (-1) :=
    div_nonneg (by positivity) (den (-1) (by norm_num)).le
  rw [mean_apply]
  linarith

/-- Two tests of the outer functional control a localized approximation.
The weight `H²` is charged to the degree budget only once. -/
theorem weighted_energy {μ : ℝ[X] →ₗ[ℝ] ℝ} {A L H f : ℝ[X]} {b s : ℝ} {D : ℕ}
    (outer : ∀ p : ℝ[X], (∀ x ∈ Set.Icc (-1:ℝ) b, 0 ≤ p.eval x) → 0 ≤ μ p)
    (repr : ∀ p : ℝ[X], p.natDegree ≤ D → μ p = mean (p*f))
    (budget : 2*H.natDegree + A.natDegree + L.natDegree ≤ D)
    (pos : ∀ t ∈ Set.Icc (-1:ℝ) b, 0 ≤ L.eval t)
    (small : ∀ t ∈ Set.Icc (-1:ℝ) b, A.eval t ≤ s)
    (error : ∀ t ∈ Set.Icc (-1:ℝ) 1, |(A - L*f).eval t| ≤ s) :
    mean ((A*H)^2) ≤ 2*s^2*mean (H^2) := by
  have dH : (H^2).natDegree ≤ 2*H.natDegree := natDegree_pow_le
  have dL : (H^2*L).natDegree ≤ 2*H.natDegree + L.natDegree :=
    natDegree_mul_le.trans (by omega)
  have cap := outer (s • (H^2*L) - A*(H^2*L)) (fun x hx => by
    rw [eval_sub, eval_mul, eval_smul, smul_eq_mul, ← sub_mul, eval_mul, eval_pow]
    exact mul_nonneg (sub_nonneg.mpr (small x hx)) (mul_nonneg (sq_nonneg _) (pos x hx)))
  rw [map_sub, map_smul, smul_eq_mul, repr (H^2*L) (by omega),
    repr (A*(H^2*L)) (natDegree_mul_le.trans (by omega))] at cap
  have bound : mean ((A*H)^2) ≤ mean ((2*s^2) • (H^2) +
      (2:ℝ) • (A*(H^2*L)*f) - (2*s) • (H^2*L*f)) := by
    apply mean_mono
    intro x hx
    have err := pow_le_pow_left₀ (abs_nonneg _) (error x hx) 2
    rw [sq_abs, eval_sub, eval_mul] at err
    simp only [eval_sub, eval_add, eval_smul, smul_eq_mul, eval_mul, eval_pow]
    linarith only [mul_le_mul_of_nonneg_right err (sq_nonneg (H.eval x)),
      sq_nonneg ((L.eval x * f.eval x - s) * H.eval x)]
  rw [map_sub, map_add, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at bound
  linarith

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
