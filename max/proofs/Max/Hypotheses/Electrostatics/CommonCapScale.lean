import Max.Hypotheses.Electrostatics.CommonCapWeighted
import Max.Hypotheses.Electrostatics.CommonCapKernel
import Max.Hypotheses.Electrostatics.CommonCapTaylor

/-! # A degree bound from a Taylor coefficient at a variable scale -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Finset

variable {μ : ℝ[X] →ₗ[ℝ] ℝ} {D m : ℕ} {h R : ℝ}

/-- The approximating density f can have arbitrarily high degree. Only its
moments through D must agree with the positive outer functional. The order
m is measured in the coordinate (1-x)/R. -/
theorem scaled_cap_bound {f : ℝ[X]} (hh : 0 < h) (hu : h ≤ 1)
    (hr : 0 < R) (tiny : h/R ≤ 1 / (2:ℝ)^64) (hm : 4 ≤ m)
    (outer : ∀ p : ℝ[X], (∀ x ∈ Set.Icc (-1:ℝ) (1-h), 0 ≤ p.eval x) → 0 ≤ μ p)
    (repr : ∀ p : ℝ[X], p.natDegree ≤ D → μ p = mean (p*f))
    (total : ∀ x ∈ Set.Icc (-1:ℝ) 1, |f.eval x| ≤ 128)
    (large : ∃ i ≤ m, 1 ≤ (2:ℝ)^m * |(f.comp (1-C R*X)).coeff i|)
    (coef : ∀ j, |(f.comp (1-C R*X)).coeff j| ≤ 128 * (8:ℝ)^j) :
    (D:ℝ)*Real.sqrt h < 340*m := by
  obtain ⟨H, degree, kernel, big⟩ := cap_kernel hh hu
  obtain ⟨p, i, M, deg, hi, mass, scale, small, error⟩ :=
    scaled_taylor hh hr tiny (by omega) total large coef kernel
  have lower := cap_weighted_energy hh hu (by omega) deg hi mass scale big
  let L := H^(10*(2*m))
  have dl : L.natDegree ≤ 10*(2*m)*H.natDegree := natDegree_pow_le
  have pos (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) (1-h)) : 0 ≤ L.eval x := by
    unfold L
    rw [eval_pow]
    exact pow_nonneg (kernel x ⟨hx.1, by linarith [hx.2]⟩).1 _
  have budget : D < 2*H.natDegree + 2*m + 2*(10*(2*m)*H.natDegree) := by
    by_contra! fits
    have dp : (p*L).natDegree ≤ p.natDegree + L.natDegree := natDegree_mul_le
    have upper := weighted_energy (H := H) (A := p*L) outer repr (by omega) pos small error
    exact lower.not_ge (upper.trans (mul_le_mul_of_nonneg_left (kernel_mass hh kernel)
      (by positivity)))
  have d : (D:ℝ) < 2*H.natDegree + 2*(m:ℝ) + 2*(10*(2*(m:ℝ))*H.natDegree) := by
    exact_mod_cast budget
  have hm' : 4 ≤ (m:ℝ) := by exact_mod_cast hm
  linarith only [mul_lt_mul_of_pos_right d (Real.sqrt_pos.mpr hh), degree,
    mul_le_mul_of_nonneg_left degree (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hu) (Nat.cast_nonneg m), hm']

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
