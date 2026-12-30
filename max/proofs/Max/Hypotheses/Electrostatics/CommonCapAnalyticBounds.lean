import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Cauchy and Bernstein ellipse estimates for real polynomials -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Metric Finset
open scoped ComplexConjugate

theorem norm_aeval_real (p : ℝ[X]) (x : ℝ) : ‖aeval (x : ℂ) p‖ = |p.eval x| := by
  change ‖aeval (algebraMap ℝ ℂ x) p‖ = _
  rw [aeval_algebraMap_apply_eq_algebraMap_eval]
  exact Complex.norm_real _

/-- Cauchy's estimate at the origin, expressed in terms of polynomial coefficients. -/
theorem abs_coeff_mul_pow_le {p : ℝ[X]} {R B : ℝ} (hR : 0 < R)
    (hp : ∀ z : ℂ, ‖z‖ = R → ‖aeval z p‖ ≤ B) (i : ℕ) : |p.coeff i| * R ^ i ≤ B := by
  have hi : iteratedDeriv i (fun z : ℂ => aeval z p) =
      fun z : ℂ => aeval z (derivative^[i] p) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      exact funext fun _ => Polynomial.deriv_aeval _
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) i hR
    p.differentiable_aeval.diffContOnCl (fun z hz => hp z (mem_sphere_zero_iff_norm.mp hz))
  simp only [hi] at h
  rw [← coeff_zero_eq_aeval_zero', coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, le_div_iff₀ (pow_pos hR i)] at h
  change ‖((↑i.factorial * p.coeff i : ℝ) : ℂ)‖ * R ^ i ≤ _ at h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast, mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < i.factorial)).mp h

private theorem exists_joukowski (z : ℂ) :
    ∃ u : ℂ, u ≠ 0 ∧ ‖u‖ ≤ 1 ∧ (u ^ 2 + 1) / (2 * u) = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z^2 - 1) zero_lt_two
  have prod : (z + w) * (z - w) = 1 := by linear_combination -hw
  obtain ⟨hp, hm⟩ := mul_ne_zero_iff.mp (prod ▸ one_ne_zero : (z + w) * (z - w) ≠ 0)
  rcases le_or_gt ‖z + w‖ 1 with h | h
  · refine ⟨z + w, hp, h, (div_eq_iff (mul_ne_zero two_ne_zero hp)).2 ?_⟩
    linear_combination hw
  · refine ⟨z - w, hm, ?_, (div_eq_iff (mul_ne_zero two_ne_zero hm)).2 ?_⟩
    · have ht := congrArg norm prod
      rw [norm_mul, norm_one] at ht
      nlinarith [norm_nonneg (z - w)]
    · linear_combination hw

private theorem joukowski_radii {u : ℂ} (hu : u ≠ 0) :
    ‖(u ^ 2 + 1) / (2 * u) - 1‖ + ‖(u ^ 2 + 1) / (2 * u) + 1‖ = ‖u‖ + ‖u‖⁻¹ := by
  rw [show (u ^ 2 + 1) / (2 * u) - 1 = (u - 1)^2 / (2 * u) by field_simp; ring,
    show (u ^ 2 + 1) / (2 * u) + 1 = (u + 1)^2 / (2 * u) by field_simp; ring,
    norm_div, norm_div, norm_pow, norm_pow, norm_mul, Complex.norm_ofNat,
    ← add_div, add_comm (‖u - 1‖ ^ 2), parallelogram_law_with_norm ℂ, norm_one]
  have : 0 < ‖u‖ := norm_pos_iff.mpr hu
  field_simp

private theorem inv_le_ellipse {r ρ : ℝ} (hr : 0 < r) (hρ : 1 < ρ)
    (h : r + r⁻¹ ≤ ρ + ρ⁻¹) : r⁻¹ ≤ ρ := by
  by_contra! bad
  have hρ' : 0 < ρ := by linarith
  have h₁ : r < 1 := by
    simpa using (lt_inv_comm₀ one_pos hr).mp (hρ.trans bad)
  have h₂ : ρ * r < 1 := (lt_div_iff₀ hr).mp (by simpa [one_div] using bad)
  field_simp at h
  nlinarith [mul_pos (sub_pos.mpr (h₁.trans hρ)) (sub_pos.mpr h₂)]

/-- The Joukowski substitution maps the unit circle to the real interval.
Multiplication by the degree power cancels its pole at zero. -/
theorem norm_aeval_le_ellipse {p : ℝ[X]} {d : ℕ} {B ρ : ℝ} {z : ℂ} (hd : p.natDegree ≤ d)
    (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ B) (hρ : 1 < ρ)
    (hz : ‖z - 1‖ + ‖z + 1‖ ≤ ρ + ρ⁻¹) : ‖aeval z p‖ ≤ B * ρ ^ d := by
  let F (u : ℂ) := ∑ i ∈ range (d+1),
    (p.coeff i : ℂ) * u ^ (d-i) * ((u ^ 2 + 1) / 2)^i
  have hF : Differentiable ℂ F := by
    unfold F
    fun_prop
  have eq (u : ℂ) (hu : u ≠ 0) : F u = u ^ d * aeval ((u ^ 2 + 1) / (2 * u)) p := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Complex.real_smul, ← div_div, div_pow _ u, ← pow_sub_mul_pow u hid]
    field_simp
  have bound (u : ℂ) (hu : u ∈ frontier (ball (0 : ℂ) 1)) : ‖F u‖ ≤ B := by
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hu
    have hu' : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    have hconj : u * conj u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    have hr : (u^2 + 1) / (2 * u) = (u.re : ℂ) := by
      have h := Complex.add_conj u
      push_cast at h
      apply (div_eq_iff (mul_ne_zero two_ne_zero hu')).2
      linear_combination u * h - hconj
    rw [eq u hu', norm_mul, norm_pow, hu, one_pow, one_mul, hr, norm_aeval_real]
    exact hp u.re (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hu))
  obtain ⟨u, hu, hnorm, rfl⟩ := exists_joukowski z
  rw [joukowski_radii hu] at hz
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hF.diffContOnCl bound (z := u) (by rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff])
  rw [eq u hu, norm_mul, norm_pow] at h
  have hpos := norm_pos_iff.mpr hu
  have hB := (mul_nonneg (pow_nonneg hpos.le d) (norm_nonneg _)).trans h
  calc
    _ ≤ B * (‖u‖⁻¹) ^ d := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos d), mul_comm]
      exact h
    _ ≤ B * ρ ^ d := by gcongr; exact inv_le_ellipse hpos hρ hz

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
