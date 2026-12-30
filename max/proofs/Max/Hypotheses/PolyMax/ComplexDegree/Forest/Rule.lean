import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Twist

/-! # A parity and growth rule for vanishing complex moments -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Forest

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Moments

variable {n D : ℕ} {p : Fin n → Space} {h : Bounded (Lift.system p) D}
  {a : Fin n → ℂ} {m d : Fin n → ℕ} {F : Lift.Point n → ℂ}

/-- The charge exponent d clears the sign of a denominator of multiplicity m.
Strict inequality at each coordinate removes even the possible double pole. -/
structure Allowance (m d : Fin n → ℕ) : Prop where
  parity : ∀ i, (-1:ℂ)^m i = (-1:ℂ)^d i
  clear : ∀ i, m i < 2*d i
  total : ∑ i, d i < 2*n

private theorem trace_growth (na : ∀ i, a i ≠ 0) {C : ℝ} (hc : 0 ≤ C)
    (le : ∀ z, Lift.system p a z = 0 →
      ‖F z‖^2 * ∏ i, ‖a i‖^m i ≤ C * ‖a‖^(∑ i, m i)) :
    ‖trace h F a‖^2 * ∏ i, ‖a i‖^m i ≤ (D:ℝ)^2 * C * ‖a‖^(∑ i, m i) := by
  let u := ∏ i, ‖a i‖^m i
  let B := C * ‖a‖^(∑ i, m i)
  have pu : 0 < u := prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (na i)) _
  have pn : 0 ≤ B := mul_nonneg hc (by positivity)
  have each : ∀ z ∈ h.fiber a, ‖F z‖ ≤ Real.sqrt (B/u) := fun z hz =>
    Real.le_sqrt_of_sq_le ((le_div_iff₀ pu).mpr (le z ((h.mem).mp hz).root))
  have sum : ‖trace h F a‖ ≤ D * Real.sqrt (B/u) := by
    refine (norm_sum_le_of_le _ each).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card a) (Real.sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) sum 2) pu.le).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (div_nonneg pn pu.le),mul_assoc,div_mul_cancel₀ _ pu.ne',mul_assoc]

/-- A separate charge bound at every label suffices, even for repeated
radii. No expansion into individual analytic branches is needed at zero. -/
theorem trace_zero (ha : a ∈ locus h) (budget : Allowance m d)
    (an : ∀ a z, Lift.system p a z = 0 → AnalyticAt ℂ F z)
    (par : ∀ i z, F (Lift.sign (switch i) z) = (-1)^m i * F z)
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ b : Fin n → ℂ, (∀ i, b i ≠ 0) →
      ∀ z, Lift.system p b z = 0 → ‖F z‖^2 * ∏ i, ‖b i‖^m i ≤ C * ‖b‖^(∑ i, m i)) :
    trace h F a = 0 := by
  let e (i) := 2*d i - (m i + 1)
  have bal (i) : 2*d i = m i + e i + 1 := by
    unfold e
    have := budget.clear i
    omega
  have low : (∑ i, m i) + ∑ i, e i < 3*n := by
    have eq := sum_congr (s₁ := univ) rfl (fun i _ => bal i)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
      ← mul_sum] at eq
    have := budget.total
    omega
  refine twist_zero (d := d) ha.2 (zero_of_parity ha ?_ ?_
    (show 0 ≤ (D:ℝ)^2 * C by positivity) low ?_)
  · exact fun b i _ hbi => twist_analytic hbi.2
      (analytic_trace (h := h) (u := slice b i) an (Lift.vary p b i) hbi.1)
  · intro b hb i
    apply twist_even
    rw [trace_flip hb.1,trace,Finset.mul_sum,← budget.parity]
    exact sum_congr rfl fun z _ => par _ _
  exact fun b hb => twist_bound hb.2 bal (trace_growth hb.2 hc (bound b hb.2))

end
end Max.Hypotheses.PolyMax.ComplexDegree.Forest
