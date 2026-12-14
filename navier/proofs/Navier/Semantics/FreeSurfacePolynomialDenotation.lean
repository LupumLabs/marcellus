import Navier.Semantics.FreeSurfacePolynomial
import Navier.Semantics.FreeSurfacePrimitive

/-! Exact polynomial denotation in the complete vertical L² space.
The forward and backward primitives act on the whole polynomial, not retained tests. -/

namespace Navier.Semantics.FreeSurfacePolynomialDenotation

open Polynomial MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

noncomputable section

def toL2 (p : Polynomial ℝ) : L2 :=
  (continuous_memLp p.continuous).toLp (fun s => p.eval s)

theorem toL2_coe (p : Polynomial ℝ) : toL2 p =ᵐ[unitMeasure] fun s => p.eval s :=
  (continuous_memLp p.continuous).coeFn_toLp

theorem toL2_zero : toL2 0 = 0 := by
  apply Lp.ext
  filter_upwards [toL2_coe 0, Lp.coeFn_zero ℝ (2 : ENNReal) unitMeasure] with s hp hz
  simp only [hp, hz, Polynomial.eval_zero, Pi.zero_apply]

theorem toL2_add (p q : Polynomial ℝ) : toL2 (p + q) = toL2 p + toL2 q := by
  apply Lp.ext
  filter_upwards [toL2_coe (p + q), toL2_coe p, toL2_coe q,
    Lp.coeFn_add (toL2 p) (toL2 q)] with s ha hp hq hs
  simp only [ha, hs, Pi.add_apply, hp, hq, Polynomial.eval_add]

theorem toL2_smul (a : ℝ) (p : Polynomial ℝ) : toL2 (a • p) = a • toL2 p := by
  apply Lp.ext
  filter_upwards [toL2_coe (a • p), toL2_coe p, Lp.coeFn_smul a (toL2 p)] with s ha hp hs
  simp only [ha, hs, Pi.smul_apply, smul_eq_mul, hp, Polynomial.eval_smul]

theorem toL2_neg (p : Polynomial ℝ) : toL2 (-p) = -toL2 p := by
  simpa only [neg_one_smul] using toL2_smul (-1) p

theorem toL2_sub (p q : Polynomial ℝ) : toL2 (p - q) = toL2 p - toL2 q := by
  simp only [sub_eq_add_neg, toL2_add, toL2_neg]

theorem toL2_C (a : ℝ) : toL2 (C a) = a • one := by
  apply Lp.ext
  filter_upwards [toL2_coe (C a), one_coe, Lp.coeFn_smul a one] with s hp h1 hs
  simp only [hp, hs, Pi.smul_apply, smul_eq_mul, h1, mul_one, Polynomial.eval_C]

def forward (p : Polynomial ℝ) : Polynomial ℝ :=
  p.sum fun n a => monomial (n + 1) (a / (n + 1))

theorem forward_add (p q : Polynomial ℝ) : forward (p + q) = forward p + forward q := by
  exact Polynomial.sum_add_index p q _ (by simp) (by intros; simp [add_div, map_add])

theorem forward_monomial (n : ℕ) (a : ℝ) :
    forward (monomial n a) = monomial (n + 1) (a / (n + 1)) := by
  simp [forward]

theorem forward_eval (p : Polynomial ℝ) (s : ℝ) :
    (forward p).eval s = ∫ x in (0 : ℝ)..s, p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [forward_add, Polynomial.eval_add, hp, hq]
    symm
    simpa only [Polynomial.eval_add] using
      intervalIntegral.integral_add (μ := volume) (p.continuous.intervalIntegrable 0 s)
        (q.continuous.intervalIntegrable 0 s)
  | monomial n a =>
    simp only [forward_monomial, Polynomial.eval_monomial]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
    ring

theorem primitive_toL2 (p : Polynomial ℝ) {s : ℝ} (inside : s ∈ Icc (0 : ℝ) 1) :
    primitive (toL2 p) s = (forward p).eval s := by
  rw [primitive_eq_interval _ inside, forward_eval]
  apply intervalIntegral.integral_congr_ae_restrict
  have subset : uIoc (0 : ℝ) s ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le inside.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl inside.2)
  exact ae_mono (Measure.restrict_mono subset le_rfl) (toL2_coe p)

theorem K_toL2 (p : Polynomial ℝ) : K (toL2 p) = toL2 (forward p) := by
  apply Lp.ext
  filter_upwards [K_coe (toL2 p), toL2_coe (forward p),
    ae_restrict_mem measurableSet_Icc] with s hk hp hs
  rw [hk, hp, primitive_toL2 p hs]

theorem trace_toL2 (p : Polynomial ℝ) : trace (toL2 p) = (forward p).eval 1 := by
  rw [trace_primitive, primitive_toL2 p (by norm_num)]

def backward (p : Polynomial ℝ) : Polynomial ℝ := C ((forward p).eval 1) - forward p

theorem Kstar_toL2 (p : Polynomial ℝ) : Kstar (toL2 p) = toL2 (backward p) := by
  rw [backward, toL2_sub, toL2_C, ← K_toL2, ← trace_toL2]
  rfl

theorem inner_toL2 (p q : Polynomial ℝ) :
    inner ℝ (toL2 p) (toL2 q) = (forward (p * q)).eval 1 := by
  rw [toL2, toL2, FreeSurfaceVertical.inner_toLp, unitIntegral_eq_interval, forward_eval]
  congr 1
  funext s
  exact Polynomial.eval_mul.symm

theorem toL2_norm_sq (p : Polynomial ℝ) :
    ‖toL2 p‖ ^ 2 = (forward (p ^ 2)).eval 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_toL2, pow_two]

def rational (p : Polynomial ℚ) : L2 := toL2 (p.map (algebraMap ℚ ℝ))

theorem rational_zero : rational 0 = 0 := by
  rw [rational, Polynomial.map_zero, toL2_zero]

theorem rational_add (p q : Polynomial ℚ) : rational (p + q) = rational p + rational q := by
  rw [rational, Polynomial.map_add, toL2_add]
  rfl

theorem rational_sub (p q : Polynomial ℚ) : rational (p - q) = rational p - rational q := by
  rw [rational, Polynomial.map_sub, toL2_sub]
  rfl

theorem rational_smul (a : ℚ) (p : Polynomial ℚ) : rational (a • p) = (a : ℝ) • rational p := by
  rw [rational, Polynomial.map_smul, toL2_smul]
  have cast : (algebraMap ℚ ℝ) a = (a : ℝ) := map_ratCast _ a
  rw [cast]
  rfl

theorem rational_inner (p q : Polynomial ℚ) :
    inner ℝ (rational p) (rational q) = (FreeSurfacePolynomial.moment (p * q) : ℝ) := by
  rw [rational, rational, toL2, toL2, FreeSurfaceVertical.inner_toLp,
    unitIntegral_eq_interval, ← FreeSurfacePolynomial.integral_eval (p * q)]
  congr 1
  funext s
  simp only [Polynomial.map_mul, Polynomial.eval_mul]

theorem rational_norm_sq (p : Polynomial ℚ) :
    ‖rational p‖ ^ 2 = (FreeSurfacePolynomial.moment (p ^ 2) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, rational_inner, pow_two]

def forwardRat (p : Polynomial ℚ) : Polynomial ℚ :=
  p.sum fun n a => monomial (n + 1) (a / (n + 1))

theorem forwardRat_add (p q : Polynomial ℚ) : forwardRat (p + q) = forwardRat p + forwardRat q := by
  exact Polynomial.sum_add_index p q _ (by simp) (by intros; simp [add_div, map_add])

theorem forwardRat_monomial (n : ℕ) (a : ℚ) :
    forwardRat (monomial n a) = monomial (n + 1) (a / (n + 1)) := by
  simp [forwardRat]

theorem forwardRat_zero : forwardRat 0 = 0 := by simp [forwardRat]

theorem forwardRat_smul (a : ℚ) (p : Polynomial ℚ) : forwardRat (a • p) = a • forwardRat p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [smul_add, forwardRat_add, hp, hq]
  | monomial n b =>
    rw [Polynomial.smul_monomial, forwardRat_monomial, forwardRat_monomial, Polynomial.smul_monomial]
    congr 1
    simp only [smul_eq_mul]
    ring

theorem forwardRat_neg (p : Polynomial ℚ) : forwardRat (-p) = -forwardRat p := by
  simpa only [neg_one_smul] using forwardRat_smul (-1) p

theorem forwardRat_sub (p q : Polynomial ℚ) : forwardRat (p - q) = forwardRat p - forwardRat q := by
  simp only [sub_eq_add_neg, forwardRat_add, forwardRat_neg]

theorem forwardRat_C (a : ℚ) : forwardRat (C a) = monomial 1 a := by
  simpa only [Polynomial.monomial_zero_left, Nat.cast_zero, zero_add, div_one] using forwardRat_monomial 0 a

theorem forwardRat_one : forwardRat 1 = monomial 1 1 := forwardRat_C 1

theorem moment_monomial (n : ℕ) (a : ℚ) :
    FreeSurfacePolynomial.moment (monomial n a) = a / (n + 1) := by
  simp [FreeSurfacePolynomial.moment]

theorem moment_C (a : ℚ) : FreeSurfacePolynomial.moment (C a) = a := by
  simpa only [Polynomial.monomial_zero_left, Nat.cast_zero, zero_add, div_one] using moment_monomial 0 a

theorem moment_zero : FreeSurfacePolynomial.moment 0 = 0 := by simp [FreeSurfacePolynomial.moment]

theorem moment_one : FreeSurfacePolynomial.moment 1 = 1 := moment_C 1

theorem moment_smul (a : ℚ) (p : Polynomial ℚ) :
    FreeSurfacePolynomial.moment (a • p) = a * FreeSurfacePolynomial.moment p := by
  change (a • p).sum (fun n b => b / (n + 1)) = a • p.sum (fun n b => b / (n + 1))
  rw [Polynomial.sum_smul_index _ _ _ (by intros; simp), Polynomial.smul_sum]
  congr 1
  funext n b
  simp only [smul_eq_mul]
  ring

theorem moment_neg (p : Polynomial ℚ) : FreeSurfacePolynomial.moment (-p) = -FreeSurfacePolynomial.moment p := by
  simpa only [neg_one_smul, neg_one_mul] using moment_smul (-1) p

theorem moment_sub (p q : Polynomial ℚ) :
    FreeSurfacePolynomial.moment (p - q) = FreeSurfacePolynomial.moment p - FreeSurfacePolynomial.moment q := by
  simp only [sub_eq_add_neg, FreeSurfacePolynomial.moment_add, moment_neg]

theorem forward_map (p : Polynomial ℚ) :
    forward (p.map (algebraMap ℚ ℝ)) = (forwardRat p).map (algebraMap ℚ ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, forward_add, forwardRat_add, hp, hq]
  | monomial n a => simp [forward_monomial, forwardRat_monomial]

def backwardRat (p : Polynomial ℚ) : Polynomial ℚ := C ((forwardRat p).eval 1) - forwardRat p

theorem backward_map (p : Polynomial ℚ) :
    backward (p.map (algebraMap ℚ ℝ)) = (backwardRat p).map (algebraMap ℚ ℝ) := by
  simp only [backward, backwardRat, forward_map, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.eval_map, Polynomial.eval₂_at_one]

theorem K_rational (p : Polynomial ℚ) : K (rational p) = rational (forwardRat p) := by
  rw [rational, K_toL2, forward_map]
  rfl

theorem Kstar_rational (p : Polynomial ℚ) : Kstar (rational p) = rational (backwardRat p) := by
  rw [rational, Kstar_toL2, backward_map]
  rfl

theorem chart_curvature (words : FreeSurfacePolynomial.Words) :
    toL2 (FreeSurfacePolynomial.realPolynomial words).derivative.derivative =
      (FreeSurfacePolynomial.profile words).secondL2 := rfl

end
end Navier.Semantics.FreeSurfacePolynomialDenotation
