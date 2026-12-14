import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp

/-!
# Residual transport for polynomial orbits

For an approximation to x′ = -B x, transport the residual by Q(s) from
time s to the endpoint. The same argument handles a rescaled clock,
an adjoint flow and a scalar weight absorbed into Q.
-/

namespace Navier.Analysis.PolynomialTransport

open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E} {T K : ℝ}

theorem transport (ht : 0 ≤ T) (d : ∀ t, HasDerivAt Q (Q t * B) t)
    (cap : ∀ t ∈ Set.Icc 0 T, ‖Q t‖ ≤ K)
    {p dp : ℝ → E} {q dq : ℝ → ℝ}
    (hp : ∀ t, HasDerivAt p (dp t) t) (hq : ∀ t, HasDerivAt q (dq t) t)
    (zero : q 0 = 0)
    (residual : ∀ t ∈ Set.Icc 0 T, ‖dp t + B (p t)‖ ≤ dq t) :
    ‖Q T (p T) - Q 0 (p 0)‖ ≤ K * q T := by
  let F (t : ℝ) := Q t (p t)
  have diff (t : ℝ) : HasDerivAt F (Q t (dp t + B (p t))) t := by
    refine ((d t).clm_apply (hp t)).congr_deriv ?_
    simp [map_add, mul_apply_eq_comp, add_comm]
  have est : ∀ ⦃t⦄, t ∈ Set.Icc 0 T → ‖F t - F 0‖ ≤ K * q t := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ => ((diff t).sub_const (F 0)).continuousAt.continuousWithinAt)
      (fun t _ => ((diff t).sub_const (F 0)).hasDerivWithinAt)
      (by simp [zero]) (fun t => (hq t).const_mul K) ?_
    intro t h
    have mem : t ∈ Set.Icc 0 T := ⟨h.1, h.2.le⟩
    exact ((Q t).le_of_opNorm_le (cap t mem) _).trans
      (mul_le_mul_of_nonneg_left (residual t mem) ((norm_nonneg _).trans (cap t mem)))
  exact est (Set.right_mem_Icc.mpr ht)

/-- The zero sentinel closes the derivative sum. The j = n residual
still charges the full action on the last coefficient. -/
theorem polynomial (ht : 0 ≤ T) (d : ∀ t, HasDerivAt Q (Q t * B) t)
    (cap : ∀ t ∈ Set.Icc 0 T, ‖Q t‖ ≤ K)
    {n : ℕ} {c : ℕ → E} {r : ℕ → ℝ} (stop : c (n + 1) = 0)
    (coeff : ∀ j ≤ n, ‖((j : ℝ) + 1) • c (j + 1) + B (c j)‖ ≤ r j) :
    ‖Q T (∑ j ∈ Finset.range (n + 1), T ^ j • c j) - Q 0 (c 0)‖ ≤
      K * ∑ j ∈ Finset.range (n + 1), T ^ (j + 1) * (r j / (j + 1 : ℝ)) := by
  let I := Finset.range (n + 1)
  let p (u : ℝ) := ∑ j ∈ I, u ^ j • c j
  let dp (u : ℝ) := ∑ j ∈ I, u ^ j • (((j : ℝ) + 1) • c (j + 1))
  let q (u : ℝ) := ∑ j ∈ I, u ^ (j + 1) * (r j / (j + 1 : ℝ))
  let dq (u : ℝ) := ∑ j ∈ I, u ^ j * r j
  have shift (u : ℝ) : p u = (∑ j ∈ I, u ^ (j + 1) • c (j + 1)) + c 0 := by
    have h := Finset.sum_range_succ' (fun j => u ^ j • c j) (n + 1)
    rw [Finset.sum_range_succ, stop, smul_zero, add_zero, pow_zero, one_smul] at h
    exact h
  have hp (u : ℝ) : HasDerivAt p (dp u) u := by
    rw [funext shift]
    apply HasDerivAt.add_const
    apply HasDerivAt.fun_sum
    intro j _
    refine (((hasDerivAt_id' u).pow (j + 1)).smul_const (c (j + 1))).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, one_mul, smul_smul, mul_comm]
  have hq (u : ℝ) : HasDerivAt q (dq u) u := by
    apply HasDerivAt.fun_sum
    intro j _
    refine (((hasDerivAt_id' u).pow (j + 1)).mul_const (r j / (j + 1 : ℝ))).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one]
    field_simp
  have res (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
      ‖dp u + B (p u)‖ ≤ dq u := by
    simp only [p, dp, dq, map_sum, ← Finset.sum_add_distrib, map_smul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [← smul_add, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hu.1 j)]
    exact mul_le_mul_of_nonneg_left (coeff j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      (pow_nonneg hu.1 _)
  have bound := transport ht d cap hp hq (by simp [q]) res
  have first : p 0 = c 0 := by simp [shift]
  rw [first] at bound
  exact bound

end
end Navier.Analysis.PolynomialTransport

/-- info: 'Navier.Analysis.PolynomialTransport.transport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PolynomialTransport.transport

/-- info: 'Navier.Analysis.PolynomialTransport.polynomial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PolynomialTransport.polynomial
