import Max.Hypotheses.PolyMax.Realization.Weighted.Read
import Max.Hypotheses.PolyMax.Realization.Kernel

/-! # Replacing the vanishing mass output by a divided remainder

Write `y = a (a - 2 re z)`. Multiplying the expansion of `(1+y)^(-1/2)`
by the weight and summing gives zero, since the original signs sum to
zero. Away from a = 0 the remaining term is a linear function of the
weighted data. At zero it detects the next Fourier mode.
-/

namespace Max.Hypotheses.PolyMax.Realization.Weighted

open Finset Complex Topology Filter Polynomial

set_option autoImplicit false
noncomputable section

variable {D L : ℕ}

def weight (a : ℝ) (z : ℂ) := Real.sqrt (1 - 2*a*z.re + a^2) / Real.sqrt (1-a^2)

def charges (a : ℝ) (p : Fin (2*L) → ℂ) (i : Fin (2*L)) :=
  Fourier.sign i * weight a (p i)

def remainder (D : ℕ) (a : ℝ) (z : ℂ) :=
  (a - 2*z.re)^(D+1) * Kernel.residual (D+1) (a * (a - 2*z.re))

def divided (D : ℕ) (a : ℝ) (p : Fin (2*L) → ℂ) : Data D :=
  (∑ i, charges a p i * remainder D a (p i), (data D p (charges a p)).2)

private def low (D : ℕ) (a : ℝ) : Data D →L[ℝ] ℝ :=
  let Q := derivative (Kernel.primitive (D+1))
  ∑ n ∈ range (Q.natDegree+1), (2 * Q.coeff n * a^n) • read D a n 0

private theorem low_eval {p : Fin (2*L) → ℂ} (unit : ∀ i, ‖p i‖ = 1)
    (w : Fin (2*L) → ℝ) (a : ℝ) :
    low D a (data D p w) = ∑ i, w i *
      (2 * (derivative (Kernel.primitive (D+1))).eval (a * (a - 2*(p i).re))) := by
  let Q := derivative (Kernel.primitive (D+1))
  have deg : Q.natDegree ≤ D :=
    (natDegree_derivative_le ..).trans
      ((Nat.sub_le_sub_right (Kernel.degree (D+1)) 1).trans (by omega))
  change (∑ n ∈ range (Q.natDegree+1), (2 * Q.coeff n * a^n) • read D a n 0) _ =
    ∑ i, w i * (2 * Q.eval _)
  rw [_root_.sum_apply]
  simp only [eval_eq_sum_range, Finset.mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.mp hn
  rw [smul_apply, smul_eq_mul, read_eval unit w a n 0 (by omega), Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_zero, one_re, mul_pow]
  ring

def convertData (D : ℕ) (a : ℝ) : Data D →L[ℝ] Data D :=
  ((-(a^(D+1))⁻¹) • low D a).prod (ContinuousLinearMap.snd ℝ _ _)

private theorem uniform (D : ℕ) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ z : ℂ, ‖z‖ = 1 →
      weight a z * (2 * (derivative (Kernel.primitive (D+1))).eval (a*(a-2*z.re)) +
        a^(D+1) * remainder D a z) = (Real.sqrt (1-a^2))⁻¹ := by
  obtain ⟨δ,hδ,small⟩ := Metric.eventually_nhds_iff.mp
    ((Kernel.reciprocal (D+1)).and (show ∀ᶠ y in 𝓝 (0:ℝ), 0 < 1 + y from
      (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds (by norm_num))))
  have close : ∀ᶠ a in 𝓝 (0:ℝ), |a| * (|a| + 2) < δ :=
    (show ContinuousAt (fun a : ℝ => |a| * (|a| + 2)) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [close] with a ha z hz
  have bound : dist (a * (a - 2*z.re)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg a)) ha
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ))]
    linarith [abs_re_le_norm z]
  obtain ⟨recip, pos⟩ := small bound
  rw [weight, remainder, show 1 - 2*a*z.re + a^2 = 1 + a * (a-2*z.re) by ring,
    ← mul_assoc (a^(D+1)), ← mul_pow, ← recip, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr pos).ne', one_mul]

theorem factor (D L : ℕ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p : Fin (2*L) → ℂ, (∀ i, ‖p i‖ = 1) →
      convertData D a (data D p (charges a p)) = divided D a p := by
  filter_upwards [(uniform D).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with a eq pos p unit
  refine Prod.ext ?_ rfl
  change -(a^(D+1))⁻¹ * low D a (data D p (charges a p)) =
    ∑ i, charges a p i * remainder D a (p i)
  rw [low_eval unit]
  have ne := pow_ne_zero (D+1) (show 0 < a from pos).ne'
  apply mul_left_cancel₀ ne
  rw [← mul_assoc, mul_neg, mul_inv_cancel₀ ne, neg_one_mul, neg_eq_iff_add_eq_zero,
    Finset.mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ i : Fin (2*L), Fourier.sign i * (Real.sqrt (1-a^2))⁻¹ := by
      refine sum_congr rfl fun i _ => ?_
      rw [← eq (p i) (unit i), charges]
      ring
    _ = 0 := by rw [← sum_mul, Fourier.sign_sum, zero_mul]

end
end Max.Hypotheses.PolyMax.Realization.Weighted
