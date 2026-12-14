import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! # Sign tests for a latitude residual

A connected negative set supplies two linear factors. Multiplying by the
annihilator itself avoids counting or factoring its real roots. The same
test works with the nonnegative latitude weight of a real Fourier mode.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude

set_option autoImplicit false

open Polynomial Set MeasureTheory
open scoped Topology

variable {W B : ℝ → ℝ} {β : ℝ} {p : ℝ[X]} {j l : ℕ}

/-- Only the strict superlevel at the mass threshold is needed. -/
theorem residual_interval (hβ : 0 < β)
    (shape : OrdConnected {t : ℝ | t ∈ Icc (-1) 1 ∧ 1 / β < B t}) :
    OrdConnected {t : ℝ | t ∈ Icc (-1) 1 ∧ 1 - β * B t < 0} := by
  simpa only [sub_neg, div_lt_iff₀ hβ, mul_comm β] using shape

/-- The roots are the ends of the negative set, even if an end is a pole.
For an empty negative set the constant multiplier suffices. -/
theorem sign_multiplier
    (shape : OrdConnected {t : ℝ | t ∈ Icc (-1) 1 ∧ W t < 0}) :
    ∃ h : ℝ[X], h ≠ 0 ∧ h.natDegree ≤ 2 ∧ ∀ t ∈ Icc (-1) 1, 0 ≤ h.eval t * W t := by
  let s := {t : ℝ | t ∈ Icc (-1) 1 ∧ W t < 0}
  by_cases hs : s.Nonempty
  · have lo : BddBelow s := ⟨-1, fun _ hx => hx.1.1⟩
    have hi : BddAbove s := ⟨1, fun _ hx => hx.1.2⟩
    refine ⟨(X - C (sInf s)) * (X - C (sSup s)),
      mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_mul_le.trans (by simp), fun t ht => ?_⟩
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rcases lt_or_ge (W t) 0 with neg | nonneg
    · have mem : t ∈ s := ⟨ht, neg⟩
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (csInf_le lo mem)) (sub_nonpos.mpr (le_csSup hi mem))) neg.le
    apply mul_nonneg _ nonneg
    have bounds := csInf_le_csSup hs lo hi
    rcases le_or_gt t (sInf s) with left | left
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr left)
        (sub_nonpos.mpr (left.trans bounds))
    rcases le_or_gt (sSup s) t with right | right
    · exact mul_nonneg (sub_nonneg.mpr left.le) (sub_nonneg.mpr right)
    obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt hs left
    obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup hs right
    exact (nonneg.not_gt (shape.out hx hy (show t ∈ Icc x y from ⟨hxt.le, hty.le⟩)).2).elim
  · refine ⟨1, one_ne_zero, by simp, fun t ht => ?_⟩
    rw [eval_one, one_mul]
    exact le_of_not_gt fun neg => hs ⟨t, ht, neg⟩

theorem exists_ne_of_integral_ne (mass : (∫ t in (-1 : ℝ)..1, W t) ≠ 0) :
    ∃ t ∈ Ioo (-1) 1, W t ≠ 0 := by
  by_contra! h
  apply mass
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero h

/-- A nonzero polynomial cannot vanish throughout a neighborhood on which
the continuous density stays nonzero. -/
theorem exists_nonzero_product (cont : ContinuousOn W (Icc (-1) 1))
    (ne : ∃ t ∈ Ioo (-1) 1, W t ≠ 0) (hp : p ≠ 0) :
    ∃ t ∈ Ioo (-1) 1, p.eval t * W t ≠ 0 := by
  obtain ⟨x, hx, hw⟩ := ne
  have inside : Ioo (-1 : ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have c : ContinuousAt W x :=
    (cont _ (Ioo_subset_Icc_self hx)).continuousAt
      (Filter.mem_of_superset inside Ioo_subset_Icc_self)
  by_contra! h
  apply hp
  apply p.eq_of_infinite_eval_eq 0
  apply infinite_of_mem_nhds x
  filter_upwards [inside, c.eventually_ne hw] with t ht ht'
  rw [eval_zero]
  exact (mul_eq_zero.mp (h t ht)).resolve_right ht'

/-- The real coefficient test at any longitude frequency, including zero.
The test consumes at most two extra degrees in the height variable. -/
theorem positive_mode_test (cont : ContinuousOn W (Icc (-1) 1))
    (ne : ∃ t ∈ Ioo (-1) 1, W t ≠ 0)
    (shape : OrdConnected {t : ℝ | t ∈ Icc (-1) 1 ∧ W t < 0})
    (hp : p ≠ 0) (l : ℕ) :
    ∃ h : ℝ[X], h.natDegree ≤ 2 ∧
      0 < ∫ t in (-1 : ℝ)..1, (p.eval t)^2 * h.eval t * (1 - t^2)^l * W t := by
  obtain ⟨h, hne, deg, sign⟩ := sign_multiplier shape
  refine ⟨h, deg, intervalIntegral.integral_pos (by norm_num) ?_ ?_ ?_⟩
  · exact (((p.continuousOn.pow 2).mul h.continuousOn).mul
      ((continuousOn_const.sub (continuousOn_id.pow 2)).pow l)).mul cont
  · intro t ht
    have mem := Ioc_subset_Icc_self ht
    have wt : 0 ≤ 1 - t ^ 2 := by nlinarith [mem.1, mem.2]
    rw [mul_right_comm _ ((1 - t ^ 2) ^ l), mul_assoc _ (h.eval t)]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sign _ mem)) (pow_nonneg wt _)
  · obtain ⟨t, ht, hn⟩ := exists_nonzero_product cont ne (mul_ne_zero hp hne)
    rw [eval_mul, mul_assoc] at hn
    have mem := Ioo_subset_Icc_self ht
    have wt : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    refine ⟨t, mem, ?_⟩
    rw [mul_right_comm _ ((1 - t ^ 2) ^ l), mul_assoc _ (h.eval t)]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero (left_ne_zero_of_mul hn))
      ((sign _ mem).lt_of_ne (right_ne_zero_of_mul hn).symm)) (pow_pos wt _)

/-- Truncated orthogonality already forces every real coefficient to vanish
at the cutoff `2*j + 2`, independently of the frequency. -/
theorem mode_eq_zero (cont : ContinuousOn W (Icc (-1) 1))
    (ne : ∃ t ∈ Ioo (-1) 1, W t ≠ 0)
    (shape : OrdConnected {t : ℝ | t ∈ Icc (-1) 1 ∧ W t < 0})
    (deg : p.natDegree + l ≤ j)
    (orth : ∀ q : ℝ[X], q.natDegree + l ≤ j + 2 →
      (∫ t in (-1 : ℝ)..1, p.eval t * q.eval t * (1 - t^2)^l * W t) = 0) :
    p = 0 := by
  by_contra hp
  obtain ⟨h, dh, pos⟩ := positive_mode_test cont ne shape hp l
  have bound : (p * h).natDegree ≤ p.natDegree + h.natDegree := natDegree_mul_le
  have zero := orth (p * h) (by omega)
  simp only [eval_mul, ← mul_assoc, ← sq] at zero
  exact pos.ne' zero

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude
