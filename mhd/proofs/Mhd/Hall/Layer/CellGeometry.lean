import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Cell averages and samples on a circuit

The field is the continuous representative. Its increments are integrals
of a square integrable velocity in the physical coordinate.
-/

noncomputable section

namespace Mhd.HallLayer.Cell

open MeasureTheory

structure PeriodicH1 (L : ℝ) (f v : ℝ → ℂ) : Prop where
  continuous : Continuous f
  periodic : Function.Periodic f L
  velocity : Function.Periodic v L
  integrable : ∀ a b, IntervalIntegrable v volume a b
  square : ∀ a b, IntervalIntegrable (fun x ↦ ‖v x‖ ^ 2) volume a b
  increment : ∀ a b, f b - f a = ∫ x in a..b, v x

def samples (N : ℕ) (ε : ℝ) (f : ℝ → ℂ) (i : Fin N) : ℂ :=
  f (i.val * ε)

def averages (N : ℕ) (ε : ℝ) (f : ℝ → ℂ) (i : Fin N) : ℂ :=
  ε⁻¹ • ∫ x in (i.val : ℝ) * ε..((i.val : ℝ) + 1) * ε, f x

theorem sum_cells (N : ℕ) (ε : ℝ) {g : ℝ → ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) :
    (∑ i : Fin N, ∫ x in (i.val : ℝ) * ε..((i.val : ℝ) + 1) * ε, g x) =
      ∫ x in (0 : ℝ)..N * ε, g x := by
  simpa only [← Fin.sum_univ_eq_sum_range, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul]
    using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun i : ℕ ↦ (i : ℝ) * ε) (n := N) (fun _ _ ↦ hg _ _)

variable {N : ℕ} {ε L a b : ℝ} {f v : ℝ → ℂ}

theorem average_pythagoras (hε : 0 < ε) (hf : Continuous f) (i : Fin N) (z : ℂ) :
    (∫ x in (i.val : ℝ) * ε..((i.val : ℝ) + 1) * ε, ‖z - f x‖ ^ 2) =
      ε * ‖z - averages N ε f i‖ ^ 2 +
        ∫ x in (i.val : ℝ) * ε..((i.val : ℝ) + 1) * ε, ‖averages N ε f i - f x‖ ^ 2 := by
  let a : ℝ := i.val * ε
  let b : ℝ := ((i.val : ℝ) + 1) * ε
  let m := averages N ε f i
  let T := innerSL ℝ (z - m)
  have width : b - a = ε := by unfold a b; ring
  have hc : Continuous (fun x ↦ m - f x) := continuous_const.sub hf
  have hm : (∫ x in a..b, m - f x) = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const, width, show m = ε⁻¹ • ∫ x in a..b, f x from rfl,
      smul_inv_smul₀ hε.ne', sub_self]
  have hx (x : ℝ) : ‖z - f x‖ ^ 2 =
      ‖z - m‖ ^ 2 + 2 * T (m - f x) + ‖m - f x‖ ^ 2 := by
    rw [← sub_add_sub_cancel z m (f x), norm_add_sq_real]
    rfl
  have ht : IntervalIntegrable (fun x ↦ 2 * T (m - f x)) volume a b :=
    ((T.continuous.comp hc).intervalIntegrable a b).const_mul _
  simp_rw [hx]
  rw [intervalIntegral.integral_add (IntervalIntegrable.add intervalIntegrable_const ht)
    ((hc.norm.pow 2).intervalIntegrable _ _), intervalIntegral.integral_add intervalIntegrable_const ht,
    intervalIntegral.integral_const, width, smul_eq_mul, intervalIntegral.integral_const_mul,
    T.intervalIntegral_comp_comm (hc.intervalIntegrable _ _), hm, map_zero, mul_zero, add_zero]

namespace PeriodicH1

/-- Cauchy-Schwarz for the velocity on one interval, including zero length. -/
theorem increment_le (h : PeriodicH1 L f v) (hab : a ≤ b) :
    ‖f b - f a‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖v x‖ ^ 2 := by
  rcases hab.eq_or_lt with rfl | lt
  · simp
  let M := ∫ x in a..b, ‖v x‖
  have hm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := v) hab
  rw [h.increment]
  refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans ?_
  have hs := (h.square a b).const_mul ((b - a) ^ 2)
  have hi := intervalIntegral.integral_mono hab
    ((h.integrable a b).norm.const_mul (2 * (b - a) * M))
    (hs.add (intervalIntegrable_const (c := M ^ 2)))
    (fun x ↦ by dsimp; linarith only [sq_nonneg ((b - a) * ‖v x‖ - M)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hs intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hi
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  unfold M at hi
  linarith only [hi]

private theorem endpoint_le (h : PeriodicH1 L f v) (hab : a ≤ b) :
    (∫ x in a..b, ‖f a - f x‖ ^ 2) ≤ (b - a) ^ 2 / 2 * ∫ x in a..b, ‖v x‖ ^ 2 := by
  let E := ∫ x in a..b, ‖v x‖ ^ 2
  have hi : Continuous (fun x ↦ ‖f a - f x‖ ^ 2) :=
    (continuous_const.sub h.continuous).norm.pow _
  have hj : Continuous (fun x : ℝ ↦ x - a) := continuous_id.sub continuous_const
  calc
    _ ≤ ∫ x in a..b, (x - a) * E := by
      refine intervalIntegral.integral_mono_on hab (hi.intervalIntegrable _ _)
        ((hj.intervalIntegrable _ _).mul_const E) fun x hx ↦ ?_
      rw [norm_sub_rev]
      exact (h.increment_le hx.1).trans (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (h.square _ _))
        (sub_nonneg.mpr hx.1))
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
        ((continuous_id' : Continuous (fun x : ℝ ↦ x)).intervalIntegrable _ _)
        intervalIntegrable_const, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      unfold E
      ring

/-- The two errors share one budget, by orthogonality on each cell. -/
theorem samples_projection_le (h : PeriodicH1 (N * ε) f v) (hε : 0 < ε) :
    ε * (∑ i, ‖samples N ε f i - averages N ε f i‖ ^ 2) +
      (∑ i : Fin N, ∫ x in (i.val : ℝ) * ε..((i.val : ℝ) + 1) * ε,
        ‖averages N ε f i - f x‖ ^ 2) ≤
      ε ^ 2 / 2 * ∫ x in (0 : ℝ)..N * ε, ‖v x‖ ^ 2 := by
  rw [← sum_cells N ε h.square, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← average_pythagoras hε h.continuous i]
  have hw : ((i.val : ℝ) + 1) * ε - (i.val : ℝ) * ε = ε := by ring
  have hi := h.endpoint_le (sub_nonneg.mp (hε.le.trans_eq hw.symm))
  rw [hw] at hi
  exact hi

theorem samples_le (h : PeriodicH1 (N * ε) f v) (hε : 0 < ε) :
    ε * (∑ i, ‖samples N ε f i - averages N ε f i‖ ^ 2) ≤
      ε ^ 2 / 2 * ∫ x in (0 : ℝ)..N * ε, ‖v x‖ ^ 2 := by
  refine (le_add_of_nonneg_right ?_).trans (h.samples_projection_le hε)
  exact Finset.sum_nonneg fun i _ ↦ intervalIntegral.integral_nonneg
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le)
    (fun _ _ ↦ sq_nonneg _)

theorem projection_le (h : PeriodicH1 (N * ε) f v) (hε : 0 < ε) :
    (∑ i : Fin N, ∫ x in (i.val : ℝ) * ε..((i.val : ℝ) + 1) * ε,
      ‖averages N ε f i - f x‖ ^ 2) ≤
      ε ^ 2 / 2 * ∫ x in (0 : ℝ)..N * ε, ‖v x‖ ^ 2 :=
  (le_add_of_nonneg_left (mul_nonneg hε.le
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans (h.samples_projection_le hε)

end PeriodicH1

end Mhd.HallLayer.Cell
