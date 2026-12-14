import Mhd.Hall.Reversal.Companion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Rational reference norms and conversion of a terminal field ball into loss. -/

namespace Mhd.HallReversal

theorem exp_neg_one_le : Real.exp (-1) ≤ 368 / 1000 :=
  Real.exp_neg_one_lt_d9.le.trans (by norm_num)

theorem abruptState_norm (ω t : ℝ) : ‖abruptState ω t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [abruptState, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, neg_sq, one_pow, Real.cos_sq_add_sin_sq]

theorem criticalState_norm_zero (ω : ℝ) : ‖criticalState ω 0‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [criticalState]

/-- Only the small remainder after extracting three factors of exp(-1) needs a
Taylor bound. Four terms suffice at both rational endpoints. -/
private theorem exp_neg_pi_bounds :
    0.0432 ≤ Real.exp (-Real.pi) ∧ Real.exp (-Real.pi) ≤ 0.04325 := by
  have hlo : 0.8679 ≤ Real.exp (3 - Real.pi) := by
    refine le_trans (b := Real.exp (-0.1416)) ?_
      (Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d4]))
    have h := (abs_le.mp (Real.exp_bound (x := -0.1416) (by norm_num) (n := 4)
      (by norm_num))).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hhi : Real.exp (3 - Real.pi) ≤ 0.8681 := by
    refine le_trans (b := Real.exp (-0.1415))
      (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d4])) ?_
    have h := (abs_le.mp (Real.exp_bound (x := -0.1415) (by norm_num) (n := 4)
      (by norm_num))).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  rw [show -Real.pi = ↑(3 : ℕ) * (-1 : ℝ) + (3 - Real.pi) by norm_num; ring,
    Real.exp_add, Real.exp_nat_mul]
  constructor
  · grw [← hlo, ← Real.exp_neg_one_gt_d9]
    norm_num
  · grw [hhi, Real.exp_neg_one_lt_d9]
    norm_num

theorem criticalState_norm_quarter {ω t : ℝ} (hphase : ω * t = Real.pi / 2) :
    626 / 1000 ≤ ‖criticalState ω t‖ ∧ ‖criticalState ω t‖ ≤ 627 / 1000 := by
  have hs := criticalState_loss ω t
  rw [← (criticalState_flow ω).loss, criticalState_norm_zero, one_pow, hphase,
    show -2 * ω * t = -Real.pi by linarith only [hphase]] at hs
  obtain ⟨hlo, hhi⟩ := exp_neg_pi_bounds
  rw [← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 626 / 1000) (norm_nonneg _),
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 627 / 1000),
    sub_right_inj.mp hs]
  constructor
  · grw [← hlo, ← Real.pi_gt_d4]
    norm_num
  · grw [hhi, Real.pi_lt_d4]
    norm_num

/-- Intersect the reverse triangle bounds with the contractive norm range before
squaring. The radius may exceed the reference norm. -/
theorem terminal_loss_bounds {X : Type*} [NormedAddCommGroup X]
    {v w : X} {qlo qhi b : ℝ} (hv : ‖v‖ ≤ 1) (hlo : qlo ≤ ‖w‖) (hhi : ‖w‖ ≤ qhi)
    (hb : ‖v - w‖ ≤ b) :
    1 - min 1 (qhi + b) ^ 2 ≤ 1 - ‖v‖ ^ 2 ∧
    1 - ‖v‖ ^ 2 ≤ 1 - max 0 (qlo - b) ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp ((abs_norm_sub_norm_le v w).trans hb)
  have hmin : ‖v‖ ≤ min 1 (qhi + b) := le_min hv (by linarith)
  have hmax : max 0 (qlo - b) ≤ ‖v‖ := max_le (norm_nonneg _) (by linarith)
  exact ⟨sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hmin 2) _,
    sub_le_sub_left (pow_le_pow_left₀ (le_max_left _ _) hmax 2) _⟩

/-- With frequency unknown, even identical terminal visible amplitudes from
identical incident data are consistent with zero loss or over 60% loss. -/
theorem visible_terminal_ambiguity :
    ∃ ω : ℝ, 0 < ω ∧
      abruptState ω 0 = criticalState (Real.pi / 2) 0 ∧
      abruptState ω 1 0 = criticalState (Real.pi / 2) 1 0 ∧
      1 - ‖abruptState ω 1‖ ^ 2 = 0 ∧
      3 / 5 < 1 - ‖criticalState (Real.pi / 2) 1‖ ^ 2 := by
  let c := (1 + Real.pi / 2) * Real.exp (-(Real.pi / 2))
  have hc : c < 1 := by
    unfold c
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _), add_comm]
    exact Real.add_one_lt_exp (by positivity)
  refine ⟨Real.arccos c, Real.arccos_pos.mpr hc, by simp [abruptState, criticalState], ?_,
    by rw [abruptState_norm, one_pow, sub_self], ?_⟩
  · have hc₀ : 0 ≤ c := by unfold c; positivity
    have hcos := Real.cos_arccos ((show (-1 : ℝ) ≤ 0 by norm_num).trans hc₀) hc.le
    simp only [abruptState, criticalState, Matrix.cons_val_zero, mul_one, hcos, c]
  · have hn := (criticalState_norm_quarter (mul_one (Real.pi / 2))).2
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2]

end Mhd.HallReversal
