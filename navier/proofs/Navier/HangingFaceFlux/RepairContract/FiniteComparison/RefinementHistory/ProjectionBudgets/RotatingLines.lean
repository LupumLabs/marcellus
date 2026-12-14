import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory.ProjectionBudgets.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Successive orthogonal projections in the real plane. Traversing a half-turn by
`n` equal angular steps returns to the initial line with opposite orientation. The
sum of squared least-change losses is at most `π²/n`. The observed row and starting
vector are fixed as the history length varies. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.RotatingLines

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Unit vector giving an oriented representative of a real line. -/
def direction (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

theorem direction_inner (s t : ℝ) :
    inner ℝ (direction s) (direction t) = Real.cos (s - t) := by
  simp [direction, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub, mul_comm]

@[simp] theorem direction_norm (θ : ℝ) : ‖direction θ‖ = 1 := by
  have h := direction_inner θ θ
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h
  nlinarith only [h, norm_nonneg (direction θ)]

/-- Exact state after `k` projections with angular step `δ`. -/
def state (δ : ℝ) (k : ℕ) : Plane := Real.cos δ ^ k • direction (k * δ)

@[simp] theorem state_zero (δ : ℝ) : state δ 0 = direction 0 := by simp [state]

/-- Each transition is the orthogonal projection onto the next line. -/
theorem state_step (δ : ℝ) (k : ℕ) :
    state δ (k + 1) = (ℝ ∙ direction ((k + 1 : ℕ) * δ)).starProjection (state δ k) := by
  rw [Submodule.starProjection_singleton, direction_norm, state, state,
    real_inner_smul_right, direction_inner]
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left,
    one_pow, RCLike.ofReal_one, div_one, pow_succ]

/-- The squared change budget equals the loss of squared norm from the unit start. -/
theorem squaredLoss_eq (δ : ℝ) (n : ℕ) :
    squaredLoss (state δ) n = 1 - (Real.cos δ ^ n) ^ 2 := by
  have h := common_field_energy (fun i : ℕ => ℝ ∙ direction ((i + 1 : ℕ) * δ))
    (fun _ => 0) (state δ) 0 (fun i => by simp)
    (fun i => by simpa [affineMinimizer] using state_step δ i) n
  rw [sub_zero, sub_zero, state_zero, direction_norm, one_pow] at h
  simp only [state, norm_smul, Real.norm_eq_abs, direction_norm, mul_one, sq_abs] at h
  linarith only [h]

private theorem amplitude_lower (δ : ℝ) (n : ℕ) :
    1 - n * δ ^ 2 / 2 ≤ Real.cos δ ^ n := by
  have h := one_add_mul_sub_le_pow (Real.neg_one_le_cos δ) n
  have hc := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := δ))
    (Nat.cast_nonneg (α := ℝ) n)
  linarith only [h, hc]

/-- Both the loss and the terminal signed observation have explicit rates. -/
theorem halfTurn_bounds {n : ℕ} (hn : n ≠ 0) :
    squaredLoss (state (Real.pi / n)) n ≤ Real.pi ^ 2 / n ∧
      inner ℝ (direction 0) (state (Real.pi / n) n) ≤ -1 + Real.pi ^ 2 / n / 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h := amplitude_lower (Real.pi / n) n
  have hcancel : (n : ℝ) * (Real.pi / n) ^ 2 = Real.pi ^ 2 / n := by field_simp
  rw [hcancel] at h
  constructor
  · rw [squaredLoss_eq]
    nlinarith only [h, sq_nonneg (Real.cos (Real.pi / n) ^ n - 1)]
  · rw [state, real_inner_smul_right, direction_inner, show (n : ℝ) * (Real.pi / n) = Real.pi by field_simp,
      zero_sub, Real.cos_neg, Real.cos_pi]
    linarith only [h]

/-- Any displacement factor valid for this half-turn grows at least on the order
of the square root of the number of lines as the angular spacing shrinks. -/
theorem halfTurn_factor_lower {n : ℕ} (large : Real.pi ^ 2 ≤ (n : ℝ)) {C : ℝ}
    (bound : let x := state (Real.pi / n)
      ‖x 0 - x n‖ ^ 2 ≤ C ^ 2 * squaredLoss x n) :
    (9 / 4 : ℝ) * n ≤ C ^ 2 * Real.pi ^ 2 := by
  have hn : 0 < (n : ℝ) := (sq_pos_of_pos Real.pi_pos).trans_le large
  have hn0 : n ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨loss, finalRow⟩ := halfTurn_bounds hn0
  let x := state (Real.pi / n)
  have row0 : inner ℝ (direction 0) (x 0) = 1 := by simp [x]
  have drift := real_inner_le_norm (direction 0) (x 0 - x n)
  rw [inner_sub_right, row0, direction_norm, one_mul] at drift
  change inner ℝ (direction 0) (x n) ≤ _ at finalRow
  have drop : (3 / 2 : ℝ) ≤ ‖x 0 - x n‖ := by
    linarith only [drift, finalRow, (div_le_one hn).2 large]
  have endpoint : (9 / 4 : ℝ) ≤ ‖x 0 - x n‖ ^ 2 := by
    calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := (sq_le_sq₀ (by norm_num) (norm_nonneg _)).2 drop
  have h := endpoint.trans (bound.trans (mul_le_mul_of_nonneg_left loss (sq_nonneg C)))
  rw [← mul_div_assoc] at h
  exact (le_div_iff₀ hn).mp h

private theorem halfTurn_line {n : ℕ} (hn : n ≠ 0) :
    (ℝ ∙ direction (n * (Real.pi / n))) = ℝ ∙ direction 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have opposite : direction Real.pi = (-1 : ℝ) • direction 0 := by
    ext i
    fin_cases i <;> simp [direction]
  rw [show (n : ℝ) * (Real.pi / n) = Real.pi by field_simp, opposite,
    Submodule.span_singleton_smul_eq (by norm_num : IsUnit (-1 : ℝ))]

/-- Arbitrarily small squared loss can reverse one fixed signed row from one unit
of initial margin to below `−1/2`. Every step uses a closed line and the last line
equals the starting line. -/
theorem arbitrarily_small_loss_sign_reversal (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (v x : ℕ → Plane),
      x 0 = direction 0 ∧ inner ℝ (direction 0) (x 0) = 1 ∧
      (∀ i, ‖v i‖ = 1 ∧ IsClosed (↑(ℝ ∙ v i) : Set Plane)) ∧
      (ℝ ∙ v n) = ℝ ∙ v 0 ∧
      (∀ i, x (i + 1) = (ℝ ∙ v (i + 1)).starProjection (x i)) ∧
      squaredLoss x n < ε ∧ inner ℝ (direction 0) (x n) < -(1 / 2 : ℝ) := by
  have hmin : 0 < min ε 1 := lt_min hε zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (Real.pi ^ 2 / min ε 1))
  have hn' : 0 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hn0 : n ≠ 0 := by exact_mod_cast hn'.ne'
  have hratio : Real.pi ^ 2 / n < min ε 1 := by
    apply (div_lt_iff₀ hn').2
    rw [mul_comm]
    exact (div_lt_iff₀ hmin).1 ((le_max_right _ _).trans_lt hn)
  obtain ⟨loss, obs⟩ := halfTurn_bounds hn0
  refine ⟨n, fun i => direction (i * (Real.pi / n)), state (Real.pi / n), state_zero _, ?_,
    fun i => ⟨direction_norm _, Submodule.closed_of_finiteDimensional _⟩, ?_, state_step _, ?_, ?_⟩
  · simp
  · simpa only [Nat.cast_zero, zero_mul] using halfTurn_line hn0
  · exact loss.trans_lt (hratio.trans_le (min_le_left _ _))
  · linarith only [obs, hratio.trans_le (min_le_right _ _)]

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets.RotatingLines
