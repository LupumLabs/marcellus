import Max.Whitney.WhitneyReturnRuns
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! # Closing arbitrary run depths by a metric switch budget -/

namespace Max.WhitneyReturnRuns

set_option autoImplicit false

section Norm

variable {V : Visit → Type*} [∀ visit, NormedAddCommGroup (V visit)]

theorem Runs.norm_apply_le (transfer : Transfer V) (q : ℝ) (hq : 0 ≤ q)
    (edge : ∀ target source (x : V source), ‖transfer target source x‖ ≤ ‖x‖)
    (switch : ∀ (bridge : Bridge) p (x : V (.outer p)),
      ‖bridge.apply transfer p x‖ ≤ q * ‖x‖)
    {p : Peripheral} (runs : Runs p) (x : V (.outer p)) :
    ‖runs.apply transfer x‖ ≤ q ^ runs.switches * ‖x‖ := by
  have power_bound (p : Peripheral) (n : Nat) (z : V (.outer p)) :
      ‖(excursion transfer p)^[n] z‖ ≤ ‖z‖ := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (edge _ _ _).trans ((edge _ _ _).trans ih)
  induction runs with
  | last n =>
    simpa only [Runs.apply, Runs.switches, pow_zero, one_mul] using
      (edge .center (.outer _) _).trans (power_bound _ n x)
  | @next p n bridge rest ih =>
    change ‖rest.apply transfer (bridge.apply transfer p ((excursion transfer p)^[n] x))‖ ≤
      q ^ (rest.switches + 1) * ‖x‖
    have hb := (switch bridge p _).trans (mul_le_mul_of_nonneg_left (power_bound p n x) hq)
    calc
      _ ≤ q ^ rest.switches * ‖bridge.apply transfer p ((excursion transfer p)^[n] x)‖ := ih _
      _ ≤ q ^ rest.switches * (q * ‖x‖) := mul_le_mul_of_nonneg_left hb (pow_nonneg hq _)
      _ = _ := by rw [pow_succ, mul_assoc]

theorem Runs.norm_return_le (transfer : Transfer V) (q : ℝ) (hq : 0 ≤ q)
    (edge : ∀ target source (x : V source), ‖transfer target source x‖ ≤ ‖x‖)
    (switch : ∀ (bridge : Bridge) p (x : V (.outer p)),
      ‖bridge.apply transfer p x‖ ≤ q * ‖x‖)
    {p : Peripheral} (runs : Runs p) (x : V .center) :
    ‖runs.apply transfer (transfer (.outer p) .center x)‖ ≤ q ^ runs.switches * ‖x‖ :=
  (runs.norm_apply_le transfer q hq edge switch _).trans
    (mul_le_mul_of_nonneg_left (edge _ _ _) (pow_nonneg hq _))

end Norm

section Gain

variable {E : Type*} [NormedAddCommGroup E]

theorem loss_pos_of_norm_le {x y : E} {r : ℝ} (hr : r < 1)
    (bound : ‖y‖ ≤ r * ‖x‖) (hx : x ≠ 0) :
    0 < ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  have hlt := bound.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) hr)
  exact sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg y) (norm_nonneg x)).mpr hlt)

/-- This squared coefficient uses the full difference of endpoint squared norms. -/
theorem gain_of_norm_le {x y : E} [Module ℝ E] {read : E →ₗ[ℝ] ℝ} {η r : ℝ}
    (hη : 0 ≤ η) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (dual : ∀ z, |read z| ≤ η * ‖z‖) (bound : ‖y‖ ≤ r * ‖x‖) :
    (read y - read x) ^ 2 ≤ ((1 + r) / (1 - r) * η ^ 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  have total : ‖y - x‖ ≤ (1 + r) * ‖x‖ := calc
    _ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
    _ ≤ r * ‖x‖ + ‖x‖ := add_le_add_left bound _
    _ = _ := by ring
  have read_bound : |read y - read x| ≤ η * ((1 + r) * ‖x‖) := by
    rw [← map_sub]
    exact (dual _).trans (mul_le_mul_of_nonneg_left total hη)
  have loss_bound : (1 - r ^ 2) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
    have squared := pow_le_pow_left₀ (norm_nonneg y) bound 2
    rw [mul_pow] at squared
    linarith
  have den : 0 < 1 - r := sub_pos.mpr hr₁
  have num : 0 ≤ 1 + r := by positivity
  calc
    _ = |read y - read x| ^ 2 := (sq_abs _).symm
    _ ≤ (η * ((1 + r) * ‖x‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) read_bound _
    _ = ((1 + r) / (1 - r) * η ^ 2) * ((1 - r ^ 2) * ‖x‖ ^ 2) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left loss_bound (by positivity)

/-- A scalar return multiplying by `-r` attains the bound using only the norm constraint. -/
theorem scalar_gain_sharp {r : ℝ} (hr : r < 1) :
    ((-r) - 1) ^ 2 = ((1 + r) / (1 - r)) * (1 - (-r) ^ 2) := by
  have den : 1 - r ≠ 0 := (sub_pos.mpr hr).ne'
  field_simp
  ring

/-- Ten switches suffice at the discarded benchmark threshold. -/
theorem gain_of_ten_switches
    {V : Visit → Type*} [∀ visit, NormedAddCommGroup (V visit)] [Module ℝ (V .center)]
    (transfer : Transfer V)
    (edge : ∀ target source (x : V source), ‖transfer target source x‖ ≤ ‖x‖)
    (switch : ∀ (bridge : Bridge) p (x : V (.outer p)),
      ‖bridge.apply transfer p x‖ ≤ (10 / 13 : ℝ) * ‖x‖)
    {read : V .center →ₗ[ℝ] ℝ} {η : ℝ} (hη : 0 ≤ η)
    (dual : ∀ z, |read z| ≤ η * ‖z‖)
    {p : Peripheral} (runs : Runs p) (hs : 10 ≤ runs.switches) (x : V .center) :
    let y := runs.apply transfer (transfer (.outer p) .center x)
    (read y - read x) ^ 2 ≤ (12033 / 10285 * η ^ 2) * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
  intro y
  have bound := runs.norm_return_le transfer (10 / 13) (by norm_num) edge switch x
  let r : ℝ := (10 / 13) ^ 10
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have depth : (10 / 13 : ℝ) ^ runs.switches ≤ r := by
    obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le hs
    rw [eq, pow_add]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
  have bound' : ‖y‖ ≤ r * ‖x‖ :=
    bound.trans (mul_le_mul_of_nonneg_right depth (norm_nonneg _))
  have loss : 0 ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
    apply sub_nonneg.mpr
    apply pow_le_pow_left₀ (norm_nonneg y)
    exact bound'.trans (mul_le_of_le_one_left (norm_nonneg x) hr₁.le)
  have numeric : (1 + r) / (1 - r) ≤ 12033 / 10285 := by norm_num [r]
  exact (gain_of_norm_le hη hr₀ hr₁ dual bound').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right numeric (sq_nonneg η)) loss)

end Gain

end Max.WhitneyReturnRuns
