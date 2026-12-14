import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Base Discrete Sector Obstruction (Benchmark C3)

Mechanizes the refutation of total semialgebraic ratio-ray invariants on
Benchmark C3 (`R(u, v) = (u - 2v)(u - 3v)`): scalar amplitude `c3R` is strictly
positive on all integer depths `(4^(-h), 4^(-j))` via two binary offset sectors,
terminal slack `c3Slack` is nonnegative across all positive integer depths, yet
fractional depth `(5/32, 1/16)` gives negative slack and any ratio set containing
a terminal ray `[M, ∞)` closed under `z ↦ z/4` must enter `(2, 3)`.
-/

namespace Max.Hypotheses.CoupledDynamics.DiscreteSectorObstruction

set_option autoImplicit false

noncomputable section

/-- Scalar amplitude `R(u, v) = (u - 2v)(u - 3v)` of Benchmark C3. -/
def c3R (u v : ℝ) : ℝ := (u - 2 * v) * (u - 3 * v)

/-- Exact quadratic slack `x^T H_1(W) x` of Benchmark C3. -/
def c3Slack (u v x0 x1 x2 : ℝ) : ℝ :=
  (x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x0) ^ 2 +
    (x0 + x1 + x2) ^ 2 * c3R u v * (744 - 190 * c3R u v) / 186 ^ 2

/-- Binary integer-depth sector proof: `c3R(4^(-h), 4^(-j)) > 0` for all `h, j : ℕ`. -/
theorem c3_all_integer_depths_pos (h j : ℕ) :
    0 < c3R ((1 / 4 : ℝ) ^ h) ((1 / 4 : ℝ) ^ j) := by
  unfold c3R
  rcases le_or_gt j h with hjh | hhj
  · -- Sector 1: `h >= j`, so `u = v * w` with `0 < w = (1/4)^(h-j) <= 1`.
    set k := h - j
    have hk : h = j + k := (Nat.add_sub_of_le hjh).symm
    have hv : (0 : ℝ) < (1 / 4 : ℝ) ^ j := by positivity
    have hw_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    have hw_le : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsplit : (1 / 4 : ℝ) ^ h = (1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ k := by
      rw [hk, pow_add]
    rw [hsplit]
    have hfac :
        ((1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ k - 2 * (1 / 4 : ℝ) ^ j) *
            ((1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ k - 3 * (1 / 4 : ℝ) ^ j) =
          ((1 / 4 : ℝ) ^ j) ^ 2 * (2 - (1 / 4 : ℝ) ^ k) * (3 - (1 / 4 : ℝ) ^ k) := by ring
    rw [hfac]
    have h2 : 0 < 2 - (1 / 4 : ℝ) ^ k := by linarith
    have h3 : 0 < 3 - (1 / 4 : ℝ) ^ k := by linarith
    positivity
  · -- Sector 2: `h < j`, so `v = u * (1/4) * w` with `0 < w = (1/4)^(j-h-1) <= 1`.
    set k := j - h - 1
    have hk : j = h + (k + 1) := by omega
    have hu : (0 : ℝ) < (1 / 4 : ℝ) ^ h := by positivity
    have hw_le : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsplit : (1 / 4 : ℝ) ^ j = (1 / 4 : ℝ) ^ h * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) := by
      rw [hk, pow_add, pow_succ']
    rw [hsplit]
    have hfac :
        ((1 / 4 : ℝ) ^ h - 2 * ((1 / 4 : ℝ) ^ h * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k))) *
            ((1 / 4 : ℝ) ^ h - 3 * ((1 / 4 : ℝ) ^ h * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k))) =
          ((1 / 4 : ℝ) ^ h) ^ 2 * (1 - (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k) *
            (1 - (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) := by ring
    rw [hfac]
    have h2 : 0 < 1 - (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by linarith
    have h3 : 0 < 1 - (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by linarith
    positivity

/-- Positive-depth terminal slack repair for Benchmark C3: for every `h >= 1`
and `j >= 1`, `0 < c3R(4^(-h), 4^(-j)) <= 7/16 < 744/190`, so `c3Slack >= 0`
for all `x0, x1, x2 : ℝ`. -/
theorem c3_all_positive_depths_slack_nonneg {h j : ℕ} (hh : 1 ≤ h) (hj : 1 ≤ j)
    (x0 x1 x2 : ℝ) :
    0 ≤ c3Slack ((1 / 4 : ℝ) ^ h) ((1 / 4 : ℝ) ^ j) x0 x1 x2 := by
  unfold c3Slack
  set u : ℝ := (1 / 4 : ℝ) ^ h
  set v : ℝ := (1 / 4 : ℝ) ^ j
  have hR_pos : 0 < c3R u v := c3_all_integer_depths_pos h j
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hv_pos : 0 < v := by dsimp [v]; positivity
  have hu_le : u ≤ 1 / 4 := by
    have hpow : (1 / 4 : ℝ) ^ h ≤ (1 / 4 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hh
    simpa [u] using hpow
  have hv_le : v ≤ 1 / 4 := by
    have hpow : (1 / 4 : ℝ) ^ j ≤ (1 / 4 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    simpa [v] using hpow
  have hR_le : c3R u v ≤ 7 / 16 := by
    unfold c3R
    have hprod : 0 ≤ u * v := mul_nonneg hu_pos.le hv_pos.le
    have hu2 : u ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    have hv2 : v ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h744 : 0 ≤ 744 - 190 * c3R u v := by linarith
  have hterm : 0 ≤ (x0 + x1 + x2) ^ 2 * c3R u v * (744 - 190 * c3R u v) / 186 ^ 2 := by
    positivity
  nlinarith [sq_nonneg (x0 - x1), sq_nonneg (x1 - x2), sq_nonneg (x2 - x0)]

/-- Exact fractional-depth counterexample for Benchmark C3 at `(u, v) = (5/32, 1/16)`. -/
theorem c3_fractional_counterexample :
    c3R (5 / 32) (1 / 16) = -(1 / 1024) ∧
      c3Slack (5 / 32) (1 / 16) 1 1 1 = -(381023 / 2015363072) := by
  unfold c3Slack c3R
  constructor <;> norm_num

/-- H2A impossibility pillar: any ratio set `J` containing a terminal ray
`{z | M <= z}` (forced by 1D semialgebraicity + closure under `z ↦ 4z`) and
closed under `z ↦ z/4` must contain `5/2`, where `c3R(5/2, 1) = -1/4 < 0`. -/
theorem c3_no_ratio_ray_invariant {J : Set ℝ} {M : ℝ}
    (hray : ∀ z, M ≤ z → z ∈ J)
    (hdiv4 : ∀ z ∈ J, z / 4 ∈ J) :
    (5 / 2 : ℝ) ∈ J ∧ c3R (5 / 2) 1 < 0 := by
  have hpow_div : ∀ k : ℕ, ∀ z, z ∈ J → z / (4 : ℝ) ^ k ∈ J := by
    intro k
    induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz
      have hstep := hdiv4 (z / (4 : ℝ) ^ k) (ih z hz)
      have heq : z / (4 : ℝ) ^ k / 4 = z / (4 : ℝ) ^ (k + 1) := by
        rw [div_div, pow_succ]
      rwa [← heq]
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 M)
  have hM : M ≤ (5 / 2 : ℝ) * (4 : ℝ) ^ k := by
    have hk_le : (k : ℝ) ≤ (4 : ℝ) ^ k := by
      have : k ≤ 4 ^ k := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 4))
      exact_mod_cast this
    have hM_lt : M < (k : ℝ) := lt_of_le_of_lt (le_max_right 0 M) hk
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hmem : (5 / 2 : ℝ) * (4 : ℝ) ^ k ∈ J := hray _ hM
  have h52 : (5 / 2 : ℝ) ∈ J := by
    have h := hpow_div k ((5 / 2 : ℝ) * (4 : ℝ) ^ k) hmem
    have h4ne : ((4 : ℝ) ^ k) ≠ 0 := by positivity
    simpa [mul_div_cancel_right₀ _ h4ne] using h
  refine ⟨h52, ?_⟩
  unfold c3R
  norm_num

end

end Max.Hypotheses.CoupledDynamics.DiscreteSectorObstruction
