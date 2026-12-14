import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Harmonic.Bounds
import Max.Heat.TreeLieRuns

/-! # A square-root lower bound for every positive lie allowance

Balance the questions spent splitting the fresh subtree against the
question spent preserving it. The offset pays for the curvature of the
square root at each increase of the lie budget. -/

namespace Max.TreeLies

open AdaptiveProbes BatchedProbes

set_option autoImplicit false

noncomputable section

def coefficient : ℕ → ℝ
  | 0 => 0
  | t+1 => (coefficient t + Real.sqrt (coefficient t ^ 2 + 8)) / 2

theorem coefficient_pos (t : ℕ) : 0 < coefficient (t+1) := by
  induction t with
  | zero => rw [coefficient, coefficient]; positivity
  | succ t ih => rw [coefficient]; positivity

theorem balance (t : ℕ) :
    coefficient (t+1) * (coefficient (t+1) - coefficient t) = 2 := by
  rw [coefficient]
  nlinarith [Real.sq_sqrt (show 0 ≤ coefficient t ^ 2 + 8 by positivity)]

/-- One more lie changes the squared coefficient by slightly less than four. -/
theorem coefficient_step (t : ℕ) :
    coefficient (t+1) ^ 2 = coefficient t ^ 2 + 4 - 4 * (1 / coefficient (t+1)) ^ 2 := by
  have eq : coefficient (t+1) - coefficient t = 2 * (1 / coefficient (t+1)) := by
    apply mul_left_cancel₀ (coefficient_pos t).ne'
    rw [balance, mul_left_comm, mul_one_div_cancel (coefficient_pos t).ne', mul_one]
  nlinarith [balance t, congrArg (fun x => x ^ 2) eq]

theorem coefficient_sq (t : ℕ) :
    2*(t : ℝ) ≤ coefficient t ^ 2 ∧ coefficient t ^ 2 ≤ 4*(t : ℝ) := by
  induction t with
  | zero => simp [coefficient]
  | succ t ih =>
    have pos : 0 ≤ coefficient t := by
      cases t with
      | zero => exact le_rfl
      | succ t => exact (coefficient_pos t).le
    have up : 0 ≤ coefficient (t+1) - coefficient t :=
      nonneg_of_mul_nonneg_right (by rw [balance]; norm_num) (coefficient_pos t)
    push_cast
    constructor
    · nlinarith [balance t, mul_nonneg up pos]
    · nlinarith [coefficient_step t, sq_nonneg (1 / coefficient (t+1))]

def correction (t : ℕ) : ℝ := 1 + coefficient t ^ 2 / 4 - t

theorem correction_succ (t : ℕ) :
    correction (t+1) = correction t - (1 / coefficient (t+1)) ^ 2 := by
  unfold correction
  rw [coefficient_step, Nat.cast_succ]
  ring

/-- The accumulated loss is at most half a harmonic number. -/
theorem correction_harmonic (t : ℕ) : 1 - (harmonic t : ℝ) / 2 ≤ correction t := by
  induction t with
  | zero => simp [correction, coefficient]
  | succ t ih =>
    rw [correction_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, div_pow, one_pow]
    have pos : 0 < (↑(t+1 : ℕ) : ℝ) := by positivity
    have le := one_div_le_one_div_of_le (by linarith : 0 < 2*(↑(t+1 : ℕ) : ℝ)) (coefficient_sq (t+1)).1
    rw [one_div (2 * _), mul_inv] at le
    linarith

theorem correction_log (t : ℕ) : (1 - Real.log t) / 2 ≤ correction t := by
  linarith [correction_harmonic t, harmonic_le_one_add_log t]

variable {A Q : Type*} {ask : Q → A → Prop} {n k t : ℕ}

private theorem base (pos : 0 < n) (win : Feasible ask 1 n k) :
    (n : ℝ) + coefficient 1 * Real.sqrt n + correction 1 ≤ k := by
  obtain ⟨_, _, tree, fresh, ok⟩ := win
  obtain ⟨le, tri⟩ := weighted tree fresh ok
  have room := Nat.mul_le_mul_left 2 tri
  rw [twice_capacity] at room
  have lt : 1 ≤ k-n := by
    by_contra bad
    rw [show k-n = 0 by omega] at room
    omega
  have bound := Nat.cast_le (α := ℝ) |>.mpr room
  push_cast [Nat.cast_sub lt, Nat.cast_sub le] at bound
  have gap : (n : ℝ) + 1 ≤ k := by exact_mod_cast (show n+1 ≤ k by omega)
  have eq : coefficient 1 ^ 2 = 2 := by
    have h := balance 0
    rw [show coefficient 0 = 0 from rfl] at h
    nlinarith
  have sq : (coefficient 1 * Real.sqrt n) ^ 2 = 2 * n := by
    rw [mul_pow, eq, Real.sq_sqrt (by positivity)]
  rw [correction, eq, Nat.cast_one]
  nlinarith [sq_nonneg (coefficient 1 * Real.sqrt n - ((k : ℝ) - n - 1/2))]

/-- A long run pays the increase in the coefficient directly. On a
short run the drop in the square-root term costs at most one probe. -/
theorem Feasible.overhead (win : Feasible ask (t+1) n k) (pos : 0 < n) :
    (n : ℝ) + coefficient (t+1) * Real.sqrt n + correction (t+1) ≤ k := by
  induction t generalizing k n with
  | zero => exact base pos win
  | succ t prev =>
    induction k using Nat.strong_induction_on generalizing n with
    | h k ih =>
      obtain ⟨d, le, lt, before, after⟩ := win.pause pos
      let g := coefficient (t+2)
      let b := 1 / g
      have gp : 0 < g := coefficient_pos _
      rw [correction_succ (t+1)]
      have unit : g * b = 1 := by rw [show b = 1 / g from rfl, mul_one_div_cancel gp.ne']
      have change : g - coefficient (t+1) = 2*b := by
        apply mul_left_cancel₀ gp.ne'
        rw [mul_left_comm g 2, unit, mul_one]
        exact balance (t+1)
      change (n : ℝ) + g * Real.sqrt n + (correction (t+1) - b^2) ≤ k
      by_cases long : 2*b*Real.sqrt n - b^2 ≤ d
      · have low := prev before pos
        rw [Nat.cast_sub lt.le] at low
        linarith [congrArg (fun z => z * Real.sqrt n) change]
      have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
      have small : d < n := by
        apply Nat.cast_lt (α := ℝ) |>.mp
        nlinarith [sq_nonneg (Real.sqrt n - b)]
      have high := ih _ (show k-d-1 < k by omega) after (by omega)
      have hx := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n-d))
      rw [Nat.cast_sub le] at hx
      have cost : Real.sqrt n - b ≤ Real.sqrt (↑(n-d : ℕ) : ℝ) := by
        have root := Real.sqrt_nonneg (↑(n-d : ℕ) : ℝ)
        rw [Nat.cast_sub le] at root ⊢
        nlinarith
      have scaled := mul_le_mul_of_nonneg_left cost gp.le
      rw [mul_sub, unit, Nat.cast_sub le] at scaled
      rw [correction_succ (t+1)] at high
      change (↑(n-d : ℕ) : ℝ) + g * Real.sqrt ↑(n-d : ℕ) +
        (correction (t+1) - b^2) ≤ ↑(k-d-1 : ℕ) at high
      rw [Nat.cast_sub le, Nat.cast_sub (show 1 ≤ k-d by omega), Nat.cast_sub lt.le,
        Nat.cast_one] at high
      linarith

theorem overhead_lower {u : ℕ} {s : Set A} (tree : Tree ask n s) (pos : 0 < n)
    (win : Sequential ask s k u (t+1)) :
    (n : ℝ) + coefficient (t+1) * Real.sqrt n + correction (t+1) + u ≤ k := by
  have fresh (x) (hx : x ∈ s) : t+1 < initial s (t+1) x := by simp [initial, hx]
  have hard : ¬Done (initial s (t+1)) := fun h =>
    pos.not_ge (Feasible.height (ask := ask) (k := 0) ⟨s, _, tree, fresh, h⟩)
  obtain ⟨le, clean⟩ := Wins.strip win hard
  have bound := Feasible.overhead (ask := ask) (k := k-u) ⟨s, _, tree, fresh, clean⟩ pos
  rw [Nat.cast_sub le] at bound
  linarith

end
end Max.TreeLies
