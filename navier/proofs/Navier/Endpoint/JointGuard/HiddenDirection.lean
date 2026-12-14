import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two positive solutions of one conserved affine evolution share the retained guard
record at the start. An unobserved direction changes the first contacting label. -/

namespace Navier.Endpoint.JointGuard.HiddenDirection

open Set

noncomputable section

abbrev State := Fin 4 → ℝ

private def sign (increasing : Bool) : ℝ := if increasing then 1 else -1

/-- The same first two coordinates and a balanced perturbation in the last two. -/
def history (increasing : Bool) (t : ℝ) : State :=
  ![41 / 40 + (1 + sign increasing / 4) * t, 39 / 40 + (1 - sign increasing / 4) * t,
    2 + sign increasing / 4 - t, 2 - sign increasing / 4 - t]

def hidden (x : State) : ℝ := x 2 - x 3

def velocity (x : State) : State :=
  ![1 + hidden x / 2, 1 - hidden x / 2, -1, -1]

def guard (increasing : Bool) (t : ℝ) (i : Fin 2) : ℝ :=
  let x := history increasing t
  ![x 0 - 3 / 2, x 1 - 3 / 2] i

def gap (increasing : Bool) (t : ℝ) : ℝ := guard increasing t 0 - guard increasing t 1

private theorem hidden_history (increasing : Bool) (t : ℝ) :
    hidden (history increasing t) = sign increasing / 2 := by
  simp [hidden, history]
  ring

/-- Both histories solve the same autonomous affine equation at every physical time. -/
theorem history_solves (increasing : Bool) (t : ℝ) (i : Fin 4) :
    HasDerivAt (fun s => history increasing s i) (velocity (history increasing t) i) t := by
  simp only [velocity, hidden_history]
  have hfour : (2 : ℝ) * 2 = 4 := by norm_num
  fin_cases i
  · simpa [history, div_div, hfour] using
      ((hasDerivAt_id t).const_mul (1 + sign increasing / 4)).const_add (41 / 40 : ℝ)
  · simpa [history, div_div, hfour] using
      ((hasDerivAt_id t).const_mul (1 - sign increasing / 4)).const_add (39 / 40 : ℝ)
  · simpa [history] using ((hasDerivAt_id t).const_sub (2 + sign increasing / 4))
  · simpa [history] using ((hasDerivAt_id t).const_sub (2 - sign increasing / 4))

theorem velocity_conserves (x : State) : ∑ i, velocity x i = 0 := by
  simp [velocity, Fin.sum_univ_succ]
  ring

theorem history_inventory (increasing : Bool) (t : ℝ) : ∑ i, history increasing t i = 6 := by
  simp [history, Fin.sum_univ_succ]
  ring

theorem history_positive (increasing : Bool) (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin 4) :
    (3 / 4 : ℝ) ≤ history increasing t i := by
  have h₀ := ht.1
  have h₁ := ht.2
  cases increasing <;> fin_cases i <;> norm_num [history, sign] <;> linarith

/-- A record of both guards and the conserved inventory loses the constant hidden row. -/
theorem same_initial_record :
    (guard true 0, ∑ i, history true 0 i) = (guard false 0, ∑ i, history false 0 i) := by
  rw [history_inventory, history_inventory]
  congr 1
  funext i
  fin_cases i <;> norm_num [guard, history]

theorem gap_formula (increasing : Bool) (t : ℝ) :
    gap increasing t = 1 / 20 + sign increasing * t / 2 := by
  simp [gap, guard, history]
  ring

theorem positive_initial_gap (increasing : Bool) : gap increasing 0 = 1 / 20 := by
  simp [gap_formula]

/-- Keeping the additional row gives the exact signed gap action of a future step. -/
theorem gap_update_with_hidden (increasing : Bool) (t dt : ℝ) :
    gap increasing (t + dt) = gap increasing t + dt * hidden (history increasing t) := by
  rw [gap_formula, gap_formula, hidden_history]
  ring

/-- An interval derived solely from the common record must cover both admissible worlds. -/
theorem common_record_width (t lo hi : ℝ) (hlo : lo ≤ gap false t) (hhi : gap true t ≤ hi) :
    t ≤ hi - lo := by
  rw [gap_formula] at hlo hhi
  norm_num [sign] at hlo hhi
  linarith only [hlo, hhi]

def firstTime (increasing : Bool) : ℝ := if increasing then 19 / 50 else 21 / 50

def firstLabel (increasing : Bool) : Fin 2 := if increasing then 0 else 1

/-- The earlier absence, equality at the inclusive first time, and strict companion sign
give the exact complete first set in each world. -/
theorem exact_first_event (increasing : Bool) :
    firstTime increasing ∈ Icc (19 / 50 : ℝ) (21 / 50) ∧
      (∀ t ∈ Ico 0 (firstTime increasing), ∀ i, guard increasing t i < 0) ∧
      guard increasing (firstTime increasing) (firstLabel increasing) = 0 ∧
      {i | 0 ≤ guard increasing (firstTime increasing) i} = {firstLabel increasing} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases increasing <;> norm_num [firstTime, mem_Icc]
  · intro t ht i
    have h := ht.2
    cases increasing <;> fin_cases i <;>
      norm_num [firstTime, guard, history, sign] at h ⊢ <;> linarith
  · cases increasing <;> norm_num [firstTime, firstLabel, guard, history, sign]
  · ext i
    cases increasing <;> fin_cases i <;>
      norm_num [firstTime, firstLabel, guard, history, sign, Set.mem_singleton_iff]

end

end Navier.Endpoint.JointGuard.HiddenDirection
