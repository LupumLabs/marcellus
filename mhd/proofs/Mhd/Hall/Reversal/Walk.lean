import Mhd.Hall.Reversal.ResidualBudget
import Mhd.Hall.Reversal.PanelSound

/-! A successful walk gives a single continuous periodic trial on the unit cell. -/

namespace Mhd.HallReversal.Graded

open Profile CellLift

private theorem massSum_cons (t : Trial) (ts : List Trial) :
    massSum (t :: ts) = t.mass + massSum ts := by simp [massSum]

/-- The final check fixes both the right cut and the two terminal traces.
Keeping the first panel separate gives a nonempty chain at every step. -/
private theorem walk_sound {c : Case} {second : Bool} {last left : Trace} {i : ℕ}
    {t : Trial} {ts : List Trial} (h : walk c second last i left (t :: ts) = true) :
    Chain (θ c) (ε c) (ν c) (K c) (forcing c second) (reference second)
      (pos c i) 1 (flux left) (field left) (flux last) (field last)
      (((t :: ts).length : ℝ) * (2 / 1000000000000000))
      (((t :: ts).length : ℝ) * (2 / 1000000000000000))
      (massSum (t :: ts) / 1000000000000) := by
  unfold walk at h
  induction ts generalizing t i left with
  | nil =>
    simp only [segment, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hleft, ok⟩, hstop, hlast⟩ := h
    rw [hleft, ← hlast]
    simpa [massSum, hstop] using panel_sound ok
  | cons u ts ih =>
    rw [segment, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hleft, ok⟩, htail⟩ := h
    rw [hleft, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm _ (2 / 1000000000000000 : ℝ), massSum_cons, Nat.cast_add, add_div]
    exact (panel_sound ok).join (ih htail)

private theorem continuous_forcing (c : Case) (second : Bool) :
    Continuous (forcing c second) := by
  unfold forcing
  have := φ_continuous
  cases second <;> cases c.ramp <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private theorem continuous_reference (second : Bool) : Continuous (reference second) := by
  unfold reference
  have := φ_continuous
  cases second <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

/-- The integer checker bounds the squared error of the exact lift column. -/
theorem check_sound {c : Case} {second : Bool} {budget : ℕ} {ts : List Trial}
    (h : check c second budget ts = true) :
    100000 * (∫ s in (0 : ℝ)..1, ‖lift (θ c) (ε c) (reciprocal (ν c) (K c))
      (forcing c second) s - reference second s‖ ^ 2) ≤ (budget : ℝ) := by
  cases ts with
  | nil => simp [check] at h
  | cons t ts =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, hm⟩, hw⟩ := h
    have hc := walk_sound hw
    rw [pos_zero] at hc
    have hν : 1 / 4096 ≤ ν c := by
      rcases c.hm with h | h <;> norm_num [ν, ε, h]
    exact hc.budget (θ_mem c) hν (K_measurable c) (continuous_forcing c second)
      (continuous_reference second) (phase_bound c) (by simp only [List.length_cons]; omega) hm

end Mhd.HallReversal.Graded
