import Navier.Semantics.MovingRadial
import Navier.Semantics.ObservationBounds

/-! Finite terminal observations from zero and graph enclosures.

The cumulative identity, physical range and historical containment are premises.
These lemmas neither establish the moving PDE comparison nor extract Rust queries.
-/

namespace Navier.Semantics.TerminalObservations

noncomputable section

def liquidVolume (left right zero : ℝ) : ℝ := max 0 (right - max left zero)

theorem liquidVolume_antitone (left right : ℝ) : Antitone (liquidVolume left right) := by
  intro first second h
  exact max_le_max le_rfl (sub_le_sub_left (max_le_max le_rfl h) right)

theorem liquidVolume_range (left right zero : ℝ) (h : left ≤ right) :
    liquidVolume left right zero ∈ Set.Icc 0 (right - left) := by
  refine ⟨le_max_left _ _, max_le (sub_nonneg.mpr h) ?_⟩
  exact sub_le_sub_left (le_max_left _ _) right

theorem liquidVolume_dry (left right zero : ℝ) (h : right ≤ zero) :
    liquidVolume left right zero = 0 := by
  exact max_eq_left (sub_nonpos.mpr (h.trans (le_max_right _ _)))

theorem liquidVolume_wet (left right zero : ℝ) (h : left ≤ right) (hz : zero ≤ left) :
    liquidVolume left right zero = right - left := by
  simp [liquidVolume, max_eq_left hz, max_eq_right (sub_nonneg.mpr h)]

/-- Endpoint graph order and uncertain liquid support propagate independently. -/
theorem shell_bounds
    (epsilon left right zero leftZero rightZero amount hLeft hRight
      lowerLeft upperLeft lowerRight upperRight : ℝ)
    (he : 0 < epsilon)
    (hz : zero ∈ Set.Icc leftZero rightZero)
    (hl : hLeft ∈ Set.Icc lowerLeft upperLeft)
    (hr : hRight ∈ Set.Icc lowerRight upperRight)
    (identity : amount = liquidVolume left right zero / epsilon - hRight + hLeft)
    (physical : amount ∈ Set.Icc 0 (right - left)) :
    amount ∈ Set.Icc
      (max 0 (liquidVolume left right rightZero / epsilon - upperRight + lowerLeft))
      (min (right - left) (liquidVolume left right leftZero / epsilon - lowerRight + upperLeft)) := by
  have lo := div_le_div_of_nonneg_right (liquidVolume_antitone left right hz.2) he.le
  have hi := div_le_div_of_nonneg_right (liquidVolume_antitone left right hz.1) he.le
  refine ⟨max_le physical.1 ?_, le_min physical.2 ?_⟩ <;>
    linarith [hl.1, hl.2, hr.1, hr.2]

/-- Bath loss is positive in the existing Minerva radial account. -/
theorem outward_exchange_from_ledger {cells : ℕ}
    (epsilon outer initialZero terminalZero initialGraph terminalGraph escaped₀ escaped₁ : ℝ)
    (fluid₀ fluid₁ : Fin cells → ℝ) (transfer : Fin (cells + 1) → ℝ)
    (initial : ∑ i, fluid₀ i = (outer - initialZero) / epsilon - initialGraph)
    (terminal : ∑ i, fluid₁ i = (outer - terminalZero) / epsilon - terminalGraph)
    (balance : MovingRadial.account (terminalZero / epsilon) fluid₁ escaped₁ =
      MovingRadial.advance (MovingRadial.account (initialZero / epsilon) fluid₀ escaped₀) transfer) :
    escaped₁ - escaped₀ = terminalGraph - initialGraph := by
  have ledger := MovingRadial.discrete_ledger (initialZero / epsilon) (terminalZero / epsilon)
    escaped₀ escaped₁ fluid₀ fluid₁ transfer balance
  rw [initial, terminal] at ledger
  ring_nf at ledger ⊢
  linarith

theorem outward_exchange_bounds (initial terminal initialLow initialHigh lower upper : ℝ)
    (hi : initial ∈ Set.Icc initialLow initialHigh)
    (ht : terminal ∈ Set.Icc lower upper) :
    terminal - initial ∈ Set.Icc (lower - initialHigh) (upper - initialLow) := by
  constructor <;> linarith [hi.1, hi.2, ht.1, ht.2]

theorem closed_exchange_intersection (initial terminal lower upper : ℝ)
    (closed : terminal = initial)
    (bound : terminal - initial ∈ Set.Icc lower upper) :
    max lower 0 = 0 ∧ min upper 0 = 0 := by
  rw [closed, sub_self] at bound
  exact ⟨max_eq_right bound.1, min_eq_right bound.2⟩

end

end Navier.Semantics.TerminalObservations

/-- info: 'Navier.Semantics.TerminalObservations.shell_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TerminalObservations.shell_bounds

/-- info: 'Navier.Semantics.TerminalObservations.outward_exchange_from_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TerminalObservations.outward_exchange_from_ledger

/-- info: 'Navier.Semantics.TerminalObservations.outward_exchange_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TerminalObservations.outward_exchange_bounds

/-- info: 'Navier.Semantics.TerminalObservations.closed_exchange_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TerminalObservations.closed_exchange_intersection
