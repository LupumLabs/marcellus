import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-! Exact rational audits preserve the predicate `threshold ≤ value`. -/

namespace Navier.Endpoint

open scoped NNRat

structure ObservationWindow where
  center : ℚ
  radius : ℚ≥0
  deriving DecidableEq

inductive ThresholdDecision where
  | below
  | atOrAbove
  | unresolved
  deriving DecidableEq

def ObservationWindow.lower (window : ObservationWindow) : ℚ := window.center - window.radius

def ObservationWindow.upper (window : ObservationWindow) : ℚ := window.center + window.radius

def ObservationWindow.audit (window : ObservationWindow) (threshold : ℚ) : ThresholdDecision :=
  if window.upper < threshold then .below
  else if threshold ≤ window.lower then .atOrAbove else .unresolved

theorem ObservationWindow.ordered (window : ObservationWindow) : window.lower ≤ window.upper := by
  have nonnegative : (0 : ℚ) ≤ window.radius := window.radius.property
  dsimp [lower, upper]
  linarith

theorem ObservationWindow.audit_below (window : ObservationWindow) (threshold : ℚ) :
    window.audit threshold = .below ↔ window.upper < threshold := by
  unfold audit
  split_ifs <;> simp_all

theorem ObservationWindow.audit_atOrAbove (window : ObservationWindow) (threshold : ℚ) :
    window.audit threshold = .atOrAbove ↔ threshold ≤ window.lower := by
  constructor
  · intro decision
    by_contra denied
    unfold audit at decision
    simp only [if_neg denied] at decision
    split_ifs at decision
  · intro accepted
    rw [audit, if_neg (not_lt.mpr (accepted.trans window.ordered)), if_pos accepted]

theorem ObservationWindow.audit_unresolved (window : ObservationWindow) (threshold : ℚ) :
    window.audit threshold = .unresolved ↔ window.lower < threshold ∧ threshold ≤ window.upper := by
  simp only [audit]
  split_ifs <;> simp_all

noncomputable section

def ObservationWindow.Contains (window : ObservationWindow) (value : ℝ) : Prop :=
  |(window.center : ℝ) - value| ≤ window.radius

theorem ObservationWindow.contains_iff (window : ObservationWindow) (value : ℝ) :
    window.Contains value ↔ (window.lower : ℝ) ≤ value ∧ value ≤ (window.upper : ℝ) := by
  have lowerCast : (window.lower : ℝ) = (window.center : ℝ) - (window.radius : ℝ) := by
    simp [lower]
  have upperCast : (window.upper : ℝ) = (window.center : ℝ) + (window.radius : ℝ) := by
    simp [upper]
  rw [Contains, abs_le, lowerCast, upperCast]
  constructor <;> rintro ⟨one, two⟩ <;> constructor <;> linarith

theorem ObservationWindow.below_sound (window : ObservationWindow) (threshold : ℚ) (value : ℝ)
    (within : window.Contains value) (decision : window.audit threshold = .below) : value < threshold := by
  have upper := (window.contains_iff value).mp within |>.2
  have : (window.upper : ℝ) < (threshold : ℝ) := by
    exact_mod_cast (window.audit_below threshold).mp decision
  exact upper.trans_lt this

theorem ObservationWindow.atOrAbove_sound (window : ObservationWindow) (threshold : ℚ) (value : ℝ)
    (within : window.Contains value) (decision : window.audit threshold = .atOrAbove) :
    (threshold : ℝ) ≤ value := by
  have lower := (window.contains_iff value).mp within |>.1
  have : (threshold : ℝ) ≤ (window.lower : ℝ) := by
    exact_mod_cast (window.audit_atOrAbove threshold).mp decision
  exact this.trans lower

theorem ObservationWindow.resolved_agreement (window : ObservationWindow) (threshold : ℚ) (value : ℝ)
    (within : window.Contains value) (resolved : window.audit threshold ≠ .unresolved) :
    (threshold ≤ window.center ↔ (threshold : ℝ) ≤ value) := by
  have center : window.Contains (window.center : ℝ) := by
    simpa [Contains] using (show (0 : ℝ) ≤ window.radius by exact_mod_cast window.radius.property)
  cases decision : window.audit threshold with
  | below =>
    have realCenter := window.below_sound threshold window.center center decision
    have rationalCenter : window.center < threshold := by exact_mod_cast realCenter
    have realValue := window.below_sound threshold value within decision
    exact iff_of_false (not_le.mpr rationalCenter) (not_le.mpr realValue)
  | atOrAbove =>
    have realCenter := window.atOrAbove_sound threshold window.center center decision
    have rationalCenter : threshold ≤ window.center := by exact_mod_cast realCenter
    exact iff_of_true rationalCenter (window.atOrAbove_sound threshold value within decision)
  | unresolved => exact False.elim (resolved decision)

theorem ObservationWindow.unresolved_witnesses (window : ObservationWindow) (threshold : ℚ)
    (decision : window.audit threshold = .unresolved) :
    ∃ below above : ℝ, window.Contains below ∧ window.Contains above ∧
      below < (threshold : ℝ) ∧ (threshold : ℝ) ≤ above := by
  have ambiguous := (window.audit_unresolved threshold).mp decision
  have ordered : (window.lower : ℝ) ≤ (window.upper : ℝ) := by exact_mod_cast window.ordered
  refine ⟨window.lower, window.upper, (window.contains_iff _).mpr ⟨le_rfl, ordered⟩,
    (window.contains_iff _).mpr ⟨ordered, le_rfl⟩, ?_, ?_⟩
  · exact_mod_cast ambiguous.1
  · exact_mod_cast ambiguous.2

structure ObservationEnclosure (value : ℝ) where
  window : ObservationWindow
  contains : window.Contains value

theorem ObservationEnclosure.resolved_agreement {value : ℝ} (enclosure : ObservationEnclosure value)
    (threshold : ℚ) (resolved : enclosure.window.audit threshold ≠ .unresolved) :
    (threshold ≤ enclosure.window.center ↔ (threshold : ℝ) ≤ value) :=
  enclosure.window.resolved_agreement threshold value enclosure.contains resolved

end
end Navier.Endpoint

/-- info: 'Navier.Endpoint.ObservationWindow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow

/-- info: 'Navier.Endpoint.ThresholdDecision' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Endpoint.ThresholdDecision

/-- info: 'Navier.Endpoint.ObservationWindow.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.lower

/-- info: 'Navier.Endpoint.ObservationWindow.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.upper

/-- info: 'Navier.Endpoint.ObservationWindow.audit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.audit

/-- info: 'Navier.Endpoint.ObservationWindow.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.ordered

/-- info: 'Navier.Endpoint.ObservationWindow.audit_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.audit_below

/-- info: 'Navier.Endpoint.ObservationWindow.audit_atOrAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.audit_atOrAbove

/-- info: 'Navier.Endpoint.ObservationWindow.audit_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.audit_unresolved

/-- info: 'Navier.Endpoint.ObservationWindow.Contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.Contains

/-- info: 'Navier.Endpoint.ObservationWindow.contains_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.contains_iff

/-- info: 'Navier.Endpoint.ObservationWindow.below_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.below_sound

/-- info: 'Navier.Endpoint.ObservationWindow.atOrAbove_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.atOrAbove_sound

/-- info: 'Navier.Endpoint.ObservationWindow.resolved_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.resolved_agreement

/-- info: 'Navier.Endpoint.ObservationWindow.unresolved_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationWindow.unresolved_witnesses

/-- info: 'Navier.Endpoint.ObservationEnclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationEnclosure

/-- info: 'Navier.Endpoint.ObservationEnclosure.resolved_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationEnclosure.resolved_agreement
