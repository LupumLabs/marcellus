import Navier.Arithmetic.ProbeMeaning
import Navier.Endpoint.Probe
import Navier.Endpoint.HybridTrace

/-! The actual finite seam-tent readout transferred through the same field's
conditional amount-history bound. Word values use `2^-1074`, arithmetic
discrepancies use `2^-2148`, and inherited history uses `2^-4297` mol.
Native episode ownership, ledger interpretation, and continuum comparison
remain separate obligations. -/

namespace Navier.Endpoint.FixedProbe

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.ProbeMeaning
open scoped NNReal NNRat

set_option exponentiation.threshold 8192

/-- Exact finite cell-average coefficients, with no further amount normalization. -/
def seamTent (ring : Ring) : Probe ring.cells where
  weight cell :=
    (TentCoefficient.numerator ring.cells (min cell.val (ring.cells - cell.val)) : ℚ) /
      (8 * ring.cells : Nat)
  bound := 1
  bounded cell := by
    have positive : (0 : ℚ) < (8 * ring.cells : Nat) := by
      have minimum := ring.minimum
      positivity
    have lower : (0 : ℚ) ≤
        (TentCoefficient.numerator ring.cells (min cell.val (ring.cells - cell.val)) : ℚ) /
          (8 * ring.cells : Nat) := by positivity
    rw [abs_of_nonneg lower]
    apply (div_le_one positive).mpr
    exact_mod_cast (TentCoefficient.numerator_bounded ring.cells
      (min cell.val (ring.cells - cell.val)) ring.minimum).trans
        (Nat.mul_le_mul_left 8 (Nat.sub_le ring.cells 1))

/-- The inherited numerator denotes an amount radius, independently of a live owner. -/
noncomputable def historyRadius (history : reference.Register 132#usize) : ℝ :=
  (denote history : ℝ) / 2 ^ 4297

theorem seamTent_weight_range (ring : Ring) (cell : Fin ring.cells) :
    0 ≤ (seamTent ring).weight cell ∧ (seamTent ring).weight cell ≤ 1 := by
  constructor
  · unfold seamTent
    positivity
  · exact (le_abs_self _).trans (by simpa [seamTent] using (seamTent ring).bounded cell)

/-- Both sides read the identical retained stored words on the binary64 lattice. -/
theorem seamTent_read_eq_idealReading {ring : Ring} (field : Field ring) :
    (seamTent ring).read field = idealReading (Adapter.words field.input) := by
  have shape : (Adapter.words field.input).val.length = ring.cells := by
    simpa only [Adapter.words, List.length_map] using field.shape
  simp only [Probe.read, seamTent, Field.rational, decode, idealReading,
    tentNumerator, shape, Nat.cast_sum, Nat.cast_mul]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro cell _
  rw [field.adapter_word]
  ring

theorem historyRadius_nonnegative (history : reference.Register 132#usize) :
    0 ≤ historyRadius history := by
  unfold historyRadius
  positivity

theorem arithmeticRadius_nonnegative (reading : reference.observation.probe.Evaluation) :
    0 ≤ arithmeticRadius reading := by
  unfold arithmeticRadius
  positivity

noncomputable section

/-- The reading's source equation is for this Field's own word representation. -/
def successfulRetainedReading {ring : Ring} (field : Field ring)
    (reading : reference.observation.probe.Evaluation)
    (actual : reference.observation.probe.evaluate (Adapter.words field.input) = ok (.Ok reading)) :
    Reading (seamTent ring) field where
  value := scalarReading reading
  error := ⟨arithmeticRadius reading, arithmeticRadius_nonnegative reading⟩
  within := by
    have checked := successful_enclosure (Adapter.words field.input) reading actual
    have cast : |(idealReading (Adapter.words field.input) : ℝ) - (scalarReading reading : ℝ)| ≤
        (arithmeticRadius reading : ℝ) := by exact_mod_cast checked
    rw [← seamTent_read_eq_idealReading field, Probe.read_cast, abs_sub_comm] at cast
    exact cast

/-- The arithmetic error and inherited amount error concern the same retained field.
The history bound is explicit; this theorem does not construct native ownership evidence. -/
theorem seam_tent_retained_history_enclosure {ring : Ring} (field : Field ring)
    (reading : reference.observation.probe.Evaluation) (history : reference.Register 132#usize)
    (referenceField : State ring)
    (actual : reference.observation.probe.evaluate (Adapter.words field.input) = ok (.Ok reading))
    (within : distance field.real referenceField ≤ historyRadius history) :
    |(scalarReading reading : ℝ) - (seamTent ring).observe referenceField| ≤
      (arithmeticRadius reading : ℝ) + historyRadius history := by
  have transferred := (successfulRetainedReading field reading actual).transfer
    referenceField (historyRadius history) within
  simpa [successfulRetainedReading, seamTent] using transferred

/-- Explicit word, arithmetic-discrepancy, and inherited-history lattice units. -/
theorem seam_tent_retained_history_enclosure_lattice {ring : Ring} (field : Field ring)
    (reading : reference.observation.probe.Evaluation) (history : reference.Register 132#usize)
    (referenceField : State ring)
    (actual : reference.observation.probe.evaluate (Adapter.words field.input) = ok (.Ok reading))
    (within : distance field.real referenceField ≤ historyRadius history) :
    |(Signed.signedWord reading.value : ℝ) / 2 ^ 1074 - (seamTent ring).observe referenceField| ≤
      ((denote reading.evaluation : ℝ) +
        (Word.magnitude reading.coefficient.bits : ℝ) * Word.magnitude reading.norm.bits) /
          2 ^ 2148 + (denote history : ℝ) / 2 ^ 4297 := by
  simpa [scalarReading, arithmeticRadius, historyRadius, ← pow_mul] using
    seam_tent_retained_history_enclosure field reading history referenceField actual within

private theorem related_released {ring : Ring} {domain : Spatial.Domain} {field : State ring}
    {referenceCut : Hybrid.Cut ring domain} {grade : Hybrid.Grade}
    (related : Hybrid.Related (.released field) referenceCut grade) :
    ∃ referenceField radius, referenceCut = .released referenceField ∧
      grade = .released radius ∧ distance field referenceField ≤ radius := by
  cases referenceCut with
  | present values point => cases grade <;> cases related
  | initiallyAbsent values => cases grade <;> cases related
  | released values =>
    cases grade with
    | present field position => cases related
    | initiallyAbsent field => cases related
    | released radius => exact ⟨values, radius, rfl, rfl, related⟩

/-- A mathematical trace keeps the original population and reference release position.
The trace's target is this retained field; coverage by its native ledger remains a premise. -/
theorem seam_tent_from_origin {ring : Ring} {domain : Spatial.Domain}
    (origin field : Field ring) (point : Spatial.Position domain) (stock : ℝ≥0) (velocity : ℝ)
    (trace : Hybrid.Trace ring domain stock velocity (.present origin.real point) (.released field.real))
    (reading : reference.observation.probe.Evaluation) (history : reference.Register 132#usize)
    (actual : reference.observation.probe.evaluate (Adapter.words field.input) = ok (.Ok reading))
    (covers : ∀ radius, trace.grade (.present 0 0) = .released radius →
      (radius : ℝ) ≤ historyRadius history) :
    ∃ referenceField, trace.reference (.present origin.real point) = .released referenceField ∧
      |(scalarReading reading : ℝ) - (seamTent ring).observe referenceField| ≤
        (arithmeticRadius reading : ℝ) + historyRadius history := by
  obtain ⟨referenceField, radius, target, grade, bound⟩ := related_released trace.from_origin
  have covered : (radius : ℝ) ≤ historyRadius history := by
    apply covers radius
    simpa only [Hybrid.Cut.zeroGrade] using grade
  exact ⟨referenceField, target,
    seam_tent_retained_history_enclosure field reading history referenceField actual (bound.trans covered)⟩

/-- An inclusive lower threshold cannot coexist with a claimed below-threshold reference. -/
theorem seam_tent_rejects_wrong_below {ring : Ring} (field : Field ring)
    (reading : reference.observation.probe.Evaluation) (history : reference.Register 132#usize)
    (referenceField : State ring) (threshold : ℝ)
    (actual : reference.observation.probe.evaluate (Adapter.words field.input) = ok (.Ok reading))
    (within : distance field.real referenceField ≤ historyRadius history)
    (above : threshold ≤ (scalarReading reading : ℝ) -
      ((arithmeticRadius reading : ℝ) + historyRadius history)) :
    ¬(seamTent ring).observe referenceField < threshold := by
  have enclosure := seam_tent_retained_history_enclosure field reading history referenceField actual within
  have upper := (abs_le.mp enclosure).2
  linarith

/-- Strict upper separation excludes an at-or-above reference, including equality. -/
theorem seam_tent_rejects_wrong_at_or_above {ring : Ring} (field : Field ring)
    (reading : reference.observation.probe.Evaluation) (history : reference.Register 132#usize)
    (referenceField : State ring) (threshold : ℝ)
    (actual : reference.observation.probe.evaluate (Adapter.words field.input) = ok (.Ok reading))
    (within : distance field.real referenceField ≤ historyRadius history)
    (below : (scalarReading reading : ℝ) +
      ((arithmeticRadius reading : ℝ) + historyRadius history) < threshold) :
    ¬threshold ≤ (seamTent ring).observe referenceField := by
  have enclosure := seam_tent_retained_history_enclosure field reading history referenceField actual within
  have lower := (abs_le.mp enclosure).1
  linarith

/-- Zero amount error cannot justify replacing a field by a different decoded field. -/
theorem zero_history_rejects_changed_field {ring : Ring} (field other : Field ring)
    (changed : field.real ≠ other.real) : ¬distance field.real other.real ≤ 0 := by
  intro within
  exact changed ((distance_zero_iff _ _).mp (le_antisymm within (distance_nonneg _ _)))

end
end Navier.Endpoint.FixedProbe

/-- info: 'Navier.Endpoint.FixedProbe.seamTent_weight_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.seamTent_weight_range
/-- info: 'Navier.Endpoint.FixedProbe.seamTent_read_eq_idealReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.seamTent_read_eq_idealReading
/-- info: 'Navier.Endpoint.FixedProbe.historyRadius_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.historyRadius_nonnegative
/-- info: 'Navier.Endpoint.FixedProbe.arithmeticRadius_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.arithmeticRadius_nonnegative
/-- info: 'Navier.Endpoint.FixedProbe.successfulRetainedReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.successfulRetainedReading
/-- info: 'Navier.Endpoint.FixedProbe.seam_tent_retained_history_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.seam_tent_retained_history_enclosure
/-- info: 'Navier.Endpoint.FixedProbe.seam_tent_retained_history_enclosure_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.seam_tent_retained_history_enclosure_lattice
/-- info: 'Navier.Endpoint.FixedProbe.seam_tent_from_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.seam_tent_from_origin
/-- info: 'Navier.Endpoint.FixedProbe.seam_tent_rejects_wrong_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.seam_tent_rejects_wrong_below
/-- info: 'Navier.Endpoint.FixedProbe.seam_tent_rejects_wrong_at_or_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.seam_tent_rejects_wrong_at_or_above
/-- info: 'Navier.Endpoint.FixedProbe.zero_history_rejects_changed_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FixedProbe.zero_history_rejects_changed_field
