import Navier.FreeSurfaceGeometrySource.State
import Navier.FreeSurfaceGeometrySource.Normals
import Navier.FreeSurfaceGeometrySource.Sums
import Navier.FreeSurfaceGeometrySource.Expansion
import Mathlib.Topology.Order.Compact

/-! Meaning of a First payload and its returned normal component box. Host
midpoint selection, normalisation and graphics-word rounding remain separate. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Certificates

open free_surface.geometry Arithmetic SearchMeaning
open Navier.FreeSurface.PhaseSource (arrayWord)

def NormalBox (query : Query) (interval : Interval) (box : Array Interval 3#usize) : Prop :=
  ∀ parameter, In interval parameter → ∀ axis,
    Contains (Arrays.at3 box axis) (Meaning.normal query.graph query.words parameter axis)

def chord (box : Array Interval 3#usize) : ℤ :=
  ((Arrays.at3 box 0).upper.val-(Arrays.at3 box 0).lower.val)+
    ((Arrays.at3 box 1).upper.val-(Arrays.at3 box 1).lower.val)+
    ((Arrays.at3 box 2).upper.val-(Arrays.at3 box 2).lower.val)

structure FirstSound (query : Query) (returned : First) : Prop where
  bounds : State.SpanBounds query returned.«parameter»
  existence : Exists query returned.«parameter»
  earlier : PrefixFree query returned.«parameter».lower
  width : real returned.«parameter».upper-real returned.«parameter».lower ≤
    DecodeWords.wordValue query.requirements.parameter_word
  normals : NormalBox query returned.«parameter» returned.normal
  chord_value : returned.normal_chord.val = chord returned.normal
  chord_requested : real returned.normal_chord ≤ DecodeWords.wordValue query.requirements.normal_word

theorem normal_box {query : Query} {interval : Interval}
    {gradient : Array Interval 2#usize} {returned : Array Interval 3#usize}
    (enclosed : ∀ parameter, In interval parameter → ∀ axis,
      Contains (arrayWord gradient axis) (Calculus.slopeAlong query.graph query.words axis parameter))
    (called : kernel.normals gradient = ok (.Ok returned)) : NormalBox query interval returned := by
  intro parameter within axis
  have values := Normals.normals_enclose (enclosed parameter within 0) (enclosed parameter within 1) called
  fin_cases axis
  · simpa [Meaning.normal, Calculus.slopeAlong] using values.1
  · simpa [Meaning.normal, Calculus.slopeAlong] using values.2.1
  · simpa [Meaning.normal, Calculus.slopeAlong] using values.2.2

theorem chord_value {box : Array Interval 3#usize} {first next last returned : I128}
    (firstCall : fixed.Enclosure.width (Arrays.at3 box 0) = ok (.Ok first))
    (nextCall : fixed.Enclosure.width (Arrays.at3 box 1) = ok (.Ok next))
    (lastCall : fixed.Enclosure.width (Arrays.at3 box 2) = ok (.Ok last))
    (sumCall : fixed.add3 first next last = ok (.Ok returned)) : returned.val = chord box := by
  have firstValue := Expansion.width_value firstCall
  have nextValue := Expansion.width_value nextCall
  have lastValue := Expansion.width_value lastCall
  have sumValue := Sums.add3_value sumCall
  unfold chord
  omega

theorem requested_width {query : Query} {interval : Interval} {width : I128}
    (requirements : AdmissionRequirements.Sound query.requirements)
    (widthCall : fixed.Enclosure.width interval = ok (.Ok width))
    (within : width.val ≤ query.requirements.«parameter».val) :
    real interval.upper-real interval.lower ≤ DecodeWords.wordValue query.requirements.parameter_word := by
  have widthValue := Expansion.width_value widthCall
  have ordered : real width ≤ real query.requirements.«parameter» :=
    div_le_div_of_nonneg_right (by exact_mod_cast within) scale_pos.le
  have represented : real interval.upper-real interval.lower = real width := by
    unfold real
    rw [widthValue]
    push_cast
    ring
  rw [represented]
  exact ordered.trans requirements.parameter_requested

theorem requested_chord {query : Query} {value : I128}
    (requirements : AdmissionRequirements.Sound query.requirements)
    (within : value.val ≤ query.requirements.normal.val) :
    real value ≤ DecodeWords.wordValue query.requirements.normal_word :=
  (div_le_div_of_nonneg_right (by exact_mod_cast within) scale_pos.le).trans requirements.normal_requested

theorem component_distance {interval : Interval} {first next : ℝ}
    (firstInside : Contains interval first) (nextInside : Contains interval next) :
    |first-next| * scale ≤ (interval.upper.val : ℝ)-interval.lower.val := by
  rw [← abs_of_pos scale_pos, ← abs_mul]
  apply abs_le.mpr
  constructor <;> nlinarith only [firstInside.1, firstInside.2, nextInside.1, nextInside.2]

theorem boxed_chord {box : Array Interval 3#usize} {first next : Fin 3 → ℝ}
    (firstInside : ∀ axis, Contains (Arrays.at3 box axis) (first axis))
    (nextInside : ∀ axis, Contains (Arrays.at3 box axis) (next axis)) :
    (|first 0-next 0|+|first 1-next 1|+|first 2-next 2|)*scale ≤ (chord box : ℝ) := by
  have firstBound := component_distance (firstInside 0) (nextInside 0)
  have nextBound := component_distance (firstInside 1) (nextInside 1)
  have lastBound := component_distance (firstInside 2) (nextInside 2)
  unfold chord
  push_cast
  nlinarith only [firstBound, nextBound, lastBound]

theorem requested_boxed_chord {query : Query} {returned : First}
    (sound : FirstSound query returned) {first next : Fin 3 → ℝ}
    (firstInside : ∀ axis, Contains (Arrays.at3 returned.normal axis) (first axis))
    (nextInside : ∀ axis, Contains (Arrays.at3 returned.normal axis) (next axis)) :
    |first 0-next 0|+|first 1-next 1|+|first 2-next 2| ≤
      DecodeWords.wordValue query.requirements.normal_word := by
  have bounded := boxed_chord firstInside nextInside
  rw [← sound.chord_value] at bounded
  exact ((le_div_iff₀ scale_pos).mpr bounded).trans sound.chord_requested

theorem contains_earliest {query : Query} {returned : First} (sound : FirstSound query returned) :
    ∃ first, In returned.«parameter» first ∧ Root query first ∧
      ∀ parameter, Domain query parameter → Root query parameter → first ≤ parameter := by
  let zeros : Set ℝ := Set.Icc (real returned.«parameter».lower) (real returned.«parameter».upper) ∩
    (Meaning.clearance query.graph query.words) ⁻¹' {0}
  have compact : IsCompact zeros := isCompact_Icc.inter_right
    (isClosed_singleton.preimage (clearance_continuous query))
  have nonempty : zeros.Nonempty := by
    obtain ⟨parameter, within, root⟩ := sound.existence
    exact ⟨parameter, within, root⟩
  obtain ⟨first, least⟩ := compact.exists_isLeast nonempty
  have within : In returned.«parameter» first := least.1.1
  have root : Root query first := least.1.2
  refine ⟨first, within, root, ?_⟩
  intro parameter domain equal
  have lower := State.prefix_before_root sound.earlier domain equal
  by_cases upper : parameter ≤ real returned.«parameter».upper
  · exact least.2 ⟨⟨lower, upper⟩, equal⟩
  · exact within.2.trans (le_of_not_ge upper)

#print axioms normal_box
#print axioms chord_value
#print axioms requested_boxed_chord
#print axioms contains_earliest

end Navier.FreeSurfaceGeometrySource.Certificates
