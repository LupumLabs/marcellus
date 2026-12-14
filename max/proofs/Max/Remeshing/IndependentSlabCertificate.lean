import Max.Remeshing.IndependentSlabMetrics
import Max.Remeshing.IndependentSlabNative

/-! Bind the captured row to the independently registered physical
intersections and to the signed, fully owned reference. -/

namespace Max.IndependentSlabCertificate

open Aeneas Aeneas.Std Result MaxIndependentSlabSource
open Max.IndependentSlabNative (selected)
open Max.IndependentSlabGeometry (Point intersection intersectionLeft intersectionRight
  currentDomain fieldDomain current field curl)
open Max.IndependentSlabMetrics (leftRow rightRow reference currentMetric volumeMetric
  fieldMetric restrictedCurrentMetric restrictedFieldMetric)
open Max.MaskedPairing Max.MixedPairing Matrix MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-- Each owner selects one piece of the physical intersection. -/
inductive Owner where
  | left
  | right

def ownerIntersection : Owner → Set Point
  | .left => intersectionLeft
  | .right => intersectionRight

theorem owner_partition : intersection = ownerIntersection .left ∪ ownerIntersection .right ∧
    Disjoint (ownerIntersection .left) (ownerIntersection .right) :=
  IndependentSlabGeometry.intersection_partition

theorem unique_owner {p : Point} (inside : p ∈ intersection) : ∃! owner, p ∈ ownerIntersection owner := by
  rw [owner_partition.1] at inside
  rcases inside with left | right
  · refine ⟨.left, left, ?_⟩
    intro owner present
    cases owner
    · rfl
    · exact (Set.disjoint_left.mp owner_partition.2 left present).elim
  · refine ⟨.right, right, ?_⟩
    intro owner present
    cases owner
    · exact (Set.disjoint_left.mp owner_partition.2 present right).elim
    · rfl

def expectedCount (_owner : Owner) : Int := 1

def actualCount (keepLeft keepRight : Bool) : Owner → Int
  | .left => selected keepLeft
  | .right => selected keepRight

def ownerDefect (keepLeft keepRight : Bool) (owner : Owner) : Int :=
  actualCount keepLeft keepRight owner - expectedCount owner

def pointDefect (keepLeft keepRight : Bool) (p : Point) : Int :=
  (ownerIntersection .left).indicator (fun _ => ownerDefect keepLeft keepRight .left) p +
    (ownerIntersection .right).indicator (fun _ => ownerDefect keepLeft keepRight .right) p

def physicalPairing (s : Set Point) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  ∫ p in s, ⟪current i p, field e p⟫_ℝ

def ownedAction (keepLeft keepRight : Bool) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  (actualCount keepLeft keepRight .left : ℝ) * physicalPairing (ownerIntersection .left) i e +
    (actualCount keepLeft keepRight .right : ℝ) * physicalPairing (ownerIntersection .right) i e

def ledgerAction (keepLeft keepRight : Bool) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  (ownerDefect keepLeft keepRight .left : ℝ) * physicalPairing (ownerIntersection .left) i e +
    (ownerDefect keepLeft keepRight .right : ℝ) * physicalPairing (ownerIntersection .right) i e

def decodeRow (denominator aNumerator bNumerator : I32) : Matrix (Fin 1) (Fin 2) ℝ :=
  !![(aNumerator.val : ℝ) / (denominator.val : ℝ), (bNumerator.val : ℝ) / (denominator.val : ℝ)]

def selectedRow (keepLeft keepRight : Bool) : Matrix (Fin 1) (Fin 2) ℝ :=
  (selected keepLeft : ℝ) • leftRow + (selected keepRight : ℝ) • rightRow

theorem selected_action (keepLeft keepRight : Bool) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed (selectedRow keepLeft keepRight) i e = ownedAction keepLeft keepRight i e := by
  have left : physicalPairing (ownerIntersection .left) i e = mixed leftRow i e :=
    (IndependentSlabMetrics.left_action i e).symm
  have right : physicalPairing (ownerIntersection .right) i e = mixed rightRow i e :=
    (IndependentSlabMetrics.right_action i e).symm
  rw [ownedAction, left, right]
  simp only [selectedRow, actualCount, mixed, add_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

theorem ledger_eq_owned_minus_reference (keepLeft keepRight : Bool) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    ledgerAction keepLeft keepRight i e = ownedAction keepLeft keepRight i e - mixed reference i e := by
  have left : physicalPairing (ownerIntersection .left) i e = mixed leftRow i e :=
    (IndependentSlabMetrics.left_action i e).symm
  have right : physicalPairing (ownerIntersection .right) i e = mixed rightRow i e :=
    (IndependentSlabMetrics.right_action i e).symm
  have split : physicalPairing (ownerIntersection .left) i e +
      physicalPairing (ownerIntersection .right) i e = mixed reference i e := by
    rw [left, right]
    simp only [reference, mixed, add_mulVec, dotProduct_add]
  rw [← split]
  simp only [ledgerAction, ownedAction, ownerDefect, expectedCount, Int.cast_sub, Int.cast_one]
  ring

private theorem decoded_selected (keepLeft keepRight : Bool) (a b : I32)
    (aVal : a.val = 294 * (selected keepLeft + selected keepRight))
    (bVal : b.val = -36 * selected keepLeft - 216 * selected keepRight) :
    decodeRow 336#i32 a b = selectedRow keepLeft keepRight := by
  have denominatorValue : (336#i32 : I32).val = 336 := rfl
  ext i j
  fin_cases i
  fin_cases j <;> cases keepLeft <;> cases keepRight <;>
    norm_num [decodeRow, selectedRow, selected, leftRow, rightRow, denominatorValue, aVal, bVal]

/-- Every successful flag pair decodes to the selected physical work in both
action orders. Its difference from the exact reference is the signed ledger. -/
theorem emit_row_physical (keepLeft keepRight : Bool) :
    ∃ (d a b : I32), emit_row keepLeft keepRight = ok (d, a, b) ∧ d.val = 336 ∧ 0 < d.val ∧
      decodeRow d a b = selectedRow keepLeft keepRight ∧
      ∀ i e, mixed (decodeRow d a b) i e = ownedAction keepLeft keepRight i e ∧
        ((decodeRow d a b)ᵀ *ᵥ i) ⬝ᵥ e = ownedAction keepLeft keepRight i e ∧
        mixed (decodeRow d a b - reference) i e = ledgerAction keepLeft keepRight i e := by
  obtain ⟨a, b, execution, aVal, bVal⟩ := IndependentSlabNative.emit_row_exact keepLeft keepRight
  have decoded := decoded_selected keepLeft keepRight a b aVal bVal
  refine ⟨336#i32, a, b, execution, rfl, IndependentSlabNative.denominator_positive, decoded, ?_⟩
  intro i e
  have owned : mixed (decodeRow 336#i32 a b) i e = ownedAction keepLeft keepRight i e := by
    rw [decoded, selected_action]
  refine ⟨owned, (mixed_transpose _ _ _).symm.trans owned, ?_⟩
  rw [mixed_sub, owned, ledger_eq_owned_minus_reference]

theorem retained_left_owner_defects : ownerDefect true false .left = 0 ∧ ownerDefect true false .right = -1 := by
  decide

theorem retained_left_defect_indicator (p : Point) :
    pointDefect true false p = intersectionRight.indicator (fun _ => (-1 : Int)) p := by
  simp [pointDefect, retained_left_owner_defects.1, retained_left_owner_defects.2, ownerIntersection]

theorem retained_left_defect_supported {p : Point} (outside : p ∉ intersectionRight) :
    pointDefect true false p = 0 := by
  rw [retained_left_defect_indicator, Set.indicator_of_notMem outside]

theorem retained_left_ledger_integral (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    ledgerAction true false i e = ∫ p, (pointDefect true false p : ℝ) * ⟪current i p, field e p⟫_ℝ := by
  have density : (fun p => (pointDefect true false p : ℝ) * ⟪current i p, field e p⟫_ℝ) =
      intersectionRight.indicator (fun p => -⟪current i p, field e p⟫_ℝ) := by
    funext p
    by_cases inside : p ∈ intersectionRight <;> simp [retained_left_defect_indicator, inside]
  rw [density, integral_indicator IndependentSlabGeometry.intersectionRight_measurable, integral_neg]
  simp [ledgerAction, retained_left_owner_defects.1, retained_left_owner_defects.2, physicalPairing, ownerIntersection]

/-- One provenance certificate for the retained-left Rust output, its actual
signed defect, the exact physical Grams, and the attained bounds. -/
theorem retained_left_certificate :
    ∃ (d a b : I32), emit_row true false = ok (d, a, b) ∧ d.val = 336 ∧ 0 < d.val ∧
      let decoded := decodeRow d a b
      (∀ i e, mixed reference i e = physicalPairing intersection i e ∧
        mixed decoded i e = physicalPairing intersectionLeft i e ∧
        (decodedᵀ *ᵥ i) ⬝ᵥ e = physicalPairing intersectionLeft i e ∧
        mixed (decoded - reference) i e =
          ∫ p, (pointDefect true false p : ℝ) * ⟪current i p, field e p⟫_ℝ) ∧
      (∀ p, p ∉ intersectionRight → pointDefect true false p = 0) ∧
      (∀ i, energy currentMetric i = volumeEnergy (volume.restrict currentDomain) (current i) ∧
        energy restrictedCurrentMetric i = volumeEnergy (volume.restrict intersectionRight) (current i)) ∧
      (∀ e, energy volumeMetric e = volumeEnergy (volume.restrict fieldDomain) (field e) ∧
        energy fieldMetric e = graphEnergy (volume.restrict fieldDomain) 1 (field e) (curl e) ∧
        energy restrictedFieldMetric e = volumeEnergy (volume.restrict intersectionRight) (field e)) ∧
      UniformBound (decoded - reference) currentMetric volumeMetric (1770939 / 20851264) ∧
      UniformBound (decoded - reference) currentMetric fieldMetric (1047537 / 12401312) ∧
      (mixed (decoded - reference) ![1] ![8498, 635])^2 =
        (1770939 / 20851264 : ℝ) * energy currentMetric ![1] * energy volumeMetric ![8498, 635] ∧
      (mixed (decoded - reference) ![1] ![9968, 635])^2 =
        (1047537 / 12401312 : ℝ) * energy currentMetric ![1] * energy fieldMetric ![9968, 635] := by
  obtain ⟨d, a, b, execution, denominator, positive, decoded, actions⟩ := emit_row_physical true false
  have row : decodeRow d a b = leftRow := by
    simpa [selectedRow, selected] using decoded
  have defect : decodeRow d a b - reference = IndependentSlabMetrics.residual := by
    rw [row, IndependentSlabMetrics.left_residual]
  refine ⟨d, a, b, execution, denominator, positive, ?_,
    fun _ outside => retained_left_defect_supported outside, ?_, ?_,
    defect.symm ▸ IndependentSlabMetrics.volume_mask_bound,
    defect.symm ▸ IndependentSlabMetrics.graph_mask_bound,
    defect.symm ▸ IndependentSlabMetrics.volume_sharp,
    defect.symm ▸ IndependentSlabMetrics.graph_sharp⟩
  · intro i e
    obtain ⟨voltage, load, signed⟩ := actions i e
    have owned : ownedAction true false i e = physicalPairing intersectionLeft i e := by
      simp [ownedAction, actualCount, selected, ownerIntersection]
    exact ⟨IndependentSlabMetrics.reference_action i e, voltage.trans owned, load.trans owned,
      signed.trans (retained_left_ledger_integral i e)⟩
  · intro i
    exact ⟨IndependentSlabMetrics.current_metric_physical i,
      IndependentSlabMetrics.restricted_current_metric_physical i⟩
  · intro e
    exact ⟨IndependentSlabMetrics.volume_metric_physical e, IndependentSlabMetrics.field_metric_physical e,
      IndependentSlabMetrics.restricted_field_metric_physical e⟩

end

end Max.IndependentSlabCertificate

/-- info: 'Max.IndependentSlabCertificate.emit_row_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabCertificate.emit_row_physical

/-- info: 'Max.IndependentSlabCertificate.retained_left_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabCertificate.retained_left_certificate
