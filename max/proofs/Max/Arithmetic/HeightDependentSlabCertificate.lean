import Max.Arithmetic.HeightDependentSlabGeometry
import Max.Remeshing.IndependentSlabCertificate

/-! The captured height-dependent row, its two physical action orders, and its
signed ownership defect against the complete overlap. -/

namespace Max.HeightDependentSlabCertificate

open Aeneas Aeneas.Std Result MaxIndependentSlabSource
open Max.IndependentSlabCertificate (ownerIntersection owner_partition actualCount expectedCount
  ownerDefect pointDefect decodeRow retained_left_owner_defects)
open Max.IndependentSlabGeometry (Point intersection intersectionLeft intersectionRight current
  intersectionLeft_measurable intersectionRight_measurable integral_intersection_partition)
open Max.HeightDependentSlabGeometry (field pairing_integrable)
open Max.IndependentSlabNative (selected emit_height_dependent_row_exact)
open Max.MixedPairing Matrix MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def physicalPairing (s : Set Point) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  ∫ p in s, ⟪current i p, field e p⟫_ℝ

def ownedAction (keepLeft keepRight : Bool) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  (actualCount keepLeft keepRight .left : ℝ) * physicalPairing (ownerIntersection .left) i e +
    (actualCount keepLeft keepRight .right : ℝ) * physicalPairing (ownerIntersection .right) i e

def ledgerAction (keepLeft keepRight : Bool) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  (ownerDefect keepLeft keepRight .left : ℝ) * physicalPairing (ownerIntersection .left) i e +
    (ownerDefect keepLeft keepRight .right : ℝ) * physicalPairing (ownerIntersection .right) i e

theorem physical_pairing_partition (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    physicalPairing intersection i e =
      physicalPairing (ownerIntersection .left) i e + physicalPairing (ownerIntersection .right) i e :=
  integral_intersection_partition (pairing_integrable i e)

theorem owned_sub_full_eq_ledger (keepLeft keepRight : Bool) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    ownedAction keepLeft keepRight i e - physicalPairing intersection i e =
      ledgerAction keepLeft keepRight i e := by
  rw [physical_pairing_partition]
  simp only [ownedAction, ledgerAction, ownerDefect, expectedCount, Int.cast_sub, Int.cast_one]
  ring

/-- The owner ledger integrates its signed multiplicity against the height-dependent density. -/
theorem ledger_integral (keepLeft keepRight : Bool) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    ledgerAction keepLeft keepRight i e =
      ∫ p, (pointDefect keepLeft keepRight p : ℝ) * ⟪current i p, field e p⟫_ℝ := by
  let density (p : Point) := ⟪current i p, field e p⟫_ℝ
  let left (p : Point) := (ownerDefect keepLeft keepRight .left : ℝ) * density p
  let right (p : Point) := (ownerDefect keepLeft keepRight .right : ℝ) * density p
  have left_subset : ownerIntersection .left ⊆ intersection := by
    rw [owner_partition.1]
    exact Set.subset_union_left
  have right_subset : ownerIntersection .right ⊆ intersection := by
    rw [owner_partition.1]
    exact Set.subset_union_right
  have left_measurable : MeasurableSet (ownerIntersection .left) := intersectionLeft_measurable
  have right_measurable : MeasurableSet (ownerIntersection .right) := intersectionRight_measurable
  have left_integrable : Integrable ((ownerIntersection .left).indicator left) :=
    (integrable_indicator_iff left_measurable).mpr
      (((pairing_integrable i e).mono_set left_subset).const_mul _)
  have right_integrable : Integrable ((ownerIntersection .right).indicator right) :=
    (integrable_indicator_iff right_measurable).mpr
      (((pairing_integrable i e).mono_set right_subset).const_mul _)
  have integrand : (fun p => (pointDefect keepLeft keepRight p : ℝ) * density p) =
      (fun p => (ownerIntersection .left).indicator left p + (ownerIntersection .right).indicator right p) := by
    funext p
    by_cases in_left : p ∈ ownerIntersection .left <;> by_cases in_right : p ∈ ownerIntersection .right <;>
      simp [pointDefect, in_left, in_right, left, right, Int.cast_add, add_mul]
  change ledgerAction keepLeft keepRight i e = ∫ p, (pointDefect keepLeft keepRight p : ℝ) * density p
  rw [integrand, integral_add left_integrable right_integrable]
  simp only [integral_indicator left_measurable, integral_indicator right_measurable,
    left, right, integral_const_mul, ledgerAction, physicalPairing, density]

private theorem decoded_action (keepLeft keepRight : Bool) (a b : I32)
    (aVal : a.val = 42 * (selected keepLeft + selected keepRight))
    (bVal : b.val = -11 * selected keepLeft - 7 * selected keepRight) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    mixed (decodeRow 48#i32 a b) i e = ownedAction keepLeft keepRight i e := by
  have denominatorValue : (48#i32 : I32).val = 48 := rfl
  simp only [ownedAction, actualCount, physicalPairing, ownerIntersection,
    HeightDependentSlabGeometry.left_action, HeightDependentSlabGeometry.right_action]
  simp [decodeRow, mixed, dotProduct, mulVec, Fin.sum_univ_two, denominatorValue, aVal, bVal]
  ring

/-- All four owner selections execute, and their decoded action and transpose
agree with the selected physical integrals. Stored-minus-full work is the ledger. -/
theorem emit_height_dependent_row_physical (keepLeft keepRight : Bool) :
    ∃ (a b : I32), emit_height_dependent_row keepLeft keepRight = ok (48#i32, a, b) ∧
      0 < (48#i32 : I32).val ∧
      let decoded := decodeRow 48#i32 a b
      ∀ i e, mixed decoded i e = ownedAction keepLeft keepRight i e ∧
        (decodedᵀ *ᵥ i) ⬝ᵥ e = ownedAction keepLeft keepRight i e ∧
        mixed decoded i e - physicalPairing intersection i e = ledgerAction keepLeft keepRight i e := by
  obtain ⟨a, b, execution, aVal, bVal⟩ := emit_height_dependent_row_exact keepLeft keepRight
  refine ⟨a, b, execution, by decide, ?_⟩
  dsimp only
  intro i e
  have action := decoded_action keepLeft keepRight a b aVal bVal i e
  exact ⟨action, (mixed_transpose _ _ _).symm.trans action,
    (congrArg (fun work => work - physicalPairing intersection i e) action).trans
      (owned_sub_full_eq_ledger keepLeft keepRight i e)⟩

/-- The retained left row omits exactly the right contribution. The unit
second-column probe gives positive stored-minus-full work `7 / 48`. -/
theorem retained_left_certificate :
    ∃ (a b : I32), emit_height_dependent_row true false = ok (48#i32, a, b) ∧
      let decoded := decodeRow 48#i32 a b
      (∀ i e, mixed decoded i e = physicalPairing intersectionLeft i e ∧
        (decodedᵀ *ᵥ i) ⬝ᵥ e = physicalPairing intersectionLeft i e ∧
        mixed decoded i e - physicalPairing intersection i e = -physicalPairing intersectionRight i e) ∧
      mixed decoded ![1] ![0, 1] - physicalPairing intersection ![1] ![0, 1] = 7 / 48 := by
  obtain ⟨a, b, execution, _, actions⟩ := emit_height_dependent_row_physical true false
  have retained (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) := actions i e
  have retained_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
      ownedAction true false i e = physicalPairing intersectionLeft i e := by
    simp [ownedAction, actualCount, selected, ownerIntersection]
  have omitted (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
      ledgerAction true false i e = -physicalPairing intersectionRight i e := by
    simp [ledgerAction, retained_left_owner_defects.1, retained_left_owner_defects.2, ownerIntersection]
  have signed (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) := (retained i e).2.2.trans (omitted i e)
  refine ⟨a, b, execution, fun i e => ⟨(retained i e).1.trans (retained_action i e),
    (retained i e).2.1.trans (retained_action i e), signed i e⟩, ?_⟩
  rw [signed, physicalPairing, HeightDependentSlabGeometry.right_action]
  norm_num

end

end Max.HeightDependentSlabCertificate

/-- info: 'Max.HeightDependentSlabCertificate.physical_pairing_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabCertificate.physical_pairing_partition

/-- info: 'Max.HeightDependentSlabCertificate.ledger_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabCertificate.ledger_integral

/-- info: 'Max.HeightDependentSlabCertificate.emit_height_dependent_row_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabCertificate.emit_height_dependent_row_physical

/-- info: 'Max.HeightDependentSlabCertificate.retained_left_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.HeightDependentSlabCertificate.retained_left_certificate
