import Navier.Grid3.PressureDual
import Navier.Arithmetic.TripleRow
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Exact pressure part of a periodic X-normal patch. The centered sample
selects slot zero of all three native tables. The ideal weights, original
pressure words and geometric gauge are kept distinct from the stored outward
weights and the rounded combined normal stress. -/

namespace Navier.Grid3.XPatchPressure

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3.layout
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open FaceTable
open Navier.Semantics.PressureBounds Navier.Semantics.TransientStokes
open scoped NNReal

set_option autoImplicit false

noncomputable section

/-- The exact angle before reducing modulo a turn, at the cell-centred slot. -/
def angle (n m : ℕ) (t : ℝ) (i : Fin n) : ℝ :=
  2 * Real.pi * m * (t - ((i.val : ℝ) + 1 / 2) / n)

private theorem phase_sums {n m : ℕ} (positive : 0 < m) (inside : m < n) (t : ℝ) :
    (∑ i : Fin n, Real.cos (angle n m t i)) = 0 ∧
    (∑ i : Fin n, Real.sin (angle n m t i)) = 0 := by
  have hn : n ≠ 0 := (positive.trans inside).ne'
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n)
  let z : ℂ := (ζ ^ m)⁻¹
  have primitive : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have root : z ^ n = 1 := by
    rw [show z = (ζ ^ m)⁻¹ by rfl, inv_pow, ← pow_mul, Nat.mul_comm m n, pow_mul,
      primitive.pow_eq_one, one_pow, inv_one]
  have nontrivial : z ≠ 1 := by
    intro one
    have smaller : ζ ^ m = 1 := by simpa [z] using congrArg Inv.inv one
    exact Nat.not_dvd_of_pos_of_lt positive inside ((primitive.pow_eq_one_iff_dvd m).1 smaller)
  have geometric : ∑ i : Fin n, z ^ i.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    have telescoped := geom_sum_mul z n
    rw [root, sub_self] at telescoped
    exact (mul_eq_zero.mp telescoped).resolve_right (sub_ne_zero.mpr nontrivial)
  have phase (i : Fin n) : Complex.exp ((angle n m t i : ℂ) * Complex.I) =
      Complex.exp ((angle n m t ⟨0, positive.trans inside⟩ : ℂ) * Complex.I) * z ^ i.val := by
    dsimp only [z, ζ]
    rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
    apply congrArg Complex.exp
    unfold angle
    push_cast
    ring
  have total : (∑ i : Fin n, Complex.exp ((angle n m t i : ℂ) * Complex.I)) = 0 := by
    calc
      _ = ∑ i : Fin n, Complex.exp ((angle n m t ⟨0, positive.trans inside⟩ : ℂ) * Complex.I) *
          z ^ i.val := sum_congr rfl fun i _ => phase i
      _ = 0 := by rw [← mul_sum, geometric, mul_zero]
  constructor
  · simpa only [map_sum, Complex.coe_reAddGroupHom, Complex.exp_ofReal_mul_I_re,
      Complex.zero_re] using congrArg Complex.reAddGroupHom total
  · simpa only [map_sum, Complex.coe_imAddGroupHom, Complex.exp_ofReal_mul_I_im,
      Complex.zero_im] using congrArg Complex.imAddGroupHom total

/-- Exact normalized point weight of the strict band `1 ≤ m ≤ (n−1)/2`. -/
def point (n : ℕ) (plane : ℝ) (i : Fin n) : ℝ :=
  (1 + ∑ m ∈ range ((n - 1) / 2), 2 * Real.cos (angle n (m + 1) plane i)) / n

def integratedMode (n m : ℕ) (start span : ℝ) (i : Fin n) : ℝ :=
  (Real.sin (angle n m (start + span) i) - Real.sin (angle n m start i)) / (Real.pi * m)

/-- Integrated normalized tangent weight over the cyclic span in turns. -/
def integral (n : ℕ) (start span : ℝ) (i : Fin n) : ℝ :=
  (span + ∑ m ∈ range ((n - 1) / 2), integratedMode n (m + 1) start span i) / n

/-- The mode skipped by `weights::integral` contributes exactly zero. -/
theorem integratedMode_zero_of_whole_periods (n m : ℕ) (start span : ℝ) (i : Fin n)
    (k : ℤ) (whole : (m : ℝ) * span = k) : integratedMode n m start span i = 0 := by
  have phase : angle n m (start + span) i = angle n m start i + (k : ℝ) * (2 * Real.pi) := by
    unfold angle
    linear_combination 2 * Real.pi * whole
  rw [integratedMode, phase, Real.sin_add_int_mul_two_pi, sub_self, zero_div]

private theorem included_mode {n m : ℕ} (member : m ∈ range ((n - 1) / 2)) : m + 1 < n := by
  have := mem_range.mp member
  omega

theorem point_sum {n : ℕ} (positive : 0 < n) (plane : ℝ) :
    ∑ i : Fin n, point n plane i = 1 := by
  have zero : ∑ m ∈ range ((n - 1) / 2),
      ∑ i : Fin n, 2 * Real.cos (angle n (m + 1) plane i) = 0 := by
    apply sum_eq_zero
    intro m member
    rw [← mul_sum, (phase_sums (Nat.succ_pos m) (included_mode member) plane).1, mul_zero]
  simp only [point, ← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [sum_comm, zero, add_zero, div_self (by exact_mod_cast positive.ne')]

theorem integral_sum {n : ℕ} (positive : 0 < n) (start span : ℝ) :
    ∑ i : Fin n, integral n start span i = span := by
  have zero : ∑ m ∈ range ((n - 1) / 2), ∑ i : Fin n, integratedMode n (m + 1) start span i = 0 := by
    apply sum_eq_zero
    intro m member
    have startZero := (phase_sums (Nat.succ_pos m) (included_mode member) start).2
    have finishZero := (phase_sums (Nat.succ_pos m) (included_mode member) (start + span)).2
    simp only [integratedMode, ← sum_div, sum_sub_distrib, finishZero, startZero, sub_self, zero_div]
  simp only [integral, ← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm, zero, add_zero, mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast positive.ne')]

structure TurnWords where
  numerator : Std.U32
  denominator : Std.U32

def TurnWords.value (turn : TurnWords) : ℝ := (turn.numerator.val : ℝ) / turn.denominator.val

/-- Original geometry after its native constructors, with tangent order Y,Z. -/
structure Words where
  negative : Bool
  plane : TurnWords
  startY : TurnWords
  startZ : TurnWords
  spanY : TurnWords
  spanZ : TurnWords
  lengthY : Std.U64
  lengthZ : Std.U64

def orientation (words : Words) : ℝ := if words.negative then -1 else 1

def lengthProduct (words : Words) : ℝ :=
  (rationalWord words.lengthY : ℝ) * (rationalWord words.lengthZ : ℝ)

def area (words : Words) : ℝ := lengthProduct words * words.spanY.value * words.spanZ.value

variable {grid : Layout3} (admitted : AdmittedIntegerLayout grid)

def rawWeight (words : Words) (cell : Cells grid) : ℝ :=
  let coords := Coordinates.decode grid admitted cell
  lengthProduct words * point (nx grid) words.plane.value coords.1 *
    integral (ny grid) words.startY.value words.spanY.value coords.2.1 *
    integral (nz grid) words.startZ.value words.spanZ.value coords.2.2

/-- The sign of the pressure in the normal stress and the patch orientation
are each applied once. -/
def signedRow (words : Words) (cell : Cells grid) : ℝ :=
  -orientation words * rawWeight admitted words cell

theorem rawWeight_sum (words : Words) : ∑ cell, rawWeight admitted words cell = area words := by
  have px : 0 < nx grid := by have := admitted.nx_min; omega
  have py : 0 < ny grid := by have := admitted.ny_min; omega
  have pz : 0 < nz grid := by have := admitted.nz_min; omega
  rw [Coordinates.cell_sum grid admitted]
  simp only [rawWeight, Coordinates.decode_flatten, ← sum_mul, ← mul_sum, point_sum px,
    integral_sum py, integral_sum pz, mul_one, area]

/-- The two retained endpoint integers of `PatchWeight3`, in units `2⁻⁴⁸`. -/
structure StoredWeight where
  lower : Std.I64
  upper : Std.I64

def StoredWeight.contains (weight : StoredWeight) (value : ℝ) : Prop :=
  (weight.lower.val : ℝ) / 2 ^ 48 ≤ value ∧ value ≤ (weight.upper.val : ℝ) / 2 ^ 48

structure Tables (grid : Layout3) where
  x : Fin (nx grid) → Fin 2 → StoredWeight
  y : Fin (ny grid) → Fin 2 → StoredWeight
  z : Fin (nz grid) → Fin 2 → StoredWeight

/-- Outward weight facts owed by the source arithmetic, for centre slot zero. -/
structure TablesEnclose (words : Words) (tables : Tables grid) : Prop where
  x : ∀ i, (tables.x i 0).contains (point (nx grid) words.plane.value i)
  y : ∀ i, (tables.y i 0).contains (integral (ny grid) words.startY.value words.spanY.value i)
  z : ∀ i, (tables.z i 0).contains (integral (nz grid) words.startZ.value words.spanZ.value i)

/-- Assemble the precise slot selections of the native diagonal reduction. -/
theorem selected_weight_contains (words : Words) (tables : Tables grid)
    (contains : TablesEnclose words tables) (cell : Cells grid) :
    let coords := Coordinates.decode grid admitted cell
    Layout3.coordinates grid (wordOfFin grid.cells cell) = ok (some (Coordinates.triple grid coords)) ∧
    (tables.x coords.1 0).contains (point (nx grid) words.plane.value coords.1) ∧
    (tables.y coords.2.1 0).contains
      (integral (ny grid) words.startY.value words.spanY.value coords.2.1) ∧
    (tables.z coords.2.2 0).contains
      (integral (nz grid) words.startZ.value words.spanZ.value coords.2.2) :=
  ⟨Coordinates.decode_source grid admitted cell, contains.x _, contains.y _, contains.z _⟩

def decode (words : Cells grid → Std.U64) (cell : Cells grid) : ℝ := rationalWord (words cell)

/-- Exact operands of the native `term` reduction and symbolic `gauge` before
the final real value is enclosed and converted to words. -/
def fold (words : Words) (normal pressure : Cells grid → ℝ) : ℝ :=
  orientation words * (dot (rawWeight admitted words) normal + area words * mean pressure)

/-- Outward native term and gauge endpoints combine by exact addition. A
negative orientation negates after exchanging the two endpoints. -/
theorem fold_enclosed (words : Words) (sample pressure : Cells grid → Std.U64)
    (lower upper : Cells grid → ℝ) (gaugeLo gaugeHi : ℝ)
    (term : ∀ cell, lower cell ≤ rawWeight admitted words cell * decode sample cell ∧
      rawWeight admitted words cell * decode sample cell ≤ upper cell)
    (gauge : gaugeLo ≤ area words * mean (decode pressure) ∧
      area words * mean (decode pressure) ≤ gaugeHi) :
    let lo := (∑ cell, lower cell) + gaugeLo
    let hi := (∑ cell, upper cell) + gaugeHi
    (if words.negative then -hi else lo) ≤ fold admitted words (decode sample) (decode pressure) ∧
    fold admitted words (decode sample) (decode pressure) ≤ (if words.negative then -lo else hi) := by
  have low := add_le_add (sum_le_sum (s := univ) (fun cell _ => (term cell).1)) gauge.1
  have high := add_le_add (sum_le_sum (s := univ) (fun cell _ => (term cell).2)) gauge.2
  change _ ≤ dot (rawWeight admitted words) (decode sample) + _ at low
  change dot (rawWeight admitted words) (decode sample) + _ ≤ _ at high
  by_cases negative : words.negative
  · simpa only [fold, orientation, negative, if_true, neg_one_mul] using
      And.intro (neg_le_neg high) (neg_le_neg low)
  · simpa only [fold, orientation, negative, Bool.false_eq_true, ↓reduceIte, one_mul] using
      And.intro low high

/-- The pressure-only exact fold of the original pressure words agrees with
the signed, mean-centered dual observation. -/
theorem pressure_fold (words : Words) (pressure : Cells grid → Std.U64) :
    fold admitted words (fun i => -decode pressure i) (decode pressure) =
      PressureDual.observe (signedRow admitted words) (decode pressure) := by
  have perCell (i : Cells grid) : signedRow admitted words i * centered (decode pressure) i =
      orientation words * (rawWeight admitted words i * (-decode pressure i)) +
      orientation words * (rawWeight admitted words i * mean (decode pressure)) := by
    unfold signedRow centered
    ring
  simp only [PressureDual.observe, dot, perCell, sum_add_distrib, ← mul_sum, ← sum_mul,
    rawWeight_sum, fold]
  ring

/-- Retain the exact discrepancy of the captured combined normal word from
`viscous - pressure`. -/
theorem fold_with_sample_error (words : Words) (sample pressure : Cells grid → Std.U64)
    (viscous : Cells grid → ℝ) :
    fold admitted words (decode sample) (decode pressure) =
      orientation words * dot (rawWeight admitted words) viscous +
        PressureDual.observe (signedRow admitted words) (decode pressure) +
      orientation words * dot (rawWeight admitted words) (fun i =>
        decode sample i - (viscous i - decode pressure i)) := by
  have decomposition : dot (rawWeight admitted words) (decode sample) =
      dot (rawWeight admitted words) viscous +
      dot (rawWeight admitted words) (fun i => -decode pressure i) +
      dot (rawWeight admitted words) (fun i => decode sample i - (viscous i - decode pressure i)) := by
    simp only [dot, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [← pressure_fold admitted words pressure]
  unfold fold
  rw [decomposition]
  ring

/-- Consume a signed pressure residual for this exact row and these original
pressure words. Native assembly of the residual remains an input. -/
theorem pressure_correction (words : Words) (pressure : Cells grid → Std.U64)
    (c : NavierGrid3Source.cartesian.grid3.Axis3 → ℝ≥0) (k : ℝ)
    (dual pRef residual : Cells grid → ℝ)
    (equation : residual = k • (model grid admitted c).laplacian (decode pressure - pRef)) :
    fold admitted words (fun i => -decode pressure i) (decode pressure) -
      PressureDual.observe (signedRow admitted words) pRef =
      dot dual residual + dot (PressureDual.dualDefect admitted c k (signedRow admitted words) dual)
        (centered (decode pressure - pRef)) := by
  rw [pressure_fold admitted words pressure]
  exact PressureDual.correction_identity admitted c k _ dual _ pRef residual equation

end
end Navier.Grid3.XPatchPressure

/-- info: 'Navier.Grid3.XPatchPressure.integratedMode_zero_of_whole_periods' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPressure.integratedMode_zero_of_whole_periods

/-- info: 'Navier.Grid3.XPatchPressure.rawWeight_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPressure.rawWeight_sum

/-- info: 'Navier.Grid3.XPatchPressure.selected_weight_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPressure.selected_weight_contains

/-- info: 'Navier.Grid3.XPatchPressure.fold_enclosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPressure.fold_enclosed

/-- info: 'Navier.Grid3.XPatchPressure.pressure_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPressure.pressure_fold

/-- info: 'Navier.Grid3.XPatchPressure.fold_with_sample_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPressure.fold_with_sample_error

/-- info: 'Navier.Grid3.XPatchPressure.pressure_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.XPatchPressure.pressure_correction
