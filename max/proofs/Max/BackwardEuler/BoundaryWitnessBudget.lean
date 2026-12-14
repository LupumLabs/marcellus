import Max.BackwardEuler.PassiveBoundaryPath
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Size and original-residual arithmetic bounds for the passive boundary path profile.
The packet sizes are allocations for the fixed-width format. An exact packet
also requires all identifiers, metadata and rationals to fit their fields. -/

namespace Max.BoundaryWitnessBudget

set_option autoImplicit false

open scoped BigOperators
open PassiveBoundaryPath (Port owner stencil retainedSlots factorSlots traceSlots)

/-- Counts after binding the sparse factor and the original rows to the admitted stencil. -/
structure Footprint where
  factorEntries : ℕ
  traceEntries : ℕ
  retainedRows : ℕ
  replayVertices : ℕ
  replaySeams : ℕ

private def indexBytes : ℕ := 4
private def rationalBytes : ℕ := 8 + 8

private def indexedRationalBytes : ℕ := indexBytes + rationalBytes

private def countedArrayBytes (entryBytes count : ℕ) : ℕ := 4 + count * entryBytes

def originalRowBytes (nonzeros : ℕ) : ℕ :=
  indexBytes + countedArrayBytes indexedRationalBytes nonzeros

def Footprint.witnessBytes (f : Footprint) : ℕ :=
  let header := 4 + 2 + 2 + 16 + 4 + 2 + 2
  header + countedArrayBytes indexedRationalBytes f.factorEntries +
    countedArrayBytes indexedRationalBytes f.traceEntries + 3 * rationalBytes +
    countedArrayBytes indexBytes f.replayVertices

/-- Allocation for an original row identifier, nonzero count and up to three encoded entries. -/
def Footprint.rowBytesCap (f : Footprint) : ℕ :=
  f.retainedRows * originalRowBytes 3

def Footprint.metadataBytes (f : Footprint) : ℕ :=
  16 + 12 * f.replayVertices + 8 * f.replaySeams

/-- Byte allocation for a packet whose fields fit the fixed-width format. -/
def Footprint.packetBytesCap (f : Footprint) : ℕ :=
  f.witnessBytes + f.rowBytesCap + f.metadataBytes

def Footprint.identityProductsCap (f : Footprint) : ℕ := 3 * f.factorEntries

/-- Replay includes the retained vertices and their forward collar. -/
def replayOwners (k : ℕ) : Finset ℕ := Finset.range (k + 1)

/-- A seam is identified by the smaller of its adjacent owners. -/
def replaySeams (k : ℕ) : Finset ℕ := Finset.range k

/-- Owner-major index in the reference packet, with the positive direction first. -/
def originalSlotId {n : ℕ} (s : Port n × Bool) : ℕ :=
  4 * (owner s.1).val + (if s.1.val < n + 1 then 0 else 2) + (if s.2 then 1 else 0)

theorem original_slot_id_fits {n : ℕ} (cap : n + 1 ≤ 2 ^ 20) (s : Port n × Bool) :
    originalSlotId s < 2 ^ 32 := by
  have vertex := (owner s.1).isLt
  have direction : (if s.1.val < n + 1 then 0 else 2 : ℕ) ≤ 2 := by split <;> decide
  have channel : (if s.2 then 1 else 0 : ℕ) ≤ 1 := by cases s.2 <;> decide
  unfold originalSlotId
  omega

def passiveFootprint (n k : ℕ) (hk : k < n + 1) : Footprint where
  factorEntries := (factorSlots n k hk.le).card
  traceEntries := (traceSlots n k hk).card
  retainedRows := (retainedSlots n k hk.le).card
  replayVertices := (replayOwners k).card
  replaySeams := (replaySeams k).card

/-- The packet covers each original row's stencil with at most three physical entries. -/
theorem replay_row_coverage {n k : ℕ} (hk : k ≤ n + 1) {s : Port n × Bool}
    (retained : s ∈ retainedSlots n k hk) :
    (stencil s).card ≤ 3 ∧ ∀ j ∈ stencil s, (owner j.1).val ∈ replayOwners k := by
  refine ⟨PassiveBoundaryPath.card_stencil s, fun j hj => ?_⟩
  apply Finset.mem_range.mpr
  exact Nat.lt_succ_of_le (PassiveBoundaryPath.replay_radius n k hk s j retained hj)

theorem replay_seam_coverage {n k : ℕ} (hk : k ≤ n + 1) {s : Port n × Bool}
    (retained : s ∈ retainedSlots n k hk)
    (crosses : owner s.1 ≠ owner (PassiveBoundaryPath.step n s.1)) :
    let left := (owner s.1).val
    let right := (owner (PassiveBoundaryPath.step n s.1)).val
    max left right = min left right + 1 ∧ min left right ∈ replaySeams k := by
  dsimp only
  have adjacent := PassiveBoundaryPath.adjacent_owners s.1
  have distinct : (owner s.1).val ≠ (owner (PassiveBoundaryPath.step n s.1)).val :=
    fun same => crosses (Fin.ext same)
  refine ⟨by omega, Finset.mem_range.mpr ?_⟩
  exact lt_of_le_of_lt (min_le_left _ _) (PassiveBoundaryPath.mem_retainedSlots.mp retained)

/-- For rows with representable fields, unique column IDs in the checked stencil
give the original-row byte cap. -/
theorem passive_row_bytes_le {n k : ℕ} (hk : k < n + 1)
    (columns : (Port n × Bool) → Finset (Port n × Bool))
    (registered : ∀ s ∈ retainedSlots n k hk.le, columns s ⊆ stencil s) :
    (∑ s ∈ retainedSlots n k hk.le, originalRowBytes (columns s).card) ≤
      (passiveFootprint n k hk).rowBytesCap := by
  calc
    _ ≤ ∑ _ ∈ retainedSlots n k hk.le, originalRowBytes 3 := by
      apply Finset.sum_le_sum
      intro s hs
      have width := (Finset.card_le_card (registered s hs)).trans (PassiveBoundaryPath.card_stencil s)
      unfold originalRowBytes countedArrayBytes
      gcongr
    _ = _ := by simp [Footprint.rowBytesCap, passiveFootprint]

/-- Allocation for the report's packet when all fields fit their fixed widths,
and the product cap for forming `W D`. -/
theorem passive_ten_budget (n : ℕ) (hk : 10 < n + 1) :
    let f := passiveFootprint n 10 hk
    f.witnessBytes = 576 ∧ f.rowBytesCap = 2720 ∧ f.metadataBytes = 228 ∧
      f.packetBytesCap = 3524 ∧ f.identityProductsCap = 60 := by
  obtain ⟨rows, factor, trace⟩ := PassiveBoundaryPath.ten_slot_counts n hk
  simp [passiveFootprint, Footprint.witnessBytes, Footprint.rowBytesCap, Footprint.metadataBytes,
    Footprint.packetBytesCap, Footprint.identityProductsCap, replayOwners, replaySeams,
    originalRowBytes, countedArrayBytes, indexedRationalBytes, rationalBytes, indexBytes, rows, factor, trace]

/-- A reduced rational fits the signed 64-bit numerator and positive unsigned
64-bit denominator fields. Positivity of the denominator is part of `ℚ`. -/
def RationalFieldFits (q : ℚ) : Prop :=
  -(2 : ℤ) ^ 63 ≤ q.num ∧ q.num < 2 ^ 63 ∧ q.den < 2 ^ 64

def RationalFieldRepresents (x : ℝ) : Prop :=
  ∃ q : ℚ, RationalFieldFits q ∧ (q : ℝ) = x

private theorem mkRat_word_bounds {z : ℤ} {d : ℕ} (hz : z.natAbs < 2 ^ 38)
    (hd : d < 2 ^ 38) (h0 : d ≠ 0) :
    (mkRat z d).num.natAbs < 2 ^ 38 ∧ (mkRat z d).den < 2 ^ 38 := by
  refine ⟨?_, ?_⟩
  · rw [Rat.num_mkRat, if_neg h0]
    exact (Int.natAbs_ediv_le_natAbs _ _).trans_lt hz
  · rw [Rat.den_mkRat, if_neg h0]
    exact (Nat.div_le_self _ _).trans_lt hd

private theorem rationalFieldFits_of_small {q : ℚ} (hn : q.num.natAbs < 2 ^ 38)
    (hd : q.den < 2 ^ 38) : RationalFieldFits q := by
  unfold RationalFieldFits
  omega

private def transportedNumerator (row column : Bool) (a b : ℕ) : ℤ :=
  if row then
    if column then 16 * (b : ℤ) + 18 * (a : ℤ) else 12 * (b : ℤ) - 24 * (a : ℤ)
  else
    if column then 12 * (b : ℤ) - 24 * (a : ℤ) else 9 * (b : ℤ) + 32 * (a : ℤ)

/-- The exact physical transport coefficient at child parameter `a / b`. -/
def transportedRational (row column : Bool) (a b : ℕ) : ℚ :=
  mkRat (transportedNumerator row column a b) (50 * b)

theorem transportedRational_bounds {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) (width : b < 2 ^ 32)
    (row column : Bool) :
    (transportedRational row column a b).num.natAbs < 2 ^ 38 ∧
      (transportedRational row column a b).den < 2 ^ 38 := by
  apply mkRat_word_bounds
  · cases row <;> cases column <;> simp [transportedNumerator] <;> omega
  · omega
  · omega

theorem transportedRational_cast {a b : ℕ} (hb : 0 < b) (row column : Bool) :
    (transportedRational row column a b : ℝ) =
      PassiveBoundaryPath.transported row ((a : ℝ) / (b : ℝ))
        (if column then 0 else 1) (if column then 1 else 0) := by
  have h0 : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hd : ((50 * b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 50 * b ≠ 0 by omega)
  unfold transportedRational
  rw [Rat.cast_mkRat_of_ne_zero _ hd]
  cases row <;> cases column <;> simp [transportedNumerator, PassiveBoundaryPath.transported] <;>
    field_simp <;> ring

private theorem step_ne_self {n : ℕ} (i : Port n) : PassiveBoundaryPath.step n i ≠ i := by
  intro h
  have hv := coe_finRotate (n := 2 * n + 1) i
  change (PassiveBoundaryPath.step n i).val = _ at hv
  rw [h] at hv
  split at hv
  · rename_i hl
    simp [hl] at hv
  · omega

/-- A unit impulse in either source channel exposes the signed coefficient of
that column in the actual original defect row. -/
theorem original_row_transport_coefficient {n : ℕ} (t : Fin (n + 1) → ℝ)
    (i : Port n) (row column : Bool) :
    PassiveBoundaryPath.defect t (PassiveBoundaryPath.impulse (PassiveBoundaryPath.step n i, column))
        (i, row) =
      -PassiveBoundaryPath.transported row (t (owner (PassiveBoundaryPath.step n i)))
        (if column then 0 else 1) (if column then 1 else 0) := by
  rw [PassiveBoundaryPath.original_row]
  have h := (step_ne_self i).symm
  cases column <;> simp [PassiveBoundaryPath.impulse, h]

/-- Every coefficient of an original defect row fits when all child parameters
are declared as `a / b` with `0 ≤ a ≤ b < 2^32` and positive denominator. -/
theorem original_row_fields_fit {n : ℕ} (a b : Fin (n + 1) → ℕ)
    (hb : ∀ j, 0 < b j) (hab : ∀ j, a j ≤ b j) (width : ∀ j, b j < 2 ^ 32)
    (i : Port n) (row : Bool) (s : Port n × Bool) :
    RationalFieldRepresents
      (PassiveBoundaryPath.defect (fun j => (a j : ℝ) / (b j : ℝ))
        (PassiveBoundaryPath.impulse s) (i, row)) := by
  obtain ⟨p, column⟩ := s
  by_cases h : p = PassiveBoundaryPath.step n i
  · subst p
    rw [original_row_transport_coefficient]
    let j := owner (PassiveBoundaryPath.step n i)
    let q := transportedRational row column (a j) (b j)
    have bounds := transportedRational_bounds (hb j) (hab j) (width j) row column
    refine ⟨-q, rationalFieldFits_of_small ?_ ?_, ?_⟩
    · simpa [q] using bounds.1
    · simpa [q] using bounds.2
    · rw [Rat.cast_neg, transportedRational_cast (hb j)]
  · rw [PassiveBoundaryPath.original_row]
    have hr := Ne.symm h
    by_cases hid : (i, row) = (p, column)
    · refine ⟨1, by unfold RationalFieldFits; decide, ?_⟩
      simp [PassiveBoundaryPath.impulse, PassiveBoundaryPath.transported, hr, hid]
    · refine ⟨0, by unfold RationalFieldFits; decide, ?_⟩
      simp [PassiveBoundaryPath.impulse, PassiveBoundaryPath.transported, hr, hid]

/-- At the admissible real parameter `2^-80`, the reduced denominator of the
first transported coefficient is exactly `25 * 2^76`. -/
theorem oversized_transport_den :
    (-transportedRational false false 1 (2 ^ 80)).den = 25 * 2 ^ 76 := by
  decide

theorem oversized_original_row {n : ℕ} (i : Port n) :
    ¬ RationalFieldRepresents
      (PassiveBoundaryPath.defect (fun _ => 1 / (2 : ℝ) ^ 80)
        (PassiveBoundaryPath.impulse (PassiveBoundaryPath.step n i, false)) (i, false)) := by
  rintro ⟨q, hq, hcast⟩
  rw [original_row_transport_coefficient] at hcast
  have he := transportedRational_cast (a := 1) (b := 2 ^ 80) (by decide) false false
  have eq : q = -transportedRational false false 1 (2 ^ 80) := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_neg, he]
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcast
  have hd := hq.2.2
  rw [eq, oversized_transport_den] at hd
  norm_num at hd

/-- The ten-vertex replay can require an oversized coefficient even with every
child parameter in the passive interval. -/
theorem oversized_passive_ten_row (n : ℕ) (hk : 10 < n + 1) :
    let t : Fin (n + 1) → ℝ := fun _ => 1 / (2 : ℝ) ^ 80
    (∀ j, t j ∈ Set.Icc 0 1) ∧
      ∃ s ∈ retainedSlots n 10 hk.le, ∃ j ∈ stencil s,
        ¬ RationalFieldRepresents (PassiveBoundaryPath.defect t (PassiveBoundaryPath.impulse j) s) := by
  dsimp only
  constructor
  · intro j
    constructor <;> norm_num
  · let p : Port n := PassiveBoundaryPath.plus 0
    refine ⟨(p, false), PassiveBoundaryPath.mem_retainedSlots.mpr ?_,
      (PassiveBoundaryPath.step n p, false), by simp [stencil], oversized_original_row p⟩
    simp [p]

/-- The full residual norm includes all four coordinates on every original vertex. -/
theorem original_word_energy_le {vertices : ℕ} (cap : vertices ≤ 2 ^ 20)
    (words : Fin (4 * vertices) → ℤ)
    (range : ∀ i, -(2 : ℤ) ^ 31 ≤ words i ∧ words i < (2 : ℤ) ^ 31) :
    (∑ i, (words i) ^ 2) ≤ (2 : ℤ) ^ 84 := by
  have bound (i : Fin (4 * vertices)) : (words i) ^ 2 ≤ (2 : ℤ) ^ 62 := by
    have limits := range i
    have product := mul_nonneg (show 0 ≤ (2 : ℤ) ^ 31 - words i by linarith only [limits.2])
      (show 0 ≤ (2 : ℤ) ^ 31 + words i by linarith only [limits.1])
    nlinarith only [product]
  have cap' : (vertices : ℤ) ≤ (2 : ℤ) ^ 20 := by exact_mod_cast cap
  calc
    _ ≤ ∑ _ : Fin (4 * vertices), (2 : ℤ) ^ 62 := Finset.sum_le_sum fun i _ => bound i
    _ = (4 * (vertices : ℤ)) * (2 : ℤ) ^ 62 := by simp
    _ ≤ (4 * (2 : ℤ) ^ 20) * (2 : ℤ) ^ 62 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap' (by norm_num)) (by positivity)
    _ = _ := by norm_num

/-- The signed minimum word attains the inclusive upper bound at maximum vertex count. -/
theorem original_word_energy_attained :
    let words : Fin (4 * 2 ^ 20) → ℤ := fun _ => -(2 : ℤ) ^ 31
    (∀ i, -(2 : ℤ) ^ 31 ≤ words i ∧ words i < (2 : ℤ) ^ 31) ∧
      (∑ i, (words i) ^ 2) = (2 : ℤ) ^ 84 := by
  dsimp only
  constructor
  · intro i
    norm_num
  · simp

end Max.BoundaryWitnessBudget

/-- info: 'Max.BoundaryWitnessBudget.passive_ten_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryWitnessBudget.passive_ten_budget

/-- info: 'Max.BoundaryWitnessBudget.passive_row_bytes_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryWitnessBudget.passive_row_bytes_le

/-- info: 'Max.BoundaryWitnessBudget.transportedRational_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryWitnessBudget.transportedRational_bounds

/-- info: 'Max.BoundaryWitnessBudget.original_row_fields_fit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryWitnessBudget.original_row_fields_fit

/-- info: 'Max.BoundaryWitnessBudget.oversized_transport_den' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryWitnessBudget.oversized_transport_den

/-- info: 'Max.BoundaryWitnessBudget.oversized_passive_ten_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryWitnessBudget.oversized_passive_ten_row

/-- info: 'Max.BoundaryWitnessBudget.original_word_energy_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryWitnessBudget.original_word_energy_le

/-- info: 'Max.BoundaryWitnessBudget.original_word_energy_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryWitnessBudget.original_word_energy_attained
