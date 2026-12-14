import Navier.CarrierOccupancy.Certificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite controls for the information shared by the two remesh legs. -/

namespace Navier.CarrierOccupancy.Controls

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

def halves : Partition 2 where
  cut := ![0, 1 / 2, 1]
  zero := by decide
  one := by decide
  ordered := Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

def whole : Partition 1 where
  cut := ![0, 1]
  zero := by decide
  one := by decide
  ordered := Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

def axisAmounts : Fin 2 → Amount ℚ := ![⟨1, 0⟩, ⟨0, 1⟩]

/-- Field zero retains the actual amount. Field one retains the reference amount. -/
def axisProjection (field : Fin 2) (i : Fin 2) : Amount ℚ :=
  if field = 0 then ⟨(axisAmounts i).actual, 0⟩ else ⟨0, (axisAmounts i).reference⟩

/-- Both scalar paths have rational, supported, normalized witnesses. -/
theorem path_each_field (field : Fin 2) :
    ∃ (middle : Fin 1 → Amount ℚ) (first : Fin 1 → Fin 2 → ℚ) (second : Fin 2 → Fin 1 → ℚ),
      SupportedTransfer halves whole (axisProjection field) middle first ∧
      SupportedTransfer whole halves middle (axisProjection field) second := by
  fin_cases field
  · exact ⟨fun _ => ⟨1, 0⟩, fun _ _ => 1, ![![1], ![0]], by decide +kernel, by decide +kernel⟩
  · exact ⟨fun _ => ⟨0, 1⟩, fun _ _ => 1, ![![0], ![1]], by decide +kernel, by decide +kernel⟩

theorem path_all_two_hop_edges :
    ∀ j i, ∃ k, halves.Overlaps whole j k ∧ whole.Overlaps halves k i := by decide +kernel

/-- The direct identity also respects the two-hop relation and acts on both amounts. -/
theorem path_direct :
    ∃ weight : Fin 2 → Fin 2 → ℚ,
      SupportedTransfer halves halves axisAmounts axisAmounts weight ∧
      (∀ i j, weight i j ≠ 0 → ∃ k, halves.Overlaps whole j k ∧ whole.Overlaps halves k i) := by
  exact ⟨![![1, 0], ![0, 1]], by decide +kernel, fun i j _ => path_all_two_hop_edges j i⟩

/-- `path_loses_pair.json`. The single middle cell must hold `(1,1)`, so every
target row receives two equal amounts. This rules out a joint witness at every cap. -/
theorem path_loses_pair :
    ¬ ∃ (middle : Fin 1 → Amount ℝ) (first : Fin 1 → Fin 2 → ℝ) (second : Fin 2 → Fin 1 → ℝ),
      SupportedTransfer halves whole (fun j => (axisAmounts j).ofRat) middle first ∧
      SupportedTransfer whole halves middle (fun i => (axisAmounts i).ofRat) second := by
  rintro ⟨middle, first, second, hFirst, hSecond⟩
  have first_zero : first 0 0 = 1 := by simpa only [Fin.sum_univ_one] using hFirst.normalized 0
  have first_one : first 0 1 = 1 := by simpa only [Fin.sum_univ_one] using hFirst.normalized 1
  have actual : (middle 0).actual = 1 := by
    simpa [Fin.sum_univ_two, axisAmounts, Amount.ofRat, first_zero] using (hFirst.actual 0).symm
  have reference : (middle 0).reference = 1 := by
    simpa [Fin.sum_univ_two, axisAmounts, Amount.ofRat, first_one] using (hFirst.reference 0).symm
  have actual_left := hSecond.actual 0
  have reference_left := hSecond.reference 0
  norm_num [Fin.sum_univ_one, axisAmounts, Amount.ofRat, actual, reference] at actual_left reference_left
  linarith only [actual_left, reference_left]

def flatPartition : Partition 3 where
  cut := ![0, 2 / 5, 3 / 5, 1]
  zero := by decide
  one := by decide
  ordered := Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

def flatSource : Fin 3 → Amount ℚ := ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩]

def flatBadTarget : Fin 2 → Amount ℚ := ![⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩]

private def flatFirst : Fin 3 → Fin 3 → ℚ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

private def flatSecond : Fin 2 → Fin 3 → ℚ := ![![1, 1, 0], ![0, 0, 1]]

/-- `empty_middle_matching_prefix.json`. The middle amount at label one is zero
and its column still normalizes. -/
theorem empty_middle_matching_prefix :
    SupportedTransfer flatPartition flatPartition flatSource flatSource flatFirst ∧
    SupportedTransfer flatPartition halves flatSource axisAmounts flatSecond ∧
    (flatSource 1).carrier = 0 := by decide +kernel

/-- The carrier-only equations of the bad-prefix fixture admit the same two matrices. -/
theorem empty_middle_bad_prefix_carrier :
    SupportedTransfer flatPartition flatPartition
      (fun j => ⟨(flatSource j).carrier, 0⟩) (fun i => ⟨(flatSource i).carrier, 0⟩) flatFirst ∧
    SupportedTransfer flatPartition halves
      (fun j => ⟨(flatSource j).carrier, 0⟩) (fun i => ⟨(flatBadTarget i).carrier, 0⟩) flatSecond := by
  decide +kernel

private theorem flat_overlap : ∀ j i, flatPartition.Overlaps flatPartition j i ↔ j = i := by
  decide +kernel

private theorem flat_first_diagonal {source middle : Fin 3 → Amount ℝ} {first : Fin 3 → Fin 3 → ℝ}
    (h : SupportedTransfer flatPartition flatPartition source middle first) (i j : Fin 3) :
    first i j = if i = j then 1 else 0 := by
  have off_diagonal {k : Fin 3} (hk : k ≠ j) : first k j = 0 :=
    h.support k j (fun hOverlap => hk ((flat_overlap j k).mp hOverlap).symm)
  by_cases hij : i = j
  · subst i
    rw [if_pos rfl]
    calc
      first j j = ∑ k, first k j :=
        (Finset.sum_eq_single j (fun _ _ hk => off_diagonal hk) (fun hj => (hj (Finset.mem_univ j)).elim)).symm
      _ = 1 := h.normalized j
  · rw [if_neg hij, off_diagonal hij]

/-- `empty_middle_bad_prefix.json`. The left target receives the entire first middle
cell and no carrier from the two other cells. Its actual prefix is `1`, while the
target equation demands `1/2`. -/
theorem empty_middle_bad_prefix :
    ¬ ∃ (middle : Fin 3 → Amount ℝ) (first : Fin 3 → Fin 3 → ℝ) (second : Fin 2 → Fin 3 → ℝ),
      SupportedTransfer flatPartition flatPartition (fun j => (flatSource j).ofRat) middle first ∧
      SupportedTransfer flatPartition halves middle (fun i => (flatBadTarget i).ofRat) second := by
  rintro ⟨middle, first, second, hFirst, hSecond⟩
  have middle_actual (i : Fin 3) : (middle i).actual = ((flatSource i).ofRat : Amount ℝ).actual := by
    simpa [flat_first_diagonal hFirst, ite_mul] using (hFirst.actual i).symm
  have right_first : second 1 0 = 0 := hSecond.support 1 0 (by decide +kernel)
  have left_last : second 0 2 = 0 := hSecond.support 0 2 (by decide +kernel)
  have left_first : second 0 0 = 1 := by
    simpa [Fin.sum_univ_two, right_first] using hSecond.normalized 0
  have left := hSecond.actual 0
  norm_num [Fin.sum_univ_three, middle_actual, flatSource, flatBadTarget, Amount.ofRat,
    left_first, left_last] at left

def strictMiddle : Partition 2 where
  cut := ![0, 1 / 5, 1]
  zero := by decide
  one := by decide
  ordered := Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)

theorem strict_pivot_in_middle :
    strictMiddle.cut 1 < halves.cut 1 ∧ halves.cut 1 < strictMiddle.cut (Fin.last 2) := by
  decide +kernel

def strictSourceFields : Fin 3 → Fin 3 → ℚ := ![![1, 0, 1], ![0, 1, 0], ![0, 1 / 2, 1 / 2]]

def strictTargetFields : Fin 2 → Fin 3 → ℚ :=
  ![![3 / 4, 3 / 10, 19 / 20], ![1 / 4, 6 / 5, 11 / 20]]

/-- The reference entry is the sum of the other two fields. Every projection
therefore prescribes the same carrier at each endpoint label. -/
def carrierProjection (field : Fin 3) (fields : Fin 3 → ℚ) : Amount ℚ :=
  ⟨fields field, (fields 0 + fields 1 + fields 2) - fields field⟩

def strictSourceProjection (field : Fin 3) (j : Fin 3) : Amount ℚ :=
  carrierProjection field (strictSourceFields j)

def strictTargetProjection (field : Fin 3) (i : Fin 2) : Amount ℚ :=
  carrierProjection field (strictTargetFields i)

theorem strict_carrier_amounts :
    (∀ field j, (strictSourceProjection field j).carrier = (![2, 1, 1] : Fin 3 → ℚ) j) ∧
    (∀ field i, (strictTargetProjection field i).carrier = 2) := by
  decide +kernel

def strictLeftPrefix : Fin 3 → ℚ := ![4 / 3, 3 / 2, 16 / 9]

def strictLeftFraction : Fin 3 → ℚ := ![1 / 4, 1 / 5, 1 / 10]

private def strictFirstWeight (field : Fin 3) : Fin 2 → Fin 3 → ℚ :=
  let s := strictLeftPrefix field / 2
  ![![s, 0, 0], ![1 - s, 1, 1]]

def strictCertificate (field : Fin 3) : Certificate ℚ 3 2 2 where
  first := strictFirstWeight field
  second := let t := strictLeftFraction field
    ![![1, t], ![0, 1 - t]]
  middle := fun i =>
    let row := strictFirstWeight field i
    let source := strictSourceProjection field
    ⟨∑ j, row j * (source j).actual, ∑ j, row j * (source j).reference⟩

/-- Every field with its carrier complement has an exact two-leg witness.
Each witness crosses the same strict pivot `2` and ends at carrier prefix `4`. -/
theorem strict_pivot_each_field : ∀ field,
    let c := strictCertificate field
    SupportedTransfer flatPartition strictMiddle (strictSourceProjection field) c.middle c.first ∧
    SupportedTransfer strictMiddle halves c.middle (strictTargetProjection field) c.second ∧
    (c.middle 0).carrier = strictLeftPrefix field ∧
    0 < (c.middle 0).carrier ∧ (c.middle 0).carrier < 2 ∧
    (strictTargetProjection field 0).carrier = 2 ∧
    (c.middle 0).carrier + (c.middle 1).carrier = 4 := by
  decide +kernel

private theorem carrier_conservation {n m : ℕ} {origin : Partition n} {destination : Partition m}
    {source : Fin n → Amount ℝ} {target : Fin m → Amount ℝ} {weight : Fin m → Fin n → ℝ}
    (h : SupportedTransfer origin destination source target weight) (i : Fin m) :
    ∑ j, weight i j * (source j).carrier = (target i).carrier := by
  simp [Amount.carrier, mul_add, Finset.sum_add_distrib, h.actual, h.reference]

private theorem strict_left_amounts {source : Fin 3 → Amount ℝ} {middle target : Fin 2 → Amount ℝ}
    {first : Fin 2 → Fin 3 → ℝ} {second : Fin 2 → Fin 2 → ℝ}
    (hFirst : SupportedTransfer flatPartition strictMiddle source middle first)
    (hSecond : SupportedTransfer strictMiddle halves middle target second) :
    let s := first 0 0
    let t := second 0 1
    let u := s + t * (1 - s)
    (target 0).actual = u * (source 0).actual + t * ((source 1).actual + (source 2).actual) ∧
    (target 0).carrier = u * (source 0).carrier + t * ((source 1).carrier + (source 2).carrier) ∧
    (middle 0).carrier = s * (source 0).carrier := by
  intro s t u
  have blocked_one : first 0 1 = 0 := hFirst.support 0 1 (by decide +kernel)
  have blocked_two : first 0 2 = 0 := hFirst.support 0 2 (by decide +kernel)
  have blocked_left : second 1 0 = 0 := hSecond.support 1 0 (by decide +kernel)
  have right_zero : first 1 0 = 1 - s := by
    have normalized := hFirst.normalized 0
    change first 1 0 = 1 - first 0 0
    rw [Fin.sum_univ_two] at normalized
    linarith only [normalized]
  have right_one : first 1 1 = 1 := by
    simpa [Fin.sum_univ_two, blocked_one] using hFirst.normalized 1
  have right_two : first 1 2 = 1 := by
    simpa [Fin.sum_univ_two, blocked_two] using hFirst.normalized 2
  have left_first : second 0 0 = 1 := by
    simpa [Fin.sum_univ_two, blocked_left] using hSecond.normalized 0
  have left_eq (read : Amount ℝ → ℝ)
      (first_eq : ∀ i, ∑ j, first i j * read (source j) = read (middle i))
      (second_eq : ∑ i, second 0 i * read (middle i) = read (target 0)) :
      read (target 0) = u * read (source 0) + t * (read (source 1) + read (source 2)) := by
    have first_left := first_eq 0
    have first_right := first_eq 1
    simp only [Fin.sum_univ_three, blocked_one, blocked_two, zero_mul, add_zero] at first_left
    simp only [Fin.sum_univ_three, right_zero, right_one, right_two, one_mul] at first_right
    rw [Fin.sum_univ_two, left_first, one_mul, ← first_left, ← first_right] at second_eq
    rw [← second_eq]
    change s * read (source 0) + t * ((1 - s) * read (source 0) + read (source 1) +
      read (source 2)) = (s + t * (1 - s)) * read (source 0) + t * (read (source 1) + read (source 2))
    ring
  refine ⟨left_eq Amount.actual hFirst.actual (hSecond.actual 0),
    left_eq Amount.carrier (carrier_conservation hFirst) (carrier_conservation hSecond 0), ?_⟩
  simpa only [Fin.sum_univ_three, blocked_one, blocked_two, zero_mul, add_zero] using
    (carrier_conservation hFirst 0).symm

/-- With this geometry and the carrier fixed, each projected target moment forces
its own predecessor and fraction of the second middle cell sent left. -/
theorem strict_pivot_field_forces_predecessor (field : Fin 3)
    {middle : Fin 2 → Amount ℝ} {first : Fin 2 → Fin 3 → ℝ} {second : Fin 2 → Fin 2 → ℝ}
    (hFirst : SupportedTransfer flatPartition strictMiddle
      (fun j => (strictSourceProjection field j).ofRat) middle first)
    (hSecond : SupportedTransfer strictMiddle halves middle
      (fun i => (strictTargetProjection field i).ofRat) second) :
    second 0 1 = (strictLeftFraction field : ℝ) ∧
    (middle 0).carrier = (strictLeftPrefix field : ℝ) := by
  obtain ⟨actual, carrier, left_prefix⟩ := strict_left_amounts hFirst hSecond
  have fraction : second 0 1 = (strictLeftFraction field : ℝ) := by
    fin_cases field <;>
      norm_num [strictSourceProjection, strictTargetProjection, carrierProjection, strictSourceFields,
        strictTargetFields, strictLeftFraction, Amount.ofRat, Amount.carrier, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at actual carrier ⊢ <;>
      linarith only [actual, carrier]
  refine ⟨fraction, ?_⟩
  rw [fraction] at carrier
  fin_cases field <;>
    norm_num [strictSourceProjection, strictTargetProjection, carrierProjection, strictSourceFields,
      strictTargetFields, strictLeftFraction, strictLeftPrefix, Amount.ofRat, Amount.carrier,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      at carrier left_prefix ⊢ <;>
    linarith only [carrier, left_prefix]

/-- A third nonnegative field completes the shared carrier. All three independent
witnesses have the same pivot and right prefix. Their forced left prefixes differ,
even when the projected transfers can choose their own matrices. -/
theorem strict_pivot_loses_joint_predecessor :
    ¬ ∃ x : ℝ, ∀ field,
      ∃ (middle : Fin 2 → Amount ℝ) (first : Fin 2 → Fin 3 → ℝ) (second : Fin 2 → Fin 2 → ℝ),
        SupportedTransfer flatPartition strictMiddle
          (fun j => (strictSourceProjection field j).ofRat) middle first ∧
        SupportedTransfer strictMiddle halves middle
          (fun i => (strictTargetProjection field i).ofRat) second ∧ (middle 0).carrier = x := by
  rintro ⟨x, h⟩
  obtain ⟨_, _, _, hFirstZero, hSecondZero, hPrefixZero⟩ := h 0
  obtain ⟨_, _, _, hFirstOne, hSecondOne, hPrefixOne⟩ := h 1
  have hZero := hPrefixZero.symm.trans (strict_pivot_field_forces_predecessor 0 hFirstZero hSecondZero).2
  have hOne := hPrefixOne.symm.trans (strict_pivot_field_forces_predecessor 1 hFirstOne hSecondOne).2
  norm_num [strictLeftPrefix] at hZero hOne
  linarith only [hZero, hOne]

/-- Even with separate projected middle records, the three field projections
have no common pair of transfer matrices. -/
theorem strict_pivot_no_shared_matrices :
    ¬ ∃ (first : Fin 2 → Fin 3 → ℝ) (second : Fin 2 → Fin 2 → ℝ),
      ∀ field, ∃ middle : Fin 2 → Amount ℝ,
        SupportedTransfer flatPartition strictMiddle
          (fun j => (strictSourceProjection field j).ofRat) middle first ∧
        SupportedTransfer strictMiddle halves middle
          (fun i => (strictTargetProjection field i).ofRat) second := by
  rintro ⟨first, second, h⟩
  obtain ⟨_, hFirstZero, hSecondZero⟩ := h 0
  obtain ⟨_, hFirstOne, hSecondOne⟩ := h 1
  have hZero := (strict_pivot_field_forces_predecessor 0 hFirstZero hSecondZero).1
  have hOne := (strict_pivot_field_forces_predecessor 1 hFirstOne hSecondOne).1
  norm_num [strictLeftFraction] at hZero hOne
  linarith only [hZero, hOne]

end Navier.CarrierOccupancy.Controls
