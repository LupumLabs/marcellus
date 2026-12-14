import Max.Generated.SteadyRowSource
import Max.Arithmetic.CompactAdmission
import Max.Heat.CurrentCertificate

/-! The extracted all-cell scan of represented face-current sums. -/

namespace Max.SteadyRow

open Aeneas Aeneas.Std Result ControlFlow WP Max.CompactBinary64
open MaxSteadyRowSource.state (first_unsteady_row first_unsteady_row_loop)

/-- The inputs supplied for one cell by the current-state producer. Exact
values use integer units of the least positive binary64 subnormal. -/
structure ProducedRow (exact : Int) (word : U64) (towardZero : Bool) : Prop where
  finite : FiniteWord word
  nearest : ∀ candidate, FiniteWord candidate →
    |exact - valueUnits word| ≤ |exact - valueUnits candidate|
  outward : towardZero = true ↔ |valueUnits word| < |exact|

private abbrev exceeds (word tolerance : U64) (towardZero : Bool) : Prop :=
  magnitudeCode tolerance < magnitudeCode word ∨
    (magnitudeCode word = magnitudeCode tolerance ∧ towardZero = true)

private theorem exceeds_iff {word tolerance : U64} {towardZero : Bool} {exact : Int}
    (tolFinite : FiniteWord tolerance) (tolNonnegative : 0 ≤ valueUnits tolerance)
    (produced : ProducedRow exact word towardZero) :
    exceeds word tolerance towardZero ↔ valueUnits tolerance < |exact| := by
  unfold exceeds
  rw [← abs_lt_iff_code_lt, ← abs_eq_iff_code_eq, abs_of_nonneg tolNonnegative]
  by_cases tie : |valueUnits word| = valueUnits tolerance
  · simp only [tie, lt_irrefl, false_or, true_and, produced.outward]
  · simp only [tie, false_and, or_false]
    have nearPos := produced.nearest tolerance tolFinite
    have nearNeg := produced.nearest (opposite tolerance) ((finite_opposite tolerance).mpr tolFinite)
    rw [valueUnits_opposite, sub_neg_eq_add] at nearNeg
    have nearestMagnitude : abs (|exact| - |valueUnits word|) ≤
        abs (|exact| - valueUnits tolerance) := by
      refine (abs_abs_sub_abs_le_abs_sub exact (valueUnits word)).trans ?_
      by_cases nonnegative : 0 ≤ exact
      · rwa [abs_of_nonneg nonnegative]
      · rw [abs_of_nonpos (le_of_not_ge nonnegative),
          show -exact - valueUnits tolerance = -(exact + valueUnits tolerance) by omega,
          abs_neg]
        exact nearNeg
    rw [abs_le] at nearestMagnitude
    by_cases below : |exact| ≤ valueUnits tolerance
    · rw [abs_of_nonpos (sub_nonpos.mpr below)] at nearestMagnitude
      omega
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge below))] at nearestMagnitude
      omega

/-- The finite word corresponding to the absolute value used by the producer. -/
def absoluteWord (word : U64) : U64 := if isNegative word then opposite word else word

private theorem valueUnits_absoluteWord (word : U64) :
    valueUnits (absoluteWord word) = |valueUnits word| := by
  unfold absoluteWord
  split
  · rename_i negative
    rw [valueUnits_opposite, abs_of_nonpos]
    by_contra! positive
    simpa [negative] using ((valueUnits_pos_iff word).mp positive).2
  · rename_i nonnegative
    rw [abs_of_nonneg]
    by_contra! negative
    exact nonnegative ((valueUnits_neg_iff word).mp negative).2

/-- The compact producer supplies the same tie bit used by the scan. -/
theorem compact_produces_row (high low : U64) (highFinite : FiniteWord high)
    (lowFinite : FiniteWord low) (rounded : CompactAdmission.RoundedHigh high low) :
    MaxCompactSource.sum.compact.exceeds high low (absoluteWord high) ⦃ bit =>
      ProducedRow (valueUnits high + valueUnits low) high bit ⦄ := by
  have tolFinite : FiniteWord (absoluteWord high) := by
    unfold absoluteWord
    split
    · exact (finite_opposite high).mpr highFinite
    · exact highFinite
  rw [CompactAdmission.comparison high low (absoluteWord high) highFinite lowFinite tolFinite
    (by rw [valueUnits_absoluteWord]; exact abs_nonneg _) rounded, spec_ok]
  refine ⟨highFinite, ?_, ?_⟩
  · intro candidate finite
    simpa using rounded candidate finite
  · rw [decide_eq_true_eq, valueUnits_absoluteWord]

private theorem mask_value (word : U64) :
    (word &&& first_unsteady_row.MAGNITUDE).val = magnitudeCode word := by
  rw [first_unsteady_row.MAGNITUDE.eq_1]
  rfl

private theorem index_eq {α : Type} (xs : Slice α) (index : Usize) (bound : index.val < xs.length) :
    xs.index_usize index = ok xs.val[index.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

private theorem scanStep (rates : Slice U64) (flags : Slice Bool) (same : flags.length = rates.length)
    (tolerance : U64) (index : Usize) (bound : index.val < rates.length) :
    ∃ next : Usize, next.val = index.val + 1 ∧
      first_unsteady_row_loop.body rates flags (tolerance &&& first_unsteady_row.MAGNITUDE) index =
        ok (if exceeds rates.val[index.val] tolerance
            (flags.val[index.val]'(by change index.val < flags.length; rw [same]; exact bound))
            then done (some index) else cont next) := by
  have flagsBound : index.val < flags.length := by omega
  have addBound : index.val + (1#usize : Usize).val ≤ Usize.max := by
    have lengthBound : rates.length ≤ Usize.max := rates.length_ineq
    change index.val + 1 ≤ Usize.max
    omega
  obtain ⟨next, add, nextVal⟩ := spec_imp_exists (Usize.add_spec addBound)
  refine ⟨next, nextVal, ?_⟩
  simp only [first_unsteady_row_loop.body, UScalar.lt_equiv, Slice.len_val, bound, if_true,
    index_eq rates index bound, index_eq flags index flagsBound, lift, bind_tc_ok, UScalar.eq_equiv,
    mask_value, add, exceeds]
  by_cases above : magnitudeCode tolerance < magnitudeCode rates.val[index.val]
  · simp [above]
  · by_cases tie : magnitudeCode rates.val[index.val] = magnitudeCode tolerance
    · cases (flags.val[index.val]'flagsBound) <;> simp [tie]
    · simp [above, tie]

/-- A successful scan has no violating row. A refusal identifies a violating
row and certifies every earlier row in the same index order. -/
def ScanResult {n : Nat} (rows : Fin n → Int) (tolerance : Int) (start : Nat) :
    Option Usize → Prop
  | none => ∀ i, start ≤ i.val → |rows i| ≤ tolerance
  | some index =>
    ∃ bound : index.val < n,
      start ≤ index.val ∧ tolerance < |rows ⟨index.val, bound⟩| ∧
      ∀ i, start ≤ i.val → i.val < index.val → |rows i| ≤ tolerance

private theorem scanLoop (rates : Slice U64) (flags : Slice Bool) (tolerance : U64)
    (same : flags.length = rates.length) (tolFinite : FiniteWord tolerance)
    (tolNonnegative : 0 ≤ valueUnits tolerance) (rows : Fin rates.length → Int)
    (produced : ∀ i : Fin rates.length, ProducedRow (rows i) rates.val[i.val]
      (flags.val[i.val]'(by change i.val < flags.length; rw [same]; exact i.isLt)))
    (start : Usize) :
    ∃ result,
      first_unsteady_row_loop rates flags (tolerance &&& first_unsteady_row.MAGNITUDE) start =
        ok result ∧ ScanResult rows (valueUnits tolerance) start.val result := by
  by_cases bound : start.val < rates.length
  · obtain ⟨next, nextVal, body⟩ := scanStep rates flags same tolerance start bound
    let cell : Fin rates.length := ⟨start.val, bound⟩
    have compare := exceeds_iff tolFinite tolNonnegative (produced cell)
    by_cases above : valueUnits tolerance < |rows cell|
    · refine ⟨some start, ?_, bound, Nat.le_refl _, above, ?_⟩
      · change loop _ start = _
        rw [loop.eq_1, body, if_pos (compare.mpr above)]
      · intro i fromStart earlier
        omega
    · obtain ⟨result, ran, report⟩ := scanLoop rates flags tolerance same tolFinite
        tolNonnegative rows produced next
      refine ⟨result, ?_, ?_⟩
      · change loop _ start = _
        rw [loop.eq_1, body, if_neg (mt compare.mp above)]
        exact ran
      · have extend (i : Fin rates.length) (fromStart : start.val ≤ i.val)
            (later : next.val ≤ i.val → |rows i| ≤ valueUnits tolerance) :
            |rows i| ≤ valueUnits tolerance := by
          by_cases atStart : i.val = start.val
          · have : i = cell := Fin.ext atStart
            simpa only [this] using le_of_not_gt above
          · exact later (by omega)
        cases result with
        | none =>
          intro i fromStart
          exact extend i fromStart (report i)
        | some index =>
          obtain ⟨indexBound, foundAfter, foundAbove, preceding⟩ := report
          refine ⟨indexBound, by omega, foundAbove, ?_⟩
          intro i fromStart earlier
          exact extend i fromStart (fun fromNext => preceding i fromNext earlier)
  · refine ⟨none, ?_, ?_⟩
    · change loop _ start = _
      rw [loop.eq_1]
      simp [first_unsteady_row_loop.body, bound]
    · intro i fromStart
      have := i.isLt
      omega
termination_by rates.length - start.val
decreasing_by omega

/-- With validated tolerance and paired producer inputs, the actual extracted
scan terminates and decides the exact represented sums in original cell order. -/
theorem scan (rates : Slice U64) (flags : Slice Bool) (tolerance : U64)
    (same : flags.length = rates.length) (tolFinite : FiniteWord tolerance)
    (tolNonnegative : 0 ≤ valueUnits tolerance) (rows : Fin rates.length → Int)
    (produced : ∀ i : Fin rates.length, ProducedRow (rows i) rates.val[i.val]
      (flags.val[i.val]'(by change i.val < flags.length; rw [same]; exact i.isLt))) :
    first_unsteady_row rates flags tolerance ⦃ result =>
      ScanResult rows (valueUnits tolerance) 0 result ⦄ := by
  unfold first_unsteady_row
  simp only [lift, bind_tc_ok]
  exact exists_imp_spec (scanLoop rates flags tolerance same tolFinite tolNonnegative rows
    produced 0#usize)

/-- Exact inflow from represented face words, with current positive from tail
to head. An electrode endpoint has no cell row. -/
def representedNetInflow {cells electrodes faces : Nat}
    (tail head : Fin faces → CurrentCertificate.Node cells electrodes)
    (currents : Fin faces → { word : U64 // FiniteWord word }) (cell : Fin cells) : Int :=
  (List.ofFn fun face =>
    let amps := valueUnits (currents face).val
    (if head face = .cell cell then amps else 0) -
      (if tail face = .cell cell then amps else 0)).sum

/-- Every original cell, including a chosen gauge cell, is checked against the
same tolerance for the exact net inflow of the supplied face words. -/
theorem scan_represented (rates : Slice U64) (flags : Slice Bool) (tolerance : U64)
    (same : flags.length = rates.length) (tolFinite : FiniteWord tolerance)
    (tolNonnegative : 0 ≤ valueUnits tolerance) {electrodes faces : Nat}
    (tail head : Fin faces → CurrentCertificate.Node rates.length electrodes)
    (currents : Fin faces → { word : U64 // FiniteWord word })
    (produced : ∀ i : Fin rates.length,
      ProducedRow (representedNetInflow tail head currents i) rates.val[i.val]
        (flags.val[i.val]'(by change i.val < flags.length; rw [same]; exact i.isLt))) :
    first_unsteady_row rates flags tolerance ⦃ result =>
      ScanResult (representedNetInflow tail head currents) (valueUnits tolerance) 0 result ⦄ :=
  scan rates flags tolerance same tolFinite tolNonnegative _ produced

end Max.SteadyRow

/-- info: 'Max.SteadyRow.scan_represented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyRow.scan_represented

/-- info: 'Max.SteadyRow.compact_produces_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.SteadyRow.compact_produces_row
