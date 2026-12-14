import Max.Geometry.RotationPolygonSound
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Necessary denominator widths for the captured polygon certificate. -/

namespace Max.RotationPolygonHeight

open Aeneas Aeneas.Std Result
open MaxRotationPolygonSource.rotation_polygon
open AttenuatedPolygonCertificate
open RotationPolygonScan RotationPolygonReplay RotationPolygonSound
open RotationPolygonWords (radix wordValue)

set_option autoImplicit false

/-- A nonzero sum has a nonzero summand whose valuation is at most that of the sum.
The list may contain repetitions and zero or negative summands. -/
theorem exists_term_valuation_le {α : Type} (terms : List α) (value : α → ℚ)
    (nonzero : (terms.map value).sum ≠ 0) :
    ∃ t ∈ terms, value t ≠ 0 ∧ padicValRat 2 (value t) ≤ padicValRat 2 (terms.map value).sum := by
  induction terms with
  | nil => simp at nonzero
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons] at nonzero ⊢
    by_cases hhead : value head = 0
    · simp only [hhead, zero_add] at nonzero ⊢
      obtain ⟨t, ht, nz, le⟩ := ih nonzero
      exact ⟨t, List.mem_cons_of_mem _ ht, nz, le⟩
    by_cases htail : (tail.map value).sum = 0
    · exact ⟨head, by simp, hhead, by simp [htail]⟩
    have hmin := padicValRat.min_le_padicValRat_add (p := 2) nonzero
    rcases le_total (padicValRat 2 (value head)) (padicValRat 2 (tail.map value).sum) with h | h
    · exact ⟨head, by simp, hhead, min_eq_left h ▸ hmin⟩
    · obtain ⟨t, ht, nz, le⟩ := ih htail
      exact ⟨t, List.mem_cons_of_mem _ ht, nz, le.trans (min_eq_right h ▸ hmin)⟩

private theorem odd_nat_valuation {n : ℕ} (odd : ¬ 2 ∣ n) :
    padicValRat 2 (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd odd]
  rfl

private theorem valuation_two : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide)

private theorem valuation_three : padicValRat 2 (3 : ℚ) = 0 :=
  odd_nat_valuation (n := 3) (by decide)

private theorem valuation_five : padicValRat 2 (5 : ℚ) = 0 :=
  odd_nat_valuation (n := 5) (by decide)

private theorem valuation_four : padicValRat 2 (4 : ℚ) = 2 := by
  have four : (4 : ℚ) = 2 ^ 2 := by norm_num
  rw [four, padicValRat.pow, valuation_two]
  norm_num

private theorem damping_valuation {b : ℕ} (positive : 0 < b) :
    damping b ≠ 0 ∧ padicValRat 2 (damping b) = -(b : ℤ) := by
  have large : 1 < (2 : ℕ) ^ b := one_lt_pow₀ (by decide) positive.ne'
  have odd : ¬ 2 ∣ (2 : ℕ) ^ b - 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    rw [pow_succ, Nat.dvd_iff_mod_eq_zero]
    have hp : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
    omega
  have fraction : damping b = (((2 : ℕ) ^ b - 1 : ℕ) : ℚ) / (2 : ℚ) ^ b := by
    rw [damping, Nat.cast_sub large.le]
    push_cast
    field_simp
  have numerator : ((((2 : ℕ) ^ b - 1 : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast (Nat.sub_ne_zero_of_lt large)
  have denominator : ((2 : ℚ) ^ b) ≠ 0 := by positivity
  refine ⟨by rw [fraction]; exact div_ne_zero numerator denominator, ?_⟩
  rw [fraction, padicValRat.div numerator denominator, odd_nat_valuation odd,
    padicValRat.pow, valuation_two, mul_one, zero_sub]

/-- The first component of the transported literal reset anchor. -/
theorem anchor_transport_x (b : ℕ) :
    (transform (damping b) anchor).1 = 3 * ((2 : ℚ) ^ b - 1) / (20 * (2 : ℚ) ^ b) := by
  norm_num [transform, damping, anchor]
  field_simp
  ring

/-- At positive precision the transported anchor retains exactly b + 2 denominator
factors of two. -/
theorem anchor_transport_valuation {b : ℕ} (positive : 0 < b) :
    (transform (damping b) anchor).1 ≠ 0 ∧
      padicValRat 2 (transform (damping b) anchor).1 = -((b : ℤ) + 2) := by
  have hx : (transform (damping b) anchor).1 = damping b * (3 / 20 : ℚ) := by
    unfold transform anchor
    dsimp only
    ring
  have h20 : padicValRat 2 (20 : ℚ) = 2 := by
    have twenty : (20 : ℚ) = 4 * 5 := by norm_num
    rw [twenty, padicValRat.mul (by norm_num) (by norm_num), valuation_four, valuation_five, add_zero]
  have h320 : padicValRat 2 (3 / 20 : ℚ) = -2 := by
    rw [padicValRat.div (by norm_num) (by norm_num), valuation_three, h20, zero_sub]
  obtain ⟨nz, val⟩ := damping_valuation positive
  rw [hx]
  refine ⟨mul_ne_zero nz (by norm_num), ?_⟩
  rw [padicValRat.mul nz (by norm_num), val, h320]
  omega

private theorem signed_fraction_valuation_lower {n : ℤ} {d : ℕ}
    (nonzero : (n : ℚ) / d ≠ 0) :
    -(padicValNat 2 d : ℤ) ≤ padicValRat 2 ((n : ℚ) / d) := by
  obtain ⟨hn, hd⟩ := div_ne_zero_iff.mp nonzero
  rw [padicValRat.div hn hd, padicValRat.of_int, padicValRat.of_nat]
  omega

private theorem exponent_lt_bit_size {d : ℕ} (positive : 0 < d) : padicValNat 2 d < d.size := by
  have divisible := (padicValNat_dvd_iff_le positive.ne').mpr (le_refl (padicValNat 2 d))
  exact Nat.lt_size.mpr (Nat.le_of_dvd positive divisible)

private theorem bit_size_le_word_limit {d width : ℕ} (fits : d < radix ^ width) :
    d.size ≤ 32 * width := by
  apply Nat.size_le.mpr
  simpa only [radix, pow_mul] using fits

private def rowIndex {w : PolygonWitness} (same : w.rotation.length = w.vertices.length)
    (i : Fin w.vertices.length) : Fin w.rotation.length :=
  ⟨i.val, same.symm ▸ i.isLt⟩

private theorem accepted_row_exact {p : RotationResetPolygon} {r : PolygonRegistration}
    {l : PolygonLimits} {w : PolygonWitness} (h : Accepted p r l w) (i : Fin w.vertices.length) :
    ExactRow (vertexCoordinates w.vertices)
      (transform (damping r.precision.val) (vertexValue (vertexAt w.vertices i)))
      (rowTerms w.vertices (rowAt w.rotation (rowIndex h.scans.row_count i))) := by
  have vertex_limit : w.vertices.length ≤ 4096 :=
    h.scans.vertex_count.2.trans (h.admitted.limits_eq ▸ h.admitted.profile.vertices.2)
  let idx := Usize.ofNat i.val (i.isLt.le.trans (vertex_limit.trans (by decide)))
  have hi : idx.val = i.val := UScalar.ofNatCore_val_eq _
  have hv : idx.val < w.vertices.length := hi ▸ i.isLt
  have hr : idx.val < w.rotation.length := h.scans.row_count.symm ▸ hv
  have positive : ∀ v ∈ w.vertices.val, 0 < wordValue v.denominator :=
    fun v hv => (h.vertices v hv).denominator_pos
  have exactRow := (check_row_sound w.vertices idx (rowAt w.rotation ⟨idx.val, hr⟩)
    p.limits.weight_words p.damping r.precision.val hv positive h.admitted.numerator
    h.admitted.rotation_denominator (h.scans.rows idx hr)).2
  simpa only [hi, vertexAt, rowIndex] using exactRow

private theorem accepted_anchor {p : RotationResetPolygon} {r : PolygonRegistration}
    {l : PolygonLimits} {w : PolygonWitness} (h : Accepted p r l w) :
    ∃ i : Fin w.vertices.length, vertexValue (vertexAt w.vertices i) = anchor := by
  obtain ⟨i, hit⟩ := h.scans.geometry.anchor
  exact ⟨i, is_anchor_sound _ (h.vertices _ (List.getElem_mem i.isLt)).denominator_pos hit⟩

/-- The first coordinate is selected by false and the second by true. -/
private def coordinate (axis : Bool) (v : Vertex) : ℚ :=
  if axis then v.2 else v.1

private def weightedCoordinate (vertices : Slice PolygonVertex) (row : PolygonRotationRow)
    (axis : Bool) (t : PolygonWeight) : ℚ :=
  ((integerValue t.numerator : ℚ) / (wordValue row.denominator : ℚ)) *
    coordinate axis (termVertex vertices t)

private theorem exact_row_coordinate {vertices : Slice PolygonVertex} {row : PolygonRotationRow}
    {target : Vertex} (h : ExactRow (vertexCoordinates vertices) target (rowTerms vertices row))
    (axis : Bool) :
    ((row.terms.val.take row.term_count.val).map (weightedCoordinate vertices row axis)).sum =
      coordinate axis target := by
  change ((row.terms.val.take row.term_count.val).map (fun t =>
    ((integerValue t.numerator : ℚ) / (wordValue row.denominator : ℚ)) *
      coordinate axis (termVertex vertices t))).sum = coordinate axis target
  cases axis
  · simpa [coordinate, rowTerms, List.map_map, Function.comp_def] using h.sum_x
  · simpa [coordinate, rowTerms, List.map_map, Function.comp_def] using h.sum_y

private theorem weighted_valuation_lower {vertices : Slice PolygonVertex}
    {row : PolygonRotationRow} {axis : Bool} {t : PolygonWeight}
    (index : t.vertex.val < vertices.length) (nonzero : weightedCoordinate vertices row axis t ≠ 0) :
    let x := coordinate axis (vertexValue (vertexAt vertices ⟨t.vertex.val, index⟩))
    x ≠ 0 ∧ padicValRat 2 x - (padicValNat 2 (wordValue row.denominator) : ℤ) ≤
      padicValRat 2 (weightedCoordinate vertices row axis t) := by
  have vertex_eq : termVertex vertices t = vertexValue (vertexAt vertices ⟨t.vertex.val, index⟩) := by
    simp [termVertex, List.getElem?_eq_getElem index, vertexAt]
  simp only [weightedCoordinate, vertex_eq] at nonzero ⊢
  have hw := left_ne_zero_of_mul nonzero
  have hx := right_ne_zero_of_mul nonzero
  have weight_lower := signed_fraction_valuation_lower hw
  refine ⟨hx, ?_⟩
  rw [padicValRat.mul hw hx]
  omega

/-- The actual anchor row has a used term with sufficient combined denominator valuation.
Each positive raw denominator needs one more bit than its valuation. -/
theorem accepted_anchor_denominator_floor {p : RotationResetPolygon} {r : PolygonRegistration}
    {l : PolygonLimits} {w : PolygonWitness}
    (registration : RotationResetPolygon.register r l = ok (.Ok p))
    (verification : RotationResetPolygon.verify p w = ok (.Ok ())) :
    ∃ (i : Fin w.vertices.length) (j : Fin w.rotation.length) (t : PolygonWeight)
      (index : t.vertex.val < w.vertices.length),
      i.val = j.val ∧ vertexValue (vertexAt w.vertices i) = anchor ∧
      let row := rowAt w.rotation j
      let d := wordValue (vertexAt w.vertices ⟨t.vertex.val, index⟩).denominator
      let e := wordValue row.denominator
      t ∈ row.terms.val.take row.term_count.val ∧
      r.precision.val + 2 ≤ padicValNat 2 d + padicValNat 2 e ∧
      r.precision.val + 4 ≤ d.size + e.size := by
  have h := accepted registration verification
  obtain ⟨i, anchor_eq⟩ := accepted_anchor h
  let j := rowIndex h.scans.row_count i
  let row := rowAt w.rotation j
  have check := h.rows j
  have x_eq := exact_row_coordinate (accepted_row_exact h i) false
  change ((row.terms.val.take row.term_count.val).map (weightedCoordinate w.vertices row false)).sum =
    (transform (damping r.precision.val) (vertexValue (vertexAt w.vertices i))).1 at x_eq
  rw [anchor_eq] at x_eq
  obtain ⟨target_nz, target_val⟩ := anchor_transport_valuation h.admitted.precision.1
  obtain ⟨t, used, nz, val⟩ := exists_term_valuation_le _ _ (x_eq ▸ target_nz)
  rw [x_eq, target_val] at val
  have index := (check.terms t used).index_lt
  let v := vertexAt w.vertices ⟨t.vertex.val, index⟩
  have valid := h.vertices v (List.getElem_mem index)
  let d := wordValue v.denominator
  let e := wordValue row.denominator
  obtain ⟨xnz, lower⟩ := weighted_valuation_lower index nz
  change (integerValue v.x : ℚ) / d ≠ 0 at xnz
  change padicValRat 2 ((integerValue v.x : ℚ) / d) - (padicValNat 2 e : ℤ) ≤
    padicValRat 2 (weightedCoordinate w.vertices row false t) at lower
  have xlower := signed_fraction_valuation_lower xnz
  have combined : r.precision.val + 2 ≤ padicValNat 2 d + padicValNat 2 e := by omega
  have dsize : padicValNat 2 d < d.size := exponent_lt_bit_size valid.denominator_pos
  have esize : padicValNat 2 e < e.size := exponent_lt_bit_size check.denominator_pos
  have bits : r.precision.val + 4 ≤ d.size + e.size := by omega
  exact ⟨i, j, t, index, rfl, anchor_eq, used, combined, bits⟩

/-- The configured coordinate and weight widths must accommodate both strict raw bounds. -/
theorem accepted_anchor_word_floor {p : RotationResetPolygon} {r : PolygonRegistration}
    {l : PolygonLimits} {w : PolygonWitness}
    (registration : RotationResetPolygon.register r l = ok (.Ok p))
    (verification : RotationResetPolygon.verify p w = ok (.Ok ())) :
    r.precision.val + 4 ≤ 32 * (l.coordinate_words.val + l.weight_words.val) := by
  have h := accepted registration verification
  obtain ⟨_, j, t, index, _, _, _, _, bits⟩ := accepted_anchor_denominator_floor registration verification
  have v_fits := (h.vertices (vertexAt w.vertices ⟨t.vertex.val, index⟩)
    (List.getElem_mem index)).denominator_fits
  have r_fits := (h.rows j).denominator_fits
  rw [Nat.mul_add]
  exact bits.trans (Nat.add_le_add (bit_size_le_word_limit v_fits) (bit_size_le_word_limit r_fits))

private theorem exists_least_coordinate {p : RotationResetPolygon} {r : PolygonRegistration}
    {l : PolygonLimits} {w : PolygonWitness} (h : Accepted p r l w) :
    ∃ (i : Fin w.vertices.length) (axis : Bool),
      coordinate axis (vertexValue (vertexAt w.vertices i)) ≠ 0 ∧
      ∀ (j : Fin w.vertices.length) (other : Bool),
        coordinate other (vertexValue (vertexAt w.vertices j)) ≠ 0 →
          padicValRat 2 (coordinate axis (vertexValue (vertexAt w.vertices i))) ≤
            padicValRat 2 (coordinate other (vertexValue (vertexAt w.vertices j))) := by
  let value (key : Fin w.vertices.length × Bool) :=
    coordinate key.2 (vertexValue (vertexAt w.vertices key.1))
  let nonzero := Finset.univ.filter fun key => value key ≠ 0
  obtain ⟨a, anchor_eq⟩ := accepted_anchor h
  have nonempty : nonzero.Nonempty := by
    refine ⟨(a, false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    norm_num [value, anchor_eq, coordinate, anchor]
  obtain ⟨⟨i, axis⟩, selected, least⟩ :=
    Finset.exists_min_image nonzero (fun key => padicValRat 2 (value key)) nonempty
  refine ⟨i, axis, (Finset.mem_filter.mp selected).2, fun j other nz => least (j, other) ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, nz⟩

private theorem scaled_mixture_valuation {b : ℕ} {x y off_diagonal : ℚ}
    (positive : 0 < b) (coefficient : off_diagonal = 4 ∨ off_diagonal = -4)
    (hx : x ≠ 0) (least : y ≠ 0 → padicValRat 2 x ≤ padicValRat 2 y) :
    let target := damping b * (3 * x + off_diagonal * y) / 5
    target ≠ 0 ∧ padicValRat 2 target = padicValRat 2 x - (b : ℤ) := by
  have nx := mul_ne_zero (by norm_num : (3 : ℚ) ≠ 0) hx
  have vx : padicValRat 2 (3 * x) = padicValRat 2 x := by
    rw [padicValRat.mul (by norm_num) hx, valuation_three, zero_add]
  have mixture : 3 * x + off_diagonal * y ≠ 0 ∧
      padicValRat 2 (3 * x + off_diagonal * y) = padicValRat 2 x := by
    by_cases hy : y = 0
    · simpa only [hy, mul_zero, add_zero] using And.intro nx vx
    have nc : off_diagonal ≠ 0 := by rcases coefficient with rfl | rfl <;> norm_num
    have vc : padicValRat 2 off_diagonal = 2 := by
      rcases coefficient with rfl | rfl
      · exact valuation_four
      · rw [padicValRat.neg, valuation_four]
    have strict : padicValRat 2 (3 * x) < padicValRat 2 (off_diagonal * y) := by
      rw [vx, padicValRat.mul nc hy, vc]
      have le := least hy
      omega
    have nz : 3 * x + off_diagonal * y ≠ 0 := by
      intro zero
      have same := congrArg (padicValRat 2) (eq_neg_of_add_eq_zero_left zero)
      rw [padicValRat.neg] at same
      exact (ne_of_lt strict) same
    exact ⟨nz, (padicValRat.add_eq_of_lt nz nx (mul_ne_zero nc hy) strict).trans vx⟩
  obtain ⟨nDamp, vDamp⟩ := damping_valuation positive
  have nProduct := mul_ne_zero nDamp mixture.1
  have nFive : (5 : ℚ) ≠ 0 := by norm_num
  refine ⟨div_ne_zero nProduct nFive, ?_⟩
  rw [padicValRat.div nProduct nFive, padicValRat.mul nDamp mixture.1,
    vDamp, mixture.2, valuation_five]
  omega

private theorem transport_valuation {b : ℕ} {axis : Bool} {v : Vertex}
    (positive : 0 < b) (nz : coordinate axis v ≠ 0)
    (least : coordinate (!axis) v ≠ 0 →
      padicValRat 2 (coordinate axis v) ≤ padicValRat 2 (coordinate (!axis) v)) :
    let target := coordinate axis (transform (damping b) v)
    target ≠ 0 ∧ padicValRat 2 target = padicValRat 2 (coordinate axis v) - (b : ℤ) := by
  cases axis
  · exact scaled_mixture_valuation positive (Or.inl rfl) nz least
  · simpa [coordinate, transform, add_comm] using
      scaled_mixture_valuation positive (off_diagonal := -4) (Or.inr rfl) nz least

/-- A coordinate of least valuation loses exactly b valuation levels in its own axis.
Its checked row must supply those factors of two through its shared weight denominator. -/
theorem accepted_weight_denominator_floor {p : RotationResetPolygon} {r : PolygonRegistration}
    {l : PolygonLimits} {w : PolygonWitness}
    (registration : RotationResetPolygon.register r l = ok (.Ok p))
    (verification : RotationResetPolygon.verify p w = ok (.Ok ())) :
    ∃ j : Fin w.rotation.length,
      let e := wordValue (rowAt w.rotation j).denominator
      r.precision.val ≤ padicValNat 2 e ∧ r.precision.val < e.size := by
  have h := accepted registration verification
  obtain ⟨i, axis, nz, least⟩ := exists_least_coordinate h
  let j := rowIndex h.scans.row_count i
  let row := rowAt w.rotation j
  have check := h.rows j
  have sum_eq := exact_row_coordinate (row := row) (accepted_row_exact h i) axis
  obtain ⟨target_nz, target_val⟩ :=
    transport_valuation h.admitted.precision.1 nz (least i (!axis))
  obtain ⟨t, used, term_nz, term_le⟩ := exists_term_valuation_le _ _ (sum_eq ▸ target_nz)
  rw [sum_eq, target_val] at term_le
  have index := (check.terms t used).index_lt
  obtain ⟨coord_nz, lower⟩ := weighted_valuation_lower index term_nz
  have least_term := least ⟨t.vertex.val, index⟩ axis coord_nz
  have exponent : r.precision.val ≤ padicValNat 2 (wordValue row.denominator) := by omega
  exact ⟨j, exponent, exponent.trans_lt (exponent_lt_bit_size check.denominator_pos)⟩

/-- Successful replay requires strictly more weight bits than the registered precision. -/
theorem accepted_weight_word_floor {p : RotationResetPolygon} {r : PolygonRegistration}
    {l : PolygonLimits} {w : PolygonWitness}
    (registration : RotationResetPolygon.register r l = ok (.Ok p))
    (verification : RotationResetPolygon.verify p w = ok (.Ok ())) :
    r.precision.val < 32 * l.weight_words.val := by
  have h := accepted registration verification
  obtain ⟨j, _, bits⟩ := accepted_weight_denominator_floor registration verification
  exact bits.trans_le (bit_size_le_word_limit (h.rows j).denominator_fits)

/-- With one weight limb at precision 32, replay cannot succeed for any witness. -/
theorem precision32_one_weight_word_rejected {p : RotationResetPolygon} {r : PolygonRegistration}
    {l : PolygonLimits} (w : PolygonWitness)
    (precision : r.precision.val = 32) (width : l.weight_words.val = 1)
    (registration : RotationResetPolygon.register r l = ok (.Ok p)) :
    RotationResetPolygon.verify p w ≠ ok (.Ok ()) := by
  intro verification
  have bits := accepted_weight_word_floor registration verification
  rw [precision, width] at bits
  omega

end Max.RotationPolygonHeight

/-- info: 'Max.RotationPolygonHeight.exists_term_valuation_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonHeight.exists_term_valuation_le

/-- info: 'Max.RotationPolygonHeight.anchor_transport_x' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonHeight.anchor_transport_x

/-- info: 'Max.RotationPolygonHeight.anchor_transport_valuation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonHeight.anchor_transport_valuation

/-- info: 'Max.RotationPolygonHeight.accepted_anchor_denominator_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonHeight.accepted_anchor_denominator_floor

/-- info: 'Max.RotationPolygonHeight.accepted_anchor_word_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonHeight.accepted_anchor_word_floor

/-- info: 'Max.RotationPolygonHeight.accepted_weight_denominator_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonHeight.accepted_weight_denominator_floor

/-- info: 'Max.RotationPolygonHeight.accepted_weight_word_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonHeight.accepted_weight_word_floor

/-- info: 'Max.RotationPolygonHeight.precision32_one_weight_word_rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonHeight.precision32_one_weight_word_rejected
