import Max.Geometry.RotationPolygonReplayAlgebra
import Max.Geometry.RotationPolygonWords

/-! Geometry checks in the captured polygon verifier. -/

namespace Max.RotationPolygonReplay

open Aeneas Aeneas.Std Result
open AttenuatedPolygonCertificate (InDisk Vertex anchor)
open MaxRotationPolygonSource.rotation_polygon
open MaxRotationPolygonSource.rotation_polygon.words
open RotationPolygonWords

set_option autoImplicit false

/-- Decode a signed magnitude on the wire, including either encoding of zero. -/
def integerValue (integer : PolygonInteger) : ℤ :=
  signedMagnitude integer.negative (wordValue integer.magnitude)

def vertexValue (vertex : PolygonVertex) : Vertex :=
  rationalVertex (integerValue vertex.x) (integerValue vertex.y) (wordValue vertex.denominator)

def vertexCoordinates (vertices : Slice PolygonVertex) : Array Vertex :=
  vertices.val.toArray.map vertexValue

theorem vertexValue_mem {vertices : Slice PolygonVertex} {vertex : PolygonVertex}
    (h : vertex ∈ vertices.val) : vertexValue vertex ∈ vertexCoordinates vertices := by
  simp only [vertexCoordinates, Array.mem_map, List.mem_toArray]
  exact ⟨vertex, h, rfl⟩

structure VertexWordsValid (vertex : PolygonVertex) (width : ℕ) : Prop where
  denominator_pos : 0 < wordValue vertex.denominator
  x_fits : wordValue vertex.x.magnitude < radix ^ width
  y_fits : wordValue vertex.y.magnitude < radix ^ width
  denominator_fits : wordValue vertex.denominator < radix ^ width

theorem vertex_words_valid_sound (vertex : PolygonVertex) (width : U8)
    (run : replay.vertex_words_valid vertex width = ok true) : VertexWordsValid vertex width.val := by
  simp [replay.vertex_words_valid, fits_spec, is_zero_spec] at run
  split_ifs at run <;> simp_all
  exact ⟨by omega, by assumption, by assumption, by assumption⟩

theorem equal_spec (left right : Wide) :
    replay.equal left right = ok (decide (wideValue left = wideValue right)) := by
  by_cases hl : wideValue left ≤ wideValue right
  · by_cases hr : wideValue right ≤ wideValue left
    · simp [replay.equal, at_most_spec, le_antisymm hl hr]
    · have hne : wideValue left ≠ wideValue right := fun h => hr h.ge
      simp [replay.equal, at_most_spec, hl, hr, hne]
  · have hne : wideValue left ≠ wideValue right := fun h => hl h.le
    simp [replay.equal, at_most_spec, hl, hne]

/-- A checked arithmetic branch on a successful path returned its value. -/
theorem checked_option_success {α β : Type} {op : Result (Option α)}
    {result : β} {next : Option α → Result β} (run : (do let value ← op; next value) = ok result)
    (noneFails : next none ≠ ok result) :
    ∃ x, op = ok (some x) ∧ next (some x) = ok result := by
  cases op with
  | fail e => simp at run
  | div => simp at run
  | ok outcome =>
    cases outcome with
    | none => exact (noneFails run).elim
    | some value => exact ⟨value, rfl, run⟩

theorem within_disk_sound (vertex : PolygonVertex) (positive : 0 < wordValue vertex.denominator)
    (run : replay.within_disk vertex = ok (some true)) : InDisk (vertexValue vertex) := by
  obtain ⟨x, xRun, xValue⟩ := from_word_spec vertex.x.magnitude
  obtain ⟨y, yRun, yValue⟩ := from_word_spec vertex.y.magnitude
  obtain ⟨d, dRun, dValue⟩ := from_word_spec vertex.denominator
  obtain ⟨sixteen, sixteenRun, sixteenValue⟩ := from_u64_spec 16#u64
  simp only [replay.within_disk, xRun, yRun, dRun, sixteenRun, bind_tc_ok] at run
  obtain ⟨xSq, xSqRun, run⟩ := checked_option_success run (by simp)
  obtain ⟨ySq, ySqRun, run⟩ := checked_option_success run (by simp)
  obtain ⟨sum, sumRun, run⟩ := checked_option_success run (by simp)
  obtain ⟨scaled, scaledRun, run⟩ := checked_option_success run (by simp)
  obtain ⟨dSq, dSqRun, run⟩ := checked_option_success run (by simp)
  simp only [at_most_spec, bind_tc_ok, ok.injEq, Option.some.injEq, decide_eq_true_eq] at run
  apply disk_of_cross _ _ positive
  rw [mul_sound _ _ _ scaledRun, add_sound _ _ _ sumRun,
    mul_sound _ _ _ xSqRun, mul_sound _ _ _ ySqRun, mul_sound _ _ _ dSqRun,
    xValue, yValue, dValue, sixteenValue] at run
  simpa [pow_two, Nat.mul_comm _ 16] using run

theorem is_anchor_sound (vertex : PolygonVertex) (positive : 0 < wordValue vertex.denominator)
    (run : replay.is_anchor vertex = ok (some true)) : vertexValue vertex = anchor := by
  obtain ⟨x, xRun, xValue⟩ := from_word_spec vertex.x.magnitude
  obtain ⟨d, dRun, dValue⟩ := from_word_spec vertex.denominator
  obtain ⟨four, fourRun, fourValue⟩ := from_u64_spec 4#u64
  have hx : vertex.x.negative = false := by
    cases hs : vertex.x.negative <;> simp_all [replay.is_anchor]
  have hy : wordValue vertex.y.magnitude = 0 := by
    by_contra hn
    simp [replay.is_anchor, hx, is_zero_spec, hn] at run
  simp only [replay.is_anchor, hx, is_zero_spec, hy, decide_true, xRun, dRun, fourRun,
    bind_tc_ok, Bool.false_eq_true, if_false, if_true] at run
  obtain ⟨scaled, scaledRun, run⟩ := checked_option_success run (by simp)
  simp only [equal_spec, bind_tc_ok, ok.injEq, Option.some.injEq, decide_eq_true_eq] at run
  rw [mul_sound _ _ _ scaledRun, xValue, dValue, fourValue] at run
  unfold vertexValue integerValue
  rw [hx]
  apply anchor_of_cross _ positive _ hy
  rw [Nat.mul_comm]
  exact run

end Max.RotationPolygonReplay
