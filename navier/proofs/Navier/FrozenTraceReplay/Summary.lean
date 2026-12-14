import Navier.FrozenTraceReplay.Anchors
import Navier.FrozenTraceReplay.RowCertificate

/-! The selected chronological traces supply the shared measurements. -/

namespace Navier.FrozenTraceReplay

open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]

/-- The distance of the linear parts of two affine observations in row one-norm. -/
def AffineRow.coefficientDistance (left right : AffineRow K ι) : K :=
  ∑ i, |left.coefficient i - right.coefficient i|

@[simp]
theorem AffineRow.coefficientDistance_self (row : AffineRow K ι) :
    row.coefficientDistance row = 0 := by
  simp [AffineRow.coefficientDistance]

omit [IsStrictOrderedRing K] in
theorem AffineRow.coefficientDistance_comm (left right : AffineRow K ι) :
    left.coefficientDistance right = right.coefficientDistance left :=
  Finset.sum_congr rfl fun i _ => abs_sub_comm (left.coefficient i) (right.coefficient i)

theorem AffineRow.coefficientDistance_triangle (left middle right : AffineRow K ι) :
    left.coefficientDistance right ≤
      left.coefficientDistance middle + middle.coefficientDistance right := by
  rw [AffineRow.coefficientDistance, AffineRow.coefficientDistance, AffineRow.coefficientDistance,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    abs_sub_le (left.coefficient i) (middle.coefficient i) (right.coefficient i)

/-- Prepare the actual coefficient rows in selection order for indexed reuse. -/
def anchorBasis (ε : K) (first : AffineRow K ι) (edges : List (K × AffineRow K ι)) :
    Vector (ι → K) (selectedAnchors ε first edges).length :=
  let selected := selectedAnchors ε first edges
  let entries : Vector (AnchorAssignment K (AffineRow K ι)) selected.length :=
    ⟨selected.toArray, List.size_toArray⟩
  entries.map fun entry => entry.trace.coefficient

omit [IsStrictOrderedRing K] [Fintype ι] in
@[simp]
theorem anchorBasis_get (ε : K) (first : AffineRow K ι) (edges : List (K × AffineRow K ι))
    (index : Fin (selectedAnchors ε first edges).length) :
    (anchorBasis ε first edges).get index =
      ((selectedAnchors ε first edges).get index).trace.coefficient := by
  simp [anchorBasis, Vector.get]

/-- Compute one linear measurement per prepared row for reuse by all readouts. -/
def anchorMeasurements {n : ℕ} (basis : Vector (ι → K) n) (input : ι → K) : Vector K n :=
  basis.map fun row => ∑ i, row i * input i

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp]
theorem anchorMeasurements_get {n : ℕ} (basis : Vector (ι → K) n)
    (input : ι → K) (index : Fin n) :
    (anchorMeasurements basis input).get index = ∑ i, basis.get index i * input i := by
  simp [anchorMeasurements, Vector.get]

omit [IsStrictOrderedRing K] [Fintype ι] in
/-- Every measurement uses an actual row in the input chain. -/
theorem anchorBasis_actual (ε : K) (first : AffineRow K ι) (edges : List (K × AffineRow K ι))
    (index : Fin (selectedAnchors ε first edges).length) :
    ∃ row ∈ first :: edges.map Prod.snd, (anchorBasis ε first edges).get index = row.coefficient := by
  let entry := (selectedAnchors ε first edges).get index
  have selected : entry ∈ selectedAnchors ε first edges := List.get_mem _ index
  have visited : entry ∈ chronologicalAnchors ε first edges := (List.mem_filter.mp selected).1
  refine ⟨entry.trace, ?_, anchorBasis_get ε first edges index⟩
  rw [← chronologicalAnchors_traces ε first edges]
  exact List.mem_map.mpr ⟨entry, visited, rfl⟩

/-- The certified budget bounds the count of the same coordinates used by the measurements. -/
theorem anchorMeasurements_count_le [FloorSemiring K] {ε : K} (cap : 0 < ε)
    {first : AffineRow K ι} {edges : List (K × AffineRow K ι)}
    (bounded : EdgeChargesBound AffineRow.coefficientDistance first edges) :
    (selectedAnchors ε first edges).length ≤ 1 + ⌈totalCharge edges / ε⌉₊ := by
  apply selectedAnchors_count_le cap first edges
  induction edges generalizing first with
  | nil => simp
  | cons edge rest ih =>
    intro e membership
    rcases List.mem_cons.mp membership with rfl | inRest
    · exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans bounded.1
    · exact ih bounded.2 e inRest

private theorem chronologicalAnchors_anchor_error {ε : K} (cap : 0 ≤ ε)
    {first : AffineRow K ι} {edges : List (K × AffineRow K ι)}
    (bounded : EdgeChargesBound AffineRow.coefficientDistance first edges)
    {visit : AnchorAssignment K (AffineRow K ι)}
    (visited : visit ∈ chronologicalAnchors ε first edges) :
    ∃ index : Fin (selectedAnchors ε first edges).length,
      ((selectedAnchors ε first edges).get index).traceIndex = visit.anchorIndex ∧
      visit.trace.error ⟨(anchorBasis ε first edges).get index, visit.trace.offset⟩ ≤ ε := by
  obtain ⟨_, origin, selected, originIndex, originTrace⟩ := chronologicalAnchors_origin cap visited
  obtain ⟨index, getOrigin⟩ := List.get_of_mem selected
  refine ⟨index, getOrigin.symm ▸ originIndex, ?_⟩
  simp only [AffineRow.error, anchorBasis_get, getOrigin, originTrace, sub_self, abs_zero, add_zero]
  change visit.trace.coefficientDistance visit.anchor ≤ ε
  rw [AffineRow.coefficientDistance_comm]
  exact chronologicalAnchors_distance_le cap AffineRow.coefficientDistance
    AffineRow.coefficientDistance_self AffineRow.coefficientDistance_triangle bounded visited

/-- The visit's assigned anchor supplies one coordinate for every input in the unit cube.
The visit's exact offset is added at the readout. -/
theorem chronologicalAnchors_readout {ε : K} (cap : 0 ≤ ε)
    {first : AffineRow K ι} {edges : List (K × AffineRow K ι)}
    (bounded : EdgeChargesBound AffineRow.coefficientDistance first edges)
    {visit : AnchorAssignment K (AffineRow K ι)}
    (visited : visit ∈ chronologicalAnchors ε first edges) :
    let basis := anchorBasis ε first edges
    ∃ index : Fin (selectedAnchors ε first edges).length,
      ((selectedAnchors ε first edges).get index).traceIndex = visit.anchorIndex ∧
      ∀ input, (∀ i, |input i| ≤ 1) →
        let measurements := anchorMeasurements basis input
        |visit.trace.eval input - (measurements.get index + visit.trace.offset)| ≤ ε := by
  obtain ⟨index, origin, error⟩ := chronologicalAnchors_anchor_error cap bounded visited
  refine ⟨index, origin, fun input cube => ?_⟩
  dsimp only
  rw [anchorMeasurements_get]
  exact (visit.trace.abs_eval_sub_le_error
    ⟨(anchorBasis ε first edges).get index, visit.trace.offset⟩ cube).trans error

/-- Interpolate the two anchor measurements and add the exact interpolated offset. -/
def interpolateAnchorReadout {n : ℕ} (measurements : Vector K n) (start finish : Fin n)
    (fraction offset : K) : K :=
  (1 - fraction) * measurements.get start + fraction * measurements.get finish + offset

/-- The same pair of anchor coordinates works for every elapsed fraction and every input.
The actual partial observation is the affine interpolation of its two endpoint traces. -/
theorem chronologicalAnchors_interpolate_readout {ε : K} (cap : 0 ≤ ε)
    {first : AffineRow K ι} {edges : List (K × AffineRow K ι)}
    (bounded : EdgeChargesBound AffineRow.coefficientDistance first edges)
    {start finish : AnchorAssignment K (AffineRow K ι)}
    (startVisit : start ∈ chronologicalAnchors ε first edges)
    (finishVisit : finish ∈ chronologicalAnchors ε first edges) :
    let basis := anchorBasis ε first edges
    ∃ startIndex finishIndex : Fin (selectedAnchors ε first edges).length,
      ((selectedAnchors ε first edges).get startIndex).traceIndex = start.anchorIndex ∧
      ((selectedAnchors ε first edges).get finishIndex).traceIndex = finish.anchorIndex ∧
      ∀ fraction : K, 0 ≤ fraction → fraction ≤ 1 →
        ∀ input, (∀ i, |input i| ≤ 1) →
          let actual := start.trace.interpolate finish.trace fraction
          let measurements := anchorMeasurements basis input
          |actual.eval input - interpolateAnchorReadout measurements
            startIndex finishIndex fraction actual.offset| ≤ ε := by
  obtain ⟨startIndex, startOrigin, startError⟩ :=
    chronologicalAnchors_anchor_error cap bounded startVisit
  obtain ⟨finishIndex, finishOrigin, finishError⟩ :=
    chronologicalAnchors_anchor_error cap bounded finishVisit
  refine ⟨startIndex, finishIndex, startOrigin, finishOrigin, ?_⟩
  intro fraction nonnegative atMostOne input cube
  let basis := anchorBasis ε first edges
  let measurements := anchorMeasurements basis input
  let startApprox : AffineRow K ι := ⟨basis.get startIndex, start.trace.offset⟩
  let finishApprox : AffineRow K ι := ⟨basis.get finishIndex, finish.trace.offset⟩
  let actual := start.trace.interpolate finish.trace fraction
  let approx := startApprox.interpolate finishApprox fraction
  have error : actual.error approx ≤ ε := by
    refine (AffineRow.interpolate_error_le start.trace finish.trace startApprox finishApprox
      nonnegative atMostOne).trans ?_
    calc
      _ ≤ (1 - fraction) * ε + fraction * ε :=
        add_le_add (mul_le_mul_of_nonneg_left startError (sub_nonneg.mpr atMostOne))
          (mul_le_mul_of_nonneg_left finishError nonnegative)
      _ = ε := by ring
  have decoded : approx.eval input =
      interpolateAnchorReadout measurements startIndex finishIndex fraction actual.offset := by
    rw [show approx = startApprox.interpolate finishApprox fraction from rfl,
      AffineRow.eval_interpolate]
    simp only [startApprox, finishApprox, actual, AffineRow.eval, AffineRow.interpolate,
      interpolateAnchorReadout, measurements, anchorMeasurements_get]
    ring
  change |actual.eval input - interpolateAnchorReadout measurements
    startIndex finishIndex fraction actual.offset| ≤ ε
  rw [← decoded]
  exact (actual.abs_eval_sub_le_error approx cube).trans error

end Navier.FrozenTraceReplay
