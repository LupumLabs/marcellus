import Navier.Channel3.Certificate.StrainMatrix
import Navier.Channel3.Certificate.Regressions

/-! Exact rational controls bound to actual selected source records. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.MatrixEvaluation

open FaceTable CenteredSelectors CenteredCoordinates CenteredRegressionEvaluation

def qUnit (face index : Nat) : ℚ := if index = face then 1 else 0

def qAverage (first second index : Nat) : ℚ := (qUnit first index + qUnit second index) / 2

def qLink (x : Nat → ℚ) : Datum → Nat → Nat → ℚ
  | .interior minus plus first second => fun row column => (x plus - x minus) / 2 *
      (qAverage first second row * qAverage minus plus column +
        qAverage minus plus row * qAverage first second column)
  | _ => fun _ _ => 0

def qCut (x : Nat → ℚ) : Datum → Nat → Nat → ℚ
  | .normalCut _ face => fun row column => x face / 4 * (qUnit face row * qUnit face column)
  | _ => fun _ _ => 0

def qMatrix (grid : ChannelLayout3) (c : Axis3 → ℚ) (x : Nat → ℚ) (row column : Nat) : ℚ :=
  (∑ direction : Fin 3, ∑ origin ∈ range grid.faces.val, c (SourceBridge.axisOf direction) *
    qLink x (description grid origin (SourceBridge.axisOf direction) true) row column) +
  c .Y * (∑ origin ∈ range grid.faces.val, qCut x (description grid origin .Y false) row column) -
  c .Y * (∑ origin ∈ range grid.faces.val, qCut x (description grid origin .Y true) row column)

def qSquared (grid : ChannelLayout3) (u : Nat → ℚ) : ℚ := ∑ face ∈ range grid.faces.val, u face ^ 2

def qPenalty (grid : ChannelLayout3) (c : Axis3 → ℚ) (x : Nat → ℚ) (row : Nat) : ℚ :=
  (∑ column ∈ range grid.faces.val, if row = column then 0 else |qMatrix grid c x row column|) -
    qMatrix grid c x row row

theorem unit_cast (grid : ChannelLayout3) (face index : Faces grid) :
    unitRow grid face index = (qUnit face.val index.val : ℝ) := by
  simp only [unitRow, qUnit, Fin.ext_iff]
  split_ifs <;> norm_num

theorem average_cast (grid : ChannelLayout3) (first second index : Faces grid) :
    averageRow grid first second index = (qAverage first.val second.val index.val : ℝ) := by
  simp only [averageRow, qAverage, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, unit_cast]

theorem link_cast (grid : ChannelLayout3) (x : Nat → ℚ) (boundary : Boundary grid) (row column : Faces grid) :
    linkMatrix grid (CenteredRegressionEvaluation.lift grid x) boundary row column = (qLink x (datum grid boundary) row.val column.val : ℝ) := by
  cases boundary <;> simp [linkMatrix, qLink, datum, CenteredRegressionEvaluation.lift, average_cast]

theorem cut_cast (grid : ChannelLayout3) (x : Nat → ℚ) (boundary : Boundary grid) (row column : Faces grid) :
    cutMatrix grid (CenteredRegressionEvaluation.lift grid x) boundary row column = (qCut x (datum grid boundary) row.val column.val : ℝ) := by
  cases boundary <;> simp [cutMatrix, qCut, datum, CenteredRegressionEvaluation.lift, unit_cast]

theorem matrix_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (coefficients : Axis3 → ℚ) (same : ∀ axis, (c axis : ℝ) = (coefficients axis : ℝ))
    (x : Nat → ℚ) (row column : Faces grid) :
    strainMatrix grid admitted c (CenteredRegressionEvaluation.lift grid x) row column = (qMatrix grid coefficients x row.val column.val : ℝ) := by
  simp only [strainMatrix, qMatrix, ← Fin.sum_univ_eq_sum_range, Rat.cast_add, Rat.cast_sub,
    Rat.cast_sum, Rat.cast_mul, same, link_cast, cut_cast, selected_description]

end Navier.Channel3.Certificate.MatrixEvaluation
