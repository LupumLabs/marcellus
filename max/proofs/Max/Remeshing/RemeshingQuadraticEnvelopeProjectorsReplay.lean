import Max.Remeshing.RemeshingQuadraticEnvelopeProjectors
import Max.Remeshing.RemeshingQuadraticEnvelopeReplay

/-! # Replay the order-four projector certificate -/

namespace Max.RemeshingQuadraticEnvelope.Projectors.Replay

set_option autoImplicit false

open Matrix
open scoped Matrix

private def letter : Fin 3 → Letter := ![.identity, .p, .q]

private def pieceTag : Fin 6 → Piece := ![.zero, .identity, .p, .q, .pq, .qp]

private def model : Model (Fin 3) Unit Letter (Fin 3) where
  gram := G3
  load := f3
  step := actionMatrix
  source _ := ()
  label := letter
  target _ := ()
  start := ()
  accepting _ := true
  budget := 191/4180

private def pieceMatrix (i : Piece) : Form (Fin 3 ⊕ Unit) :=
  let a := liftStep (match i with
    | .zero => 0
    | .identity => 1
    | .p => actionMatrix .p
    | .q => actionMatrix .q
    | .pq => actionMatrix .p * actionMatrix .q
    | .qp => actionMatrix .q * actionMatrix .p)
  aᵀ * payoffForm G3 f3 0 * a

/-- The six rational payoff forms used by the accepted projector replay. -/
def pieces (i : Fin 6) : Form (Fin 3 ⊕ Unit) := pieceMatrix (pieceTag i)

def identityIndex : Fin 6 := 1

theorem identity_piece : pieces identityIndex = payoffForm G3 f3 0 := by decide +kernel

private def coord : Fin 3 ⊕ Unit → Fin 4 := Sum.elim Fin.castSucc (fun _ => 3)

private def factor (rows : List Factor) : PsdFactor (Fin 3 ⊕ Unit) where
  weights i := (rows[(coord i).val]?.getD (0, 0)).1
  rows i j := (rows[(coord i).val]?.getD (0, 0)).2 (coord j)

private def jump (e : Letter) (i : Piece) : Mixture (Fin 6) (Fin 3 ⊕ Unit) where
  weights j :=
    (if pieceTag j = closureSource e i then closureWeightRational e i else 0) +
      (if pieceTag j = .zero then 1 - closureWeightRational e i else 0)
  residual := factor (closureFactors e i)

private def certificate : Certificate (Fin 3) Unit (Fin 3) (Fin 6) where
  piece _ := pieces
  jump e i := jump (letter e) (pieceTag i)
  cap i := factor (capFactors (pieceTag i))
  terminal _ := ⟨fun j => if pieceTag j = .identity then 1 else 0, factor []⟩

/-- Exact replay, including the six identity-edge comparisons. -/
theorem accepted : check model certificate = true := by decide +kernel

private theorem covers (w : List Letter) :
    RemeshingProjectionNested.Accepts model.edge (fun n => model.accepting n = true) () w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    refine ⟨(), ?_, ih⟩
    cases l
    · exact ⟨0, rfl, rfl, rfl⟩
    · exact ⟨1, rfl, rfl, rfl⟩
    · exact ⟨2, rfl, rfl, rfl⟩

/-- The read bound follows from Boolean admission and coverage of the full projector alphabet. -/
theorem read_sq_le (w : List Letter) (x : State) :
    (read (run action w x) - read x) ^ 2 ≤ capConstant * (energy x - energy (run action w x)) := by
  have h := read_sq_le_of_check accepted (covers w) x
  change (read (run action w x) - read x) ^ 2 ≤
    ((191/4180 : ℚ) : ℝ) * (energy x - energy (run action w x)) at h
  have hcast : ((191/4180 : ℚ) : ℝ) = capConstant := by norm_num [capConstant]
  simpa only [hcast] using h

end Max.RemeshingQuadraticEnvelope.Projectors.Replay
