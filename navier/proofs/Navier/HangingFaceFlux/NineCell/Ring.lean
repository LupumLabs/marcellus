import Navier.HangingFaceFlux.NineCell.Modes

/-! N3c, N3d and N3e on the exact rational model. The block of half cubes of the patch is the
parent: `parentChange` compares the fresh children with the parent of averaged side normals read
back by `prolongAt`, and `ringCost` charges `nearCost m` per squared side amplitude `sideAmp`.
Bounds: `ringCost_le` (planar analogue `ring_costs_le_parent`), `ringLedger_le` (planar analogue
`FreshRing.changeSq_le`), `corner_le` (planar analogue `corner_update_le`) for the restrictions
`cornerPiece` of the side repairs `sideRepair` (`sideRepair_spec`); witnesses: `ringCost_attained`,
`corner_attained`. -/

namespace Navier.HangingFaceFlux.NineCell

/-- The child at tangential position `(p, q)` on side `(k, e)` of the block. -/
def onSide : Fin 3 → Fin 2 → Fin 2 → Fin 2 → Cell
  | 0, e, p, q => fine e p q
  | 1, e, p, q => fine p e q
  | 2, e, p, q => fine p q e

def face (k : Fin 3) (e : Fin 2) : Face := if e = 0 then lo k else hi k

def sideMean (u : Field) (k : Fin 3) (e : Fin 2) : ℚ :=
  (∑ p, ∑ q, u (onSide k e p q) (face k e)) / 4

/-- Mode amplitudes of the child normals on side `(k, e)`, the tangential axes in increasing
order. -/
def sideAmp (u : Field) (k : Fin 3) (e : Fin 2) (m : Fin 3) : ℚ :=
  (∑ p, ∑ q, pattern m p q * u (onSide k e p q) (face k e)) / 4

/-- The sum over the six sides and three modes of `nearCost m * sideAmp u k e m ^ 2`. -/
def ringCost (u : Field) : ℚ := ∑ k, ∑ e, ∑ m, nearCost m * sideAmp u k e m ^ 2

def bit (a b c : Fin 2) : Fin 3 → Fin 2 := ![a, b, c]

/-- The coarsened parent normal read on child `(a, b, c)` at face `(k, e)`. -/
def prolongAt (u : Field) (a b c : Fin 2) (k : Fin 3) (e : Fin 2) : ℚ :=
  if e = bit a b c k then sideMean u k e else (sideMean u k 0 + sideMean u k 1) / 2

def change (u : Field) (a b c : Fin 2) (k : Fin 3) (e : Fin 2) : ℚ :=
  prolongAt u a b c k e - u (fine a b c) (face k e)

/-- Squared change on the eight children from the fresh field to the coarsened parent. -/
def parentChange (u : Field) : ℚ :=
  ∑ a, ∑ b, ∑ c, (1 / 8 : ℚ) * ∑ k, axisForm (change u a b c k 0) (change u a b c k 1)
    (change u a b c k 0) (change u a b c k 1)

/-- Squares of the exterior change plus twice the interior change on every child and axis, over
`36`, and of the quadrupole amplitude on every side, over `12` (`ringSlack_eq`). -/
def ringSlack (u : Field) : ℚ :=
  (∑ a, ∑ b, ∑ c, ∑ k, (change u a b c k (bit a b c k) + 2 * change u a b c k (1 - bit a b c k)) ^ 2
    / 36) + ∑ k, ∑ e, sideAmp u k e 2 ^ 2 / 12

theorem ringSlack_eq (u : Field) : 8 / 3 * parentChange u - ringCost u = ringSlack u := by
  simp only [parentChange, ringCost, ringSlack, change, prolongAt, sideAmp, sideMean, face, bit,
    onSide, axisForm, nearCost, pattern, sgn, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.reduceSub, if_true]
  norm_num
  ring

/-- `ringCost u ≤ 8/3 * parentChange u` for every `u : Field`. -/
theorem ringCost_le (u : Field) : ringCost u ≤ 8 / 3 * parentChange u := by
  have h := ringSlack_eq u
  have hs : 0 ≤ ringSlack u := by unfold ringSlack; positivity
  linarith

/-- `parentChange u + ringCost u ≤ 11/3 * parentChange u` for every `u : Field`. -/
theorem ringLedger_le (u : Field) : parentChange u + ringCost u ≤ 11 / 3 * parentChange u := by
  linarith [ringCost_le u]

/-- The witness of `ringCost_attained`. -/
def ringWitness : Field :=
  ![![0, 0, 0, 0, 0, 0],
    ![-1/3, -1/3, 1/3, 1/3, 0, 0],
    ![-1/3, 2/3, 1, 0, 0, 0],
    ![-1, 0, 1/3, -2/3, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![-1/3, -1/3, 1/3, 1/3, 0, 0],
    ![-1/3, 2/3, 1, 0, 0, 0],
    ![-1, 0, 1/3, -2/3, 0, 0],
    ![0, 0, 0, 0, 0, 0]]

/-- `ringWitness` is `FineTied` and `Sourceless`, has `parentChange` equal to `1/18`, and gives
equality in `ringCost_le` and in `ringLedger_le`. -/
theorem ringCost_attained : FineTied ringWitness ∧ Sourceless ringWitness ∧
    parentChange ringWitness = 1 / 18 ∧ ringCost ringWitness = 8 / 3 * parentChange ringWitness ∧
    parentChange ringWitness + ringCost ringWitness = 11 / 3 * parentChange ringWitness := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have h1 : parentChange ringWitness = 1 / 18 := by decide +kernel
  have h2 : ringCost ringWitness = 4 / 27 := by decide +kernel
  rw [h1, h2]; norm_num

/-! ## The corner factor -/

/-- Face values on the half cube `(0, 0, 0)` of the kept block of a unit near repair of its low
side `k` in mode `m`: the facing face carries `1`; a dipole carries `1` on the face toward the
next near cell along its axis, the quadrupole `1/2` on both such faces. Faces in the order
`lo 0, hi 0, lo 1, hi 1, lo 2, hi 2`; modes ordered by the increasing tangential axes. -/
def cornerCoef : Fin 3 → Fin 3 → Face → ℚ :=
  ![![![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 1/2, 0, 1/2]],
    ![![0, 1, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 1], ![0, 1/2, 1, 0, 0, 1/2]],
    ![![0, 1, 0, 0, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 1/2, 0, 1/2, 1, 0]]]

/-- The near repair of side `k` with mode amplitudes `x`, on the half cube `(0, 0, 0)`. -/
def cornerPiece (k : Fin 3) (x : Fin 3 → ℚ) (f : Face) : ℚ := ∑ m, cornerCoef k m f * x m

/-- Tangential axes of side `k`, in increasing order. -/
def tangent : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]

/-- The faces a near repair of the low side `k` of the block may change: on the half cube at
tangential position `(p, q)` of that side, its face on the side and its faces toward the next half
cubes of the side. -/
def SideReleased (k : Fin 3) (K : Cell) (f : Face) : Prop :=
  ∃ p q : Fin 2, K = onSide k 0 p q ∧ (f = lo k ∨
    f = (if p = 0 then hi (tangent k 0) else lo (tangent k 0)) ∨
    f = (if q = 0 then hi (tangent k 1) else lo (tangent k 1)))

instance (k : Fin 3) (K : Cell) (f : Face) : Decidable (SideReleased k K f) := by
  unfold SideReleased; infer_instance

/-- Near repairs of the low sides `y = 0` and `z = 0` of the block, modes ordered by the
increasing tangential axes. -/
def otherSideRepair : Fin 2 → Fin 3 → Field :=
  ![![![![0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![1, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![1, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 1], ![0, 0, 1, 0, 0, 1], ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 1, 0], ![0, 0, -1, 0, 1, 0], ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0], ![0, 1/2, 1, 0, 0, 1/2], ![1/2, 0, -1, 0, 0, -1/2],
        ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, -1/2, -1, 0, 1/2, 0],
        ![-1/2, 0, 1, 0, -1/2, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]],
    ![![![0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0], ![1, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 1, 0],
        ![1, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 1, 0, -1, 0],
        ![0, 0, 1, 0, -1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0]],
      ![![0, 0, 0, 0, 0, 0], ![0, 1/2, 0, 1/2, 1, 0], ![1/2, 0, 0, -1/2, -1, 0],
        ![0, -1/2, 1/2, 0, -1, 0], ![-1/2, 0, -1/2, 0, 1, 0], ![0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]]]

/-- The near repairs of the three low sides of the block: `nearRepair` for `x = 1`. -/
def sideRepair : Fin 3 → Fin 3 → Field := ![nearRepair, otherSideRepair 0, otherSideRepair 1]

/-- Each `sideRepair k m` vanishes off `SideReleased k`, equals `pattern m` on the faces of side
`k`, is `FineTied` and `Sourceless`, has `normSq` equal to `nearCost m`, and `cornerCoef k m` is its
restriction to the half cube `(0, 0, 0)`. A lower bound for the `normSq` is proved for `k = 0`
only, by `nearCost_le` under its hypotheses. -/
theorem sideRepair_spec : ∀ k m : Fin 3,
    (∀ K f, ¬ SideReleased k K f → sideRepair k m K f = 0) ∧
      (∀ p q, sideRepair k m (onSide k 0 p q) (lo k) = pattern m p q) ∧
      FineTied (sideRepair k m) ∧ Sourceless (sideRepair k m) ∧
      normSq (sideRepair k m) = nearCost m ∧ cornerCoef k m = sideRepair k m (fine 0 0 0) := by
  decide +kernel

/-- The squared mismatch on one cell, without the volume factor. -/
def cellSq (g : Face → ℚ) : ℚ := bil g g

/-- For all amplitudes `x`, the `cellSq` of the sum of the three `cornerPiece k (x k)` is at most
`2` times the sum of their `cellSq`. -/
theorem corner_le (x : Fin 3 → Fin 3 → ℚ) :
    cellSq (fun f => ∑ k, cornerPiece k (x k) f) ≤ 2 * ∑ k, cellSq (cornerPiece k (x k)) := by
  have key : 2 * ∑ k, cellSq (cornerPiece k (x k)) - cellSq (fun f => ∑ k, cornerPiece k (x k) f) =
      2/3 * (x 0 0 + x 0 1/2 + 3*x 0 2/4 - x 1 0/2 - x 1 1/4 - 3*x 1 2/8 - x 2 0/4 - x 2 1/2 -
        3*x 2 2/8) ^ 2 +
      1/2 * (x 0 1 + x 0 2/2 - x 1 1/2 - x 1 2/4 - x 2 0/2 - x 2 2/4) ^ 2 +
      1/2 * (x 1 0 + x 1 1/2 + 3*x 1 2/4 - 5*x 2 0/6 - 2*x 2 1/3 - 3*x 2 2/4) ^ 2 +
      3/8 * (x 1 1 + x 1 2/2 - x 2 0/3 - 2*x 2 1/3 - x 2 2/2) ^ 2 +
      1/9 * (x 2 0 - x 2 1) ^ 2 := by
    simp only [cellSq, bil, axisForm, cornerPiece, cornerCoef, Fin.sum_univ_three, lo, hi,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
    ring
  rw [← sub_nonneg, key]
  positivity

/-- With `x k = ![1, 1, 0]` for every `k`, the separate `cellSq` sum to `6`, the joint `cellSq` is
`12`, and it exceeds `3/2` times the separate sum. -/
theorem corner_attained :
    ∑ k, cellSq (cornerPiece k ![1, 1, 0]) = 6 ∧
      cellSq (fun f => ∑ k, cornerPiece k ![1, 1, 0] f) = 2 * 6 ∧
      3 / 2 * ∑ k, cellSq (cornerPiece k ![1, 1, 0]) <
        cellSq (fun f => ∑ k, cornerPiece k ![1, 1, 0] f) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Navier.HangingFaceFlux.NineCell
