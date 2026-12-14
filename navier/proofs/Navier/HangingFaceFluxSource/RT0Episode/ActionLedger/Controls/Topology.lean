import Navier.HangingFaceFlux.RepairContract.OldOptimum.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation

/-! The concrete five-square periodic patch used by the ledger controls.
Coordinates are stored in half units. The bootstrap translates the patch one unit in
the positive horizontal direction modulo its period. The translation preserves the
incidence orientation, including at the vertical self-face of the coarse cell. -/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Controls

open Navier.HangingFaceFlux.FrozenTrace (Square)
open Navier.HangingFaceFlux (planarDivergence)
open Navier.HangingFaceFlux.RepairContract.OldOptimum (Faces Side)
open scoped BigOperators

variable {R : Type*}

/-- The shared order is W, LL, LR, UR, UL, also D, A, B, E, C after translation. -/
abbrev Cell := Fin 5
abbrev Edge := Fin 11
abbrev Group := Fin 9

abbrev Ledger (R : Type*) := Edge → R
abbrev SideValues (R : Type*) := Cell → Side → R

structure GridSquare where
  x : ℕ
  y : ℕ
  width : ℕ

def originalCell : Cell → GridSquare :=
  ![⟨0, 0, 2⟩, ⟨2, 0, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 1⟩, ⟨2, 1, 1⟩]

def gridCell (translated : Bool) (c : Cell) : GridSquare :=
  let old := originalCell c
  if translated then { old with x := (old.x + 2) % 4 } else old

inductive Axis | x | y deriving DecidableEq

def Axis.departSide : Axis → Side
  | .x => .east
  | .y => .north

def Axis.arriveSide : Axis → Side
  | .x => .west
  | .y => .south

private def Axis.period : Axis → ℕ
  | .x => 4
  | .y => 2

private def Axis.coordinate : Axis → GridSquare → ℕ
  | .x => GridSquare.x
  | .y => GridSquare.y

private def Axis.along : Axis → GridSquare → ℕ
  | .x => GridSquare.y
  | .y => GridSquare.x

structure Segment where
  axis : Axis
  depart : Cell
  arrive : Cell
  lo : ℕ
  hi : ℕ

/-- The ordered positive-coordinate segments. Intervals are tangential. -/
def segment : Edge → Segment :=
  ![⟨.x, 2, 0, 0, 1⟩, ⟨.x, 3, 0, 1, 2⟩,
    ⟨.x, 0, 1, 0, 1⟩, ⟨.x, 0, 4, 1, 2⟩,
    ⟨.x, 1, 2, 0, 1⟩, ⟨.x, 4, 3, 1, 2⟩,
    ⟨.y, 0, 0, 0, 2⟩, ⟨.y, 4, 1, 2, 3⟩, ⟨.y, 3, 2, 3, 4⟩,
    ⟨.y, 1, 4, 2, 3⟩, ⟨.y, 2, 3, 3, 4⟩]

def placedSegment (translated : Bool) (e : Edge) : Segment :=
  let old := segment e
  if translated && decide (old.axis = .y) then
    let lo := (old.lo + 2) % 4
    { old with lo := lo, hi := lo + (old.hi - old.lo) }
  else old

def incident (e : Edge) (c : Cell) (s : Side) : Prop :=
  let f := segment e
  (f.depart = c ∧ f.axis.departSide = s) ∨ (f.arrive = c ∧ f.axis.arriveSide = s)

instance (e : Edge) (c : Cell) (s : Side) : Decidable (incident e c s) := by
  unfold incident
  infer_instance

private def sideAxis : Side → Axis
  | .west | .east => .x
  | .south | .north => .y

def width [Field R] (c : Cell) : R := ((originalCell c).width : R) / 2

def length [Field R] (e : Edge) : R := (((segment e).hi - (segment e).lo : ℕ) : R) / 2

theorem gridCell_bounds : ∀ t c, let k := gridCell t c
    0 < k.width ∧ k.x + k.width ≤ 4 ∧ k.y + k.width ≤ 2 := by
  decide +kernel

/-- Each fundamental half-unit tile occurs in exactly one square. -/
theorem gridCell_coverage : ∀ (t : Bool) (x : Fin 4) (y : Fin 2),
    (∑ c : Cell, let k := gridCell t c
      if k.x ≤ x.val ∧ x.val < k.x + k.width ∧ k.y ≤ y.val ∧ y.val < k.y + k.width
      then 1 else 0 : ℕ) = 1 := by
  decide +kernel

/-- The stored segments have exactly the common side intervals at the periodic coordinates. -/
theorem segments_at_faces : ∀ (t : Bool) (e : Edge),
    let f := placedSegment t e
    let d := gridCell t f.depart
    let a := gridCell t f.arrive
    (f.axis.coordinate d + d.width) % f.axis.period = f.axis.coordinate a % f.axis.period ∧
      f.lo = max (f.axis.along d) (f.axis.along a) ∧
      f.hi = min (f.axis.along d + d.width) (f.axis.along a + a.width) ∧
      f.lo < f.hi ∧ f.hi - f.lo = (segment e).hi - (segment e).lo := by
  decide +kernel

/-- Every side tile is covered exactly once, including the two incidences of the self-face. -/
theorem segments_cover_sides : ∀ (t : Bool) (c : Cell) (s : Side) (i : Fin 4),
    let k := gridCell t c
    let start := (sideAxis s).along k
    (∑ e : Edge, let f := placedSegment t e
      if incident e c s ∧ f.lo ≤ i.val ∧ i.val < f.hi then 1 else 0 : ℕ) =
      if start ≤ i.val ∧ i.val < start + k.width then 1 else 0 := by
  decide +kernel

/-- The two coarse groups have two segments each. Every other group is a single segment. -/
def traceGroup : Edge → Group := ![0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8]

theorem traceGroup_eq_iff : ∀ (a b : Edge), traceGroup a = traceGroup b ↔
    a = b ∨ ∃ (c : Cell) (s : Side), incident a c s ∧ incident b c s := by
  decide +kernel

private def sideRepresentative (c : Cell) : Side → Edge :=
  let row : Fin 4 → Edge :=
    (![![0, 2, 6, 6], ![2, 4, 7, 9], ![4, 0, 8, 10], ![5, 1, 10, 8], ![3, 5, 9, 7]] :
      Cell → Fin 4 → Edge) c
  fun s => match s with
    | .west => row 0
    | .east => row 1
    | .south => row 2
    | .north => row 3

def sideGroup (c : Cell) (s : Side) : Group := traceGroup (sideRepresentative c s)

theorem incident_group : ∀ (e : Edge) (c : Cell) (s : Side), incident e c s →
    traceGroup e = sideGroup c s := by
  decide +kernel

/-- Signed amount incidence. The coarse periodic self-face has both incidences. -/
def balance [AddCommGroup R] (d : Ledger R) (c : Cell) : R :=
  ∑ e, ((if (segment e).arrive = c then d e else 0) -
        (if (segment e).depart = c then d e else 0))

theorem balance_components [AddCommGroup R] (d : Ledger R) : balance d =
    ![d 0 + d 1 - d 2 - d 3, d 2 - d 4 + d 7 - d 9, d 4 - d 0 + d 8 - d 10,
      d 5 - d 1 + d 10 - d 8, d 3 - d 5 + d 9 - d 7] := by
  funext c
  fin_cases c <;> norm_num [balance, segment, Fin.sum_univ_succ] <;> abel_nf <;>
    simp [add_assoc, add_comm, add_left_comm]

/-- A segment's integrated amount equals its length times each attached whole-side trace. -/
structure Matches [Field R] (d : Ledger R) (q : SideValues R) : Prop where
  depart : ∀ e, d e = length e * q (segment e).depart (segment e).axis.departSide
  arrive : ∀ e, d e = length e * q (segment e).arrive (segment e).axis.arriveSide

def Compatible [Field R] (d : Ledger R) : Prop := ∃ q : SideValues R, Matches d q

theorem Matches.scale [Field R] {d : Ledger R} {q : SideValues R} (h : Matches d q) (factor : R) :
    Matches (fun e => factor * d e) (fun c s => factor * q c s) := by
  constructor <;> intro e
  · rw [h.depart e, mul_left_comm]
  · rw [h.arrive e, mul_left_comm]

def fromDepartures [Field R] (q : SideValues R) (e : Edge) : R :=
  length e * q (segment e).depart (segment e).axis.departSide

def groupPart [Zero R] (d : Ledger R) (g : Group) (e : Edge) : R :=
  if traceGroup e = g then d e else 0

def groupSides [Zero R] (q : SideValues R) (g : Group) (c : Cell) (s : Side) : R :=
  if sideGroup c s = g then q c s else 0

theorem Matches.group [Field R] {d : Ledger R} {q : SideValues R} (h : Matches d q) (g : Group) :
    Matches (groupPart d g) (groupSides q g) := by
  constructor <;> intro e
  · have hg := incident_group e (segment e).depart (segment e).axis.departSide (Or.inl ⟨rfl, rfl⟩)
    rw [groupPart, groupSides, ← hg, h.depart e, mul_ite, mul_zero]
  · have hg := incident_group e (segment e).arrive (segment e).axis.arriveSide (Or.inr ⟨rfl, rfl⟩)
    rw [groupPart, groupSides, ← hg, h.arrive e, mul_ite, mul_zero]

theorem coarse_ties [Field R] {d : Ledger R} (hd : Compatible d) : d 0 = d 1 ∧ d 2 = d 3 := by
  obtain ⟨q, h⟩ := hd
  exact ⟨(h.arrive 0).trans (h.arrive 1).symm, (h.depart 2).trans (h.depart 3).symm⟩

def sideNet [AddCommGroup R] (q : SideValues R) (c : Cell) : R :=
  q c .east - q c .west + (q c .north - q c .south)

/-- The signed edge incidence equals minus the outward integral on each whole square. -/
theorem Matches.balance_eq_net [Field R] [CharZero R] {d : Ledger R} {q : SideValues R}
    (h : Matches d q) (c : Cell) : balance d c = -(width c : R) * sideNet q c := by
  have hself : q 0 .north = q 0 .south := by
    have he := (h.depart 6).symm.trans (h.arrive 6)
    change (2 / 2 : R) * q 0 .north = (2 / 2 : R) * q 0 .south at he
    simpa using he
  rw [balance_components]
  fin_cases c
  · simp [h.arrive 0, h.arrive 1, h.depart 2, h.depart 3, width, length, segment, originalCell,
      Axis.departSide, Axis.arriveSide, sideNet, hself, Matrix.cons_val]
    ring
  · simp [h.arrive 2, h.depart 4, h.arrive 7, h.depart 9, width, length, segment, originalCell,
      Axis.departSide, Axis.arriveSide, sideNet, Matrix.cons_val]
    ring
  · simp [h.arrive 4, h.depart 0, h.arrive 8, h.depart 10, width, length, segment, originalCell,
      Axis.departSide, Axis.arriveSide, sideNet, Matrix.cons_val]
    ring
  · simp [h.arrive 5, h.depart 1, h.arrive 10, h.depart 8, width, length, segment, originalCell,
      Axis.departSide, Axis.arriveSide, sideNet, Matrix.cons_val]
    ring
  · simp [h.arrive 3, h.depart 5, h.arrive 9, h.depart 7, width, length, segment, originalCell,
      Axis.departSide, Axis.arriveSide, sideNet, Matrix.cons_val]
    ring

def localForm [Field R] (q : SideValues R) (c : Cell) : R :=
  let w := q c .west
  let e := q c .east
  let s := q c .south
  let n := q c .north
  (width c : R) ^ 4 * (w ^ 2 + w * e + e ^ 2 + s ^ 2 + s * n + n ^ 2) / 3

noncomputable def physicalSquare (t : Bool) (c : Cell) : Square :=
  let k := gridCell t c
  ⟨(k.x : ℝ) / 2, (k.y : ℝ) / 2, (k.width : ℝ) / 2,
    div_pos (Nat.cast_pos.mpr (gridCell_bounds t c).1) (by norm_num)⟩

theorem physicalSquare_side (t : Bool) (c : Cell) : (physicalSquare t c).side = width c := by
  cases t <;> rfl

noncomputable def physicalFaces (q : SideValues ℝ) (c : Cell) : Faces :=
  ⟨q c .west, q c .east, q c .south, q c .north⟩

noncomputable def fieldOn (q : SideValues ℝ) (t : Bool) (c : Cell) (z : ℂ) : ℂ :=
  (physicalFaces q c).onSquare (physicalSquare t c) z

/-- Positive-coordinate normal of the genuine RT₀ field at any tangential coordinate. -/
noncomputable def normalAt (q : SideValues ℝ) (t : Bool) (c : Cell) (s : Side) (r : ℝ) : ℝ :=
  match s with
  | .west => (fieldOn q t c ⟨(physicalSquare t c).left, r⟩).re
  | .east => (fieldOn q t c ⟨(physicalSquare t c).right, r⟩).re
  | .south => (fieldOn q t c ⟨r, (physicalSquare t c).bottom⟩).im
  | .north => (fieldOn q t c ⟨r, (physicalSquare t c).top⟩).im

theorem normalAt_eq (q : SideValues ℝ) (t : Bool) (c : Cell) (s : Side) (r : ℝ) :
    normalAt q t c s r = q c s := by
  have h := (physicalFaces q c).onSquare_faces (physicalSquare t c) r
  cases s
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem length_pos (e : Edge) : 0 < (length e : ℝ) := by
  have h := (segments_at_faces false e).2.2.2.1
  exact div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)) (by norm_num)

/-- Integrated trace equality yields pointwise matching RT₀ traces on actual segment sides. -/
theorem Matches.physical_trace {d : Ledger ℝ} {q : SideValues ℝ} (h : Matches d q)
    (t : Bool) (e : Edge) (r : ℝ) :
    normalAt q t (segment e).depart (segment e).axis.departSide r =
      normalAt q t (segment e).arrive (segment e).axis.arriveSide r := by
  simp only [normalAt_eq]
  exact mul_left_cancel₀ (length_pos e).ne' ((h.depart e).symm.trans (h.arrive e))

/-- The face incidence also equals minus area times the pointwise divergence. -/
theorem Matches.physical_balance {d : Ledger ℝ} {q : SideValues ℝ} (h : Matches d q)
    (t : Bool) (c : Cell) (z : ℂ) :
    balance d c = -(physicalSquare t c).side ^ 2 * planarDivergence (fieldOn q t c) z := by
  unfold fieldOn
  rw [h.balance_eq_net, Faces.onSquare_divergence, ← physicalSquare_side t c]
  change -(physicalSquare t c).side * sideNet q c =
    -(physicalSquare t c).side ^ 2 * (sideNet q c / (physicalSquare t c).side)
  field_simp [(physicalSquare t c).side_pos.ne']

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Controls
