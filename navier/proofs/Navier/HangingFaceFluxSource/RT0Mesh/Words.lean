import Navier.HangingFaceFluxSource.RT0Mesh.Generated
import Navier.HangingFaceFluxSource.RangeKernel.FormBinding
import Navier.HangingFaceFlux.Quadtree.Mesh
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Integer meanings of the per-leaf steps of the captured RT₀ mesh kernel. Every generated
function that neither loops nor calls a loop has a spec here: its comparisons return the stated
predicates and its arithmetic is exact over `ℤ` without failure, under the stated index and
depth hypotheses. Within `leaf_terms` the residual guard and the depth cap bound every
product. -/

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Navier.HangingFaceFluxSource.RT0Mesh

open NavierRt0RepairSource

abbrev Side := rt0_mesh.Rt0Side
abbrev Claim := rt0_mesh.Rt0SideClaim
abbrev Leaf := rt0_mesh.Rt0MeshLeaf
abbrev Input := rt0_mesh.Rt0MeshInput
abbrev Request := rt0_mesh.Rt0GapRequest

instance : Inhabited Leaf :=
  ⟨⟨⟨0#u8, 0#u16, 0#u16⟩, ⟨.Exterior, .Exterior, .Exterior, .Exterior⟩⟩⟩
instance : Inhabited leaf.Rt0Faces := ⟨⟨0#i32, 0#i32, 0#i32, 0#i32⟩⟩
instance : Inhabited rt0_mesh.Rt0LeafProblem := ⟨⟨0#i32, default, default⟩⟩
instance : Inhabited rt0_mesh.Rt0LeafDual := ⟨⟨0#i64, ⟨0#i64, 0#i64, 0#i64, 0#i64⟩⟩⟩

/-! ## Side tables -/

def opp : Side → Side
  | .West => .East | .East => .West | .South => .North | .North => .South

def sgn : Side → ℤ
  | .West => -1 | .East => 1 | .South => -1 | .North => 1

def claimOf (c : rt0_mesh.Rt0SideClaims) : Side → Claim
  | .West => c.west | .East => c.east | .South => c.south | .North => c.north

def faceOf (f : leaf.Rt0Faces) : Side → ℤ
  | .West => f.west.val | .East => f.east.val | .South => f.south.val | .North => f.north.val

def traceOf (t : rt0_mesh.Rt0Traces) : Side → ℤ
  | .West => t.west.val | .East => t.east.val | .South => t.south.val | .North => t.north.val

@[simp] theorem opposite_eq (s : Side) : rt0_mesh.opposite s = ok (opp s) := by
  cases s <;> rfl

@[simp] theorem claim_eq (c : rt0_mesh.Rt0SideClaims) (s : Side) :
    rt0_mesh.claim c s = ok (claimOf c s) := by
  cases s <;> rfl

def signWord : Side → I128
  | .West => (-1)#i128 | .East => 1#i128 | .South => (-1)#i128 | .North => 1#i128

@[simp] theorem sign_val (s : Side) : rt0_mesh.sign s = ok (signWord s) := by
  rcases s with _ | _ | _ | _ <;> rfl

@[simp] theorem sign_val_eq (s : Side) : (signWord s).val = sgn s := by
  rcases s with _ | _ | _ | _ <;> rfl

theorem face_eq (f : leaf.Rt0Faces) (s : Side) :
    ∃ x, rt0_mesh.face f s = ok x ∧ x.val = faceOf f s := by
  cases s <;> exact ⟨_, rfl, rfl⟩

theorem trace_eq (t : rt0_mesh.Rt0Traces) (s : Side) :
    ∃ x, rt0_mesh.trace t s = ok x ∧ x.val = traceOf t s := by
  cases s <;> exact ⟨_, rfl, rfl⟩

/-! ## Reads -/

def leafAt (input : Input) (k : ℕ) : Leaf := input.leaves.val[k]!
def candidateAt (r : Request) (k : ℕ) : leaf.Rt0Faces := r.candidate.val[k]!
def problemAt (r : Request) (k : ℕ) : rt0_mesh.Rt0LeafProblem := r.problem.val[k]!
def dualAt (r : Request) (k : ℕ) : rt0_mesh.Rt0LeafDual := r.dual.val[k]!

theorem read {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (k : Usize)
    (hk : k.val < n.val) : Array.index_usize a k = ok (a.val[k.val]!) := by
  have hlen : k.val < a.val.length := by simpa [a.property] using hk
  obtain ⟨x, called, meaning⟩ := spec_imp_exists (Array.index_usize_spec a k hlen)
  rw [called, meaning, getElem!_pos a.val k.val hlen]

theorem pow2_table (k : ℕ) (hk : k ≤ 22) : (rt0_mesh.POW2.val[k]!).val = 2 ^ k := by
  interval_cases k <;> simp [rt0_mesh.POW2, Array.make]

/-- Unsigned words widen to `i128` exactly. -/
theorem widen_u64 (x : U64) : (UScalar.hcast .I128 x).val = x.val := by
  have h : x.val < 2 ^ 64 := by simpa using x.hBounds
  refine (RangeKernel.uhcast_val_eq_iff x).2 (RangeKernel.mem_wordBox_iff.2 ?_)
  simp only [IScalar.inBounds, IScalarTy.numBits]
  omega

theorem widen_u16 (x : U16) : (UScalar.hcast .I128 x).val = x.val := by
  have h : x.val < 2 ^ 16 := by simpa using x.hBounds
  refine (RangeKernel.uhcast_val_eq_iff x).2 (RangeKernel.mem_wordBox_iff.2 ?_)
  simp only [IScalar.inBounds, IScalarTy.numBits]
  omega

theorem pow2_spec (k : U8) (hk : k.val ≤ 22) :
    rt0_mesh.pow2 k ⦃ x => x.val = 2 ^ k.val ⦄ := by
  unfold rt0_mesh.pow2
  have hk' : (UScalar.cast .Usize k).val = k.val := by simp
  simp only [lift, bind_tc_ok]
  rw [read rt0_mesh.POW2 (UScalar.cast .Usize k) (by simp; omega)]
  simp only [bind_tc_ok, WP.spec_ok, widen_u64, hk', pow2_table k.val hk]
  norm_num

/-! ## Mesh helpers -/

abbrev QCell := Navier.HangingFaceFlux.Quadtree.Cell
abbrev QSide := Navier.HangingFaceFlux.RepairContract.OldOptimum.Side

def toSide : Side → QSide
  | .West => .west | .East => .east | .South => .south | .North => .north

/-- The cell of `Mesh.lean` with the same level and indices. -/
def cellOf (c : rt0_mesh.Rt0MeshCell) : QCell := ⟨c.level.val, c.i.val, c.j.val⟩

/-- The first clause of `Tiles`: level at most the depth, inside the unit square. -/
def InRange (depth : ℕ) (c : QCell) : Prop := c.l ≤ depth ∧ c.i < 2 ^ c.l ∧ c.j < 2 ^ c.l

instance (depth : ℕ) (c : QCell) : Decidable (InRange depth c) := by
  unfold InRange; infer_instance

theorem same_cell_eq (a b : rt0_mesh.Rt0MeshCell) :
    rt0_mesh.same_cell a b = ok (decide (cellOf a = cellOf b)) := by
  unfold rt0_mesh.same_cell
  by_cases h1 : a.level = b.level <;> by_cases h2 : a.i = b.i <;>
    simp_all [cellOf, Navier.HangingFaceFlux.Quadtree.Cell.ext_iff, UScalar.eq_equiv]

theorem cell_in_range_eq (depth : U8) (c : rt0_mesh.Rt0MeshCell) (hd : depth.val ≤ 11) :
    rt0_mesh.cell_in_range depth c = ok (decide (InRange depth.val (cellOf c))) := by
  unfold rt0_mesh.cell_in_range
  by_cases hl : c.level ≤ depth
  · have hl' : c.level.val ≤ 11 := by simp at hl; omega
    have hc : (UScalar.cast .Usize c.level).val = c.level.val := by simp
    have hi : (UScalar.cast .U64 c.i).val = c.i.val := by simp
    have hj : (UScalar.cast .U64 c.j).val = c.j.val := by simp
    simp only [hl, ↓reduceIte, lift, bind_tc_ok]
    rw [read rt0_mesh.POW2 (UScalar.cast .Usize c.level) (by simp; omega)]
    have hp := pow2_table c.level.val (by omega)
    rw [hc]
    simp only [bind_tc_ok, UScalar.lt_equiv, hi, hj, hp]
    simp only [UScalar.le_equiv] at hl
    by_cases hi' : c.i.val < 2 ^ c.level.val <;> simp [hi', InRange, cellOf, hl]
  · simp only [hl, ↓reduceIte]
    simp only [UScalar.le_equiv] at hl
    simp [InRange, cellOf, hl]

theorem across_spec (c : rt0_mesh.Rt0MeshCell) (s : Side) (hr : InRange 11 (cellOf c)) :
    rt0_mesh.across c s ⦃ o => o.map cellOf = (cellOf c).across (toSide s) ⦄ := by
  obtain ⟨hl, hi, hj⟩ := hr
  simp only [cellOf] at hl hi hj
  have h11 : (2 : ℕ) ^ c.level.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hl
  have hc : (UScalar.cast .Usize c.level).val = c.level.val := by simp
  have hp := pow2_table c.level.val (by omega)
  have hci : (UScalar.cast .U64 c.i).val = c.i.val := by simp
  have hcj : (UScalar.cast .U64 c.j).val = c.j.val := by simp
  have hn := read rt0_mesh.POW2 (UScalar.cast .Usize c.level) (by simp; omega)
  rw [hc] at hn
  rcases s with _ | _ | _ | _
  · -- west
    simp only [rt0_mesh.across, lift, bind_tc_ok, hn]
    by_cases h0 : 0 < c.i.val
    · have : c.i > 0#u16 := by simp; omega
      simp only [this, ↓reduceIte]
      step as ⟨i1, h1⟩
      simp [cellOf, toSide, Navier.HangingFaceFlux.Quadtree.Cell.across, h0, hi, hj, h1]
    · have : ¬ c.i > 0#u16 := by simp; omega
      simp only [this, ↓reduceIte, WP.spec_ok, Option.map_none]
      simp [cellOf, toSide, Navier.HangingFaceFlux.Quadtree.Cell.across]
      omega
  · -- east
    simp only [rt0_mesh.across, lift, bind_tc_ok, hn]
    step as ⟨i2, h2⟩
    by_cases h0 : c.i.val + 1 < 2 ^ c.level.val
    · have : i2 < rt0_mesh.POW2.val[c.level.val]! := by
        rw [UScalar.lt_equiv, h2, hp, hci]; omega
      simp only [this, ↓reduceIte]
      step as ⟨i3, h3⟩
      simp [cellOf, toSide, Navier.HangingFaceFlux.Quadtree.Cell.across, h0, hj, h3]
    · have : ¬ i2 < rt0_mesh.POW2.val[c.level.val]! := by
        rw [UScalar.lt_equiv, h2, hp, hci]; omega
      simp only [this, ↓reduceIte, WP.spec_ok, Option.map_none]
      simp [cellOf, toSide, Navier.HangingFaceFlux.Quadtree.Cell.across, h0]
  · -- south
    simp only [rt0_mesh.across, lift, bind_tc_ok, hn]
    by_cases h0 : 0 < c.j.val
    · have : c.j > 0#u16 := by simp; omega
      simp only [this, ↓reduceIte]
      step as ⟨i1, h1⟩
      simp [cellOf, toSide, Navier.HangingFaceFlux.Quadtree.Cell.across, h0, hi, hj, h1]
    · have : ¬ c.j > 0#u16 := by simp; omega
      simp only [this, ↓reduceIte, WP.spec_ok, Option.map_none]
      simp [cellOf, toSide, Navier.HangingFaceFlux.Quadtree.Cell.across]
      omega
  · -- north
    simp only [rt0_mesh.across, lift, bind_tc_ok, hn]
    step as ⟨i2, h2⟩
    by_cases h0 : c.j.val + 1 < 2 ^ c.level.val
    · have : i2 < rt0_mesh.POW2.val[c.level.val]! := by
        rw [UScalar.lt_equiv, h2, hp, hcj]; omega
      simp only [this, ↓reduceIte]
      step as ⟨i3, h3⟩
      simp [cellOf, toSide, Navier.HangingFaceFlux.Quadtree.Cell.across, h0, hi, h3]
    · have : ¬ i2 < rt0_mesh.POW2.val[c.level.val]! := by
        rw [UScalar.lt_equiv, h2, hp, hcj]; omega
      simp only [this, ↓reduceIte, WP.spec_ok, Option.map_none]
      simp [cellOf, toSide, Navier.HangingFaceFlux.Quadtree.Cell.across, h0]

theorem parent_spec (c : rt0_mesh.Rt0MeshCell) (hl : 0 < c.level.val) :
    rt0_mesh.parent c ⦃ p => cellOf p = ⟨c.level.val - 1, c.i.val / 2, c.j.val / 2⟩ ⦄ := by
  unfold rt0_mesh.parent
  step as ⟨l, hl'⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp [cellOf, hl', hi, hj]

theorem child_spec (c : rt0_mesh.Rt0MeshCell) (a b : U16) (ha : a.val ≤ 1) (hb : b.val ≤ 1)
    (hl : c.level.val ≤ 11) (hi : c.i.val < 2 ^ 11) (hj : c.j.val < 2 ^ 11) :
    rt0_mesh.child c a b ⦃ d => cellOf d = ⟨c.level.val + 1, 2 * c.i.val + a.val,
      2 * c.j.val + b.val⟩ ⦄ := by
  unfold rt0_mesh.child
  step as ⟨l, hl'⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨j1, hj1⟩
  step as ⟨j2, hj2⟩
  simp [cellOf, hl', hi1, hi2, hj1, hj2]

/-- Leaf `m` lies below `len` and has cell `c`. -/
def LeafHas (input : Input) (m : ℕ) (c : QCell) : Prop :=
  m < input.len.val ∧ cellOf (leafAt input m).cell = c

theorem leaf_has_spec (input : Input) (m : U16) (cell : rt0_mesh.Rt0MeshCell)
    (hlen : input.len.val ≤ 64) :
    rt0_mesh.leaf_has input m cell ⦃ b => b = true ↔ LeafHas input m.val (cellOf cell) ⦄ := by
  unfold rt0_mesh.leaf_has
  by_cases hm : m < input.len
  · have hm' : m.val < input.len.val := by simpa using hm
    have hc : (UScalar.cast .Usize m).val = m.val := by simp
    simp only [hm, ↓reduceIte, lift, bind_tc_ok]
    rw [read input.leaves (UScalar.cast .Usize m) (by simp; omega), hc]
    simp [same_cell_eq, LeafHas, leafAt, hm']
  · have hm' : ¬ m.val < input.len.val := by simpa using hm
    simp [hm, LeafHas, hm']

/-- The children of the square across side `s` that meet the side, in claim order. -/
def facing : QSide → (Fin 2 × Fin 2) × (Fin 2 × Fin 2)
  | .west => ((1, 0), (1, 1)) | .east => ((0, 0), (0, 1))
  | .south => ((0, 1), (1, 1)) | .north => ((0, 0), (1, 0))

/-- The claim on side `s` of a leaf with cell `K`, as documented on `Rt0SideClaim`. -/
def ClaimHolds (input : Input) (K : QCell) (s : QSide) : Claim → Prop
  | .Exterior => K.across s = none
  | .Equal m => ∃ B, K.across s = some B ∧ LeafHas input m.val B
  | .Coarser m => ∃ B, K.across s = some B ∧ 0 < B.l ∧ LeafHas input m.val ⟨B.l - 1, B.i / 2, B.j / 2⟩
  | .Finer f g => ∃ B, K.across s = some B ∧
      LeafHas input f.val (B.child (facing s).1.1 (facing s).1.2) ∧
      LeafHas input g.val (B.child (facing s).2.1 (facing s).2.2)

/-- The claim on side `s` of leaf `k` holds. -/
def SideValid (input : Input) (k : ℕ) (s : Side) : Prop :=
  ClaimHolds input (cellOf (leafAt input k).cell) (toSide s) (claimOf (leafAt input k).sides s)

/-- A square across a cell in range at level at most 11 is in range at the same level. -/
theorem across_in_range {K B : QCell} {s : QSide} (h : K.across s = some B) (hl : K.l ≤ 11) :
    B.l = K.l ∧ B.i < 2 ^ K.l ∧ B.j < 2 ^ K.l ∧ B.l ≤ 11 := by
  obtain ⟨h1, -, -, h4, h5, -⟩ := Navier.HangingFaceFlux.Quadtree.Cell.across_spec h
  exact ⟨h1, h4, h5, by omega⟩

set_option hygiene false in
/-- One side of the `Finer` branch of `claim_valid`, with its literal child offsets. -/
local macro "finer_side" a0:term:max b0:term:max a1:term:max b1:term:max : tactic => `(tactic| (
  step with child_spec b $a0 $b0 (by decide) (by decide) hb11' hbi' hbj' as ⟨c0, hc0⟩
  apply spec_bind (leaf_has_spec input f c0 hlen)
  intro r0 hr0
  by_cases h0 : r0 = true
  · simp only [h0, ↓reduceIte]
    step with child_spec b $a1 $b1 (by decide) (by decide) hb11' hbi' hbj' as ⟨c1, hc1⟩
    apply spec_mono (leaf_has_spec input g c1 hlen)
    intro r1 hr1
    rw [hr1]
    simp only [ClaimHolds, hsome, Option.some.injEq, exists_eq_left', hc0, hc1]
    simp only [h0, true_iff] at hr0
    rw [hc0] at hr0
    simp_all [facing, toSide, cellOf, Navier.HangingFaceFlux.Quadtree.Cell.child]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff]
    simp only [ClaimHolds, hsome, Option.some.injEq, exists_eq_left', not_and]
    simp only [Bool.not_eq_true] at h0
    simp only [h0, Bool.false_eq_true, false_iff] at hr0
    rw [hc0] at hr0
    intro h
    simp_all [facing, toSide, cellOf, Navier.HangingFaceFlux.Quadtree.Cell.child]))

theorem claim_valid_spec (input : Input) (k : Usize) (s : Side) (hk : k.val < 64)
    (hlen : input.len.val ≤ 64) (hr : InRange 11 (cellOf (leafAt input k.val).cell)) :
    rt0_mesh.claim_valid input k s ⦃ b => b = true ↔ SideValid input k.val s ⦄ := by
  unfold rt0_mesh.claim_valid SideValid
  rw [read input.leaves k (by simpa using hk)]
  simp only [bind_tc_ok, claim_eq]
  have hK : leafAt input k.val = input.leaves.val[k.val]! := rfl
  rw [hK] at hr ⊢
  generalize input.leaves.val[k.val]! = K at hr ⊢
  have hl : (cellOf K.cell).l ≤ 11 := hr.1
  step with across_spec K.cell s hr as ⟨o, ho⟩
  generalize hcl : claimOf K.sides s = cl
  rcases o with _ | b
  · have hnone : (cellOf K.cell).across (toSide s) = none := by simpa using ho.symm
    rcases cl with _ | m | m | ⟨f, g⟩ <;> simp [ClaimHolds, hnone]
  · have hsome : (cellOf K.cell).across (toSide s) = some (cellOf b) := by simpa using ho.symm
    obtain ⟨hbl, hbi, hbj, hb11⟩ := across_in_range hsome hl
    simp only [cellOf] at hbl hbi hbj hb11
    rcases cl with _ | m | m | ⟨f, g⟩
    · simp [ClaimHolds, hsome]
    · simp only
      apply spec_mono (leaf_has_spec input m b hlen)
      intro r hr'
      simp [ClaimHolds, hsome, hr']
    · by_cases hb : b.level > 0#u8
      · have hb' : 0 < b.level.val := by simpa using hb
        simp only [hb, ↓reduceIte]
        step with parent_spec b hb' as ⟨p, hp⟩
        apply spec_mono (leaf_has_spec input m p hlen)
        intro r hr'
        rw [hr']
        simp only [ClaimHolds, hsome, Option.some.injEq, exists_eq_left', hp]
        exact ⟨fun h => ⟨hb', h⟩, fun h => h.2⟩
      · have hb' : ¬ 0 < b.level.val := by simpa using hb
        simp only [hb, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
        simp only [ClaimHolds, hsome, Option.some.injEq, exists_eq_left', not_and]
        intro h
        exact absurd h hb'
    · have h2 : (2 : ℕ) ^ K.cell.level.val ≤ 2 ^ 11 :=
        Nat.pow_le_pow_right (by norm_num) (by simpa [cellOf] using hl)
      have hbi' : b.i.val < 2 ^ 11 := by omega
      have hbj' : b.j.val < 2 ^ 11 := by omega
      have hb11' : b.level.val ≤ 11 := by omega
      rcases s with _ | _ | _ | _ <;> simp only
      · finer_side 1#u16 0#u16 1#u16 1#u16
      · finer_side 0#u16 0#u16 0#u16 1#u16
      · finer_side 0#u16 1#u16 1#u16 1#u16
      · finer_side 0#u16 0#u16 1#u16 0#u16

/-- Sides are checked west, east, south, north. -/
def rank : Side → ℕ
  | .West => 0 | .East => 1 | .South => 2 | .North => 3

theorem first_bad_side_spec (input : Input) (k : Usize) (hk : k.val < 64)
    (hlen : input.len.val ≤ 64) (hr : InRange 11 (cellOf (leafAt input k.val).cell)) :
    rt0_mesh.first_bad_side input k ⦃ o => match o with
      | none => ∀ s, SideValid input k.val s
      | some s => ¬ SideValid input k.val s ∧ ∀ t, rank t < rank s → SideValid input k.val t ⦄ := by
  unfold rt0_mesh.first_bad_side
  step with claim_valid_spec input k .West hk hlen hr as ⟨b0, h0⟩
  by_cases e0 : b0 = true
  · simp only [e0, ↓reduceIte]
    step with claim_valid_spec input k .East hk hlen hr as ⟨b1, h1⟩
    by_cases e1 : b1 = true
    · simp only [e1, ↓reduceIte]
      step with claim_valid_spec input k .South hk hlen hr as ⟨b2, h2⟩
      by_cases e2 : b2 = true
      · simp only [e2, ↓reduceIte]
        step with claim_valid_spec input k .North hk hlen hr as ⟨b3, h3⟩
        by_cases e3 : b3 = true
        · simp only [e3, ↓reduceIte, WP.spec_ok]
          intro t
          rcases t with _ | _ | _ | _
          exacts [h0.1 e0, h1.1 e1, h2.1 e2, h3.1 e3]
        · simp only [e3, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          refine ⟨fun h => e3 (h3.2 h), fun t ht => ?_⟩
          rcases t with _ | _ | _ | _ <;> simp [rank] at ht
          exacts [h0.1 e0, h1.1 e1, h2.1 e2]
      · simp only [e2, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨fun h => e2 (h2.2 h), fun t ht => ?_⟩
        rcases t with _ | _ | _ | _ <;> simp [rank] at ht
        exacts [h0.1 e0, h1.1 e1]
    · simp only [e1, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨fun h => e1 (h1.2 h), fun t ht => ?_⟩
      rcases t with _ | _ | _ | _ <;> simp [rank] at ht
      exact h0.1 e0
  · simp only [e0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨fun h => e0 (h0.2 h), fun t ht => ?_⟩
    rcases t with _ | _ | _ | _ <;> simp [rank] at ht

theorem leaf_area_spec (input : Input) (k : Usize) (hk : k.val < 64)
    (hd : input.depth.val ≤ 11) (hl : (leafAt input k.val).cell.level.val ≤ input.depth.val) :
    rt0_mesh.leaf_area input k ⦃ x =>
      x.val = 4 ^ (input.depth.val - (leafAt input k.val).cell.level.val) ⦄ := by
  unfold rt0_mesh.leaf_area
  rw [read input.leaves k (by simpa using hk)]
  simp only [bind_tc_ok]
  have hl' : (leafAt input k.val).cell.level.val ≤ input.depth.val := hl
  simp only [leafAt] at hl'
  step as ⟨h, hh⟩
  step as ⟨twice, htwice⟩
  have hc : (UScalar.cast .Usize twice).val = twice.val := by simp
  simp only [lift, bind_tc_ok]
  rw [read rt0_mesh.POW2 (UScalar.cast .Usize twice) (by simp; omega), hc]
  simp only [WP.spec_ok]
  rw [pow2_table twice.val (by omega), htwice, hh, pow_mul]
  simp [leafAt]

/-! ## Gap helpers -/

/-- Every leaf index a claim names is below the capacity. -/
def IndexOK : Claim → Prop
  | .Exterior => True
  | .Equal m => m.val < 64
  | .Coarser m => m.val < 64
  | .Finer f g => f.val < 64 ∧ g.val < 64

def SideExteriorCanonical (input : Input) (r : Request) (k : ℕ) (s : Side) : Prop :=
  match claimOf (leafAt input k).sides s with
  | .Exterior => True
  | _ => faceOf (problemAt r k).exterior s = 0

def ExteriorCanonical (input : Input) (r : Request) (k : ℕ) : Prop :=
  ∀ s, SideExteriorCanonical input r k s

def SideAdmitted (input : Input) (r : Request) (k : ℕ) (s : Side) : Prop :=
  match claimOf (leafAt input k).sides s with
  | .Exterior => faceOf (candidateAt r k) s = faceOf (problemAt r k).exterior s
  | .Equal m => faceOf (candidateAt r k) s = faceOf (candidateAt r m.val) (opp s)
  | .Coarser m => faceOf (candidateAt r k) s = faceOf (candidateAt r m.val) (opp s)
  | .Finer f g => faceOf (candidateAt r k) s = faceOf (candidateAt r f.val) (opp s) ∧
      faceOf (candidateAt r k) s = faceOf (candidateAt r g.val) (opp s)

/-- `east − west + north − south`. -/
def netOf (f : leaf.Rt0Faces) : ℤ := f.east.val - f.west.val + f.north.val - f.south.val

def Admitted (input : Input) (r : Request) (k : ℕ) : Prop :=
  netOf (candidateAt r k) = (problemAt r k).net.val ∧ ∀ s, SideAdmitted input r k s

def SideDualCanonical (input : Input) (r : Request) (k : ℕ) (s : Side) : Prop :=
  match claimOf (leafAt input k).sides s with
  | .Equal m => traceOf (dualAt r k).trace s = traceOf (dualAt r m.val).trace (opp s)
  | .Finer _ _ => traceOf (dualAt r k).trace s = 0
  | _ => True

def DualCanonical (input : Input) (r : Request) (k : ℕ) : Prop :=
  ∀ s, SideDualCanonical input r k s

theorem widen_i32 (x : I32) : (IScalar.cast .I128 x).val = x.val := by
  have h := x.hBounds
  refine (RangeKernel.cast_val_eq_iff x).2 (RangeKernel.mem_wordBox_iff.2 ?_)
  simp only [IScalar.inBounds, IScalarTy.numBits] at h ⊢
  omega

theorem widen_i64 (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  have h := x.hBounds
  refine (RangeKernel.cast_val_eq_iff x).2 (RangeKernel.mem_wordBox_iff.2 ?_)
  simp only [IScalar.inBounds, IScalarTy.numBits] at h ⊢
  omega

def faceWord (f : leaf.Rt0Faces) : Side → I32
  | .West => f.west | .East => f.east | .South => f.south | .North => f.north

def traceWord (t : rt0_mesh.Rt0Traces) : Side → I64
  | .West => t.west | .East => t.east | .South => t.south | .North => t.north

@[simp] theorem face_val (f : leaf.Rt0Faces) (s : Side) :
    rt0_mesh.face f s = ok (faceWord f s) := by
  rcases s with _ | _ | _ | _ <;> rfl

@[simp] theorem trace_val (t : rt0_mesh.Rt0Traces) (s : Side) :
    rt0_mesh.trace t s = ok (traceWord t s) := by
  rcases s with _ | _ | _ | _ <;> rfl

@[simp] theorem face_val_eq (f : leaf.Rt0Faces) (s : Side) : (faceWord f s).val = faceOf f s := by
  rcases s with _ | _ | _ | _ <;> rfl

@[simp] theorem trace_val_eq (t : rt0_mesh.Rt0Traces) (s : Side) :
    (traceWord t s).val = traceOf t s := by
  rcases s with _ | _ | _ | _ <;> rfl

theorem side_exterior_canonical_spec (input : Input) (r : Request) (k : Usize) (s : Side)
    (hk : k.val < 64) :
    rt0_mesh.side_exterior_canonical input r k s ⦃ b =>
      b = true ↔ SideExteriorCanonical input r k.val s ⦄ := by
  unfold rt0_mesh.side_exterior_canonical SideExteriorCanonical
  rw [read input.leaves k (by simpa using hk)]
  simp only [bind_tc_ok, claim_eq]
  generalize hcl : claimOf (leafAt input k.val).sides s = cl
  have hcl' : claimOf (input.leaves.val[k.val]!).sides s = cl := hcl
  rcases cl with _ | m | m | ⟨f, g⟩ <;> simp only [hcl']
  · simp
  all_goals
    rw [read r.problem k (by simpa using hk)]
    simp only [bind_tc_ok, face_val, WP.spec_ok, decide_eq_true_eq, IScalar.eq_equiv,
      face_val_eq]
    simp [problemAt]

/-- The generated west, east, south, north conjunction of a side check. -/
theorem chain4 {P : Side → Prop} (f : Side → Result Bool)
    (hf : ∀ s, f s ⦃ b => b = true ↔ P s ⦄) :
    (do
      let b ← f .West
      if b then do
        let b1 ← f .East
        if b1 then do
          let b2 ← f .South
          if b2 then f .North else ok false
        else ok false
      else ok false) ⦃ b => b = true ↔ ∀ s, P s ⦄ := by
  apply spec_bind (hf .West)
  intro b0 h0
  by_cases e0 : b0 = true
  · simp only [e0, ↓reduceIte]
    apply spec_bind (hf .East)
    intro b1 h1
    by_cases e1 : b1 = true
    · simp only [e1, ↓reduceIte]
      apply spec_bind (hf .South)
      intro b2 h2
      by_cases e2 : b2 = true
      · simp only [e2, ↓reduceIte]
        apply spec_mono (hf .North)
        intro b3 h3
        rw [h3]
        refine ⟨fun h t => ?_, fun h => h .North⟩
        rcases t with _ | _ | _ | _
        exacts [h0.1 e0, h1.1 e1, h2.1 e2, h]
      · simp only [e2, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff]
        exact fun h => e2 (h2.2 (h .South))
    · simp only [e1, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff]
      exact fun h => e1 (h1.2 (h .East))
  · simp only [e0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff]
    exact fun h => e0 (h0.2 (h .West))

theorem exterior_canonical_spec (input : Input) (r : Request) (k : Usize) (hk : k.val < 64) :
    rt0_mesh.exterior_canonical input r k ⦃ b => b = true ↔ ExteriorCanonical input r k.val ⦄ :=
  chain4 (fun s => rt0_mesh.side_exterior_canonical input r k s)
    (fun s => side_exterior_canonical_spec input r k s hk)

theorem side_dual_canonical_spec (input : Input) (r : Request) (k : Usize) (s : Side)
    (hk : k.val < 64) (hc : IndexOK (claimOf (leafAt input k.val).sides s)) :
    rt0_mesh.side_dual_canonical input r k s ⦃ b =>
      b = true ↔ SideDualCanonical input r k.val s ⦄ := by
  unfold rt0_mesh.side_dual_canonical SideDualCanonical
  rw [read r.dual k (by simpa using hk), read input.leaves k (by simpa using hk)]
  simp only [bind_tc_ok, claim_eq, trace_val]
  generalize hcl : claimOf (leafAt input k.val).sides s = cl at hc
  have hcl' : claimOf (input.leaves.val[k.val]!).sides s = cl := hcl
  rcases cl with _ | m | m | ⟨f, g⟩ <;> simp only [hcl']
  · simp
  · have hm : m.val < 64 := hc
    have hc' : (UScalar.cast .Usize m).val = m.val := by simp
    simp only [lift, bind_tc_ok]
    rw [read r.dual (UScalar.cast .Usize m) (by simp; omega), hc']
    simp only [bind_tc_ok, opposite_eq, WP.spec_ok, decide_eq_true_eq, IScalar.eq_equiv]
    rw [trace_val_eq, trace_val_eq]
    rfl
  · simp
  · simp only [WP.spec_ok, decide_eq_true_eq, IScalar.eq_equiv]
    rw [trace_val_eq]
    rfl

theorem dual_canonical_spec (input : Input) (r : Request) (k : Usize) (hk : k.val < 64)
    (hc : ∀ s, IndexOK (claimOf (leafAt input k.val).sides s)) :
    rt0_mesh.dual_canonical input r k ⦃ b => b = true ↔ DualCanonical input r k.val ⦄ :=
  chain4 (fun s => rt0_mesh.side_dual_canonical input r k s)
    (fun s => side_dual_canonical_spec input r k s hk (hc s))

theorem side_admitted_spec (input : Input) (r : Request) (k : Usize) (s : Side)
    (hk : k.val < 64) (hc : IndexOK (claimOf (leafAt input k.val).sides s)) :
    rt0_mesh.side_admitted input r k s ⦃ b => b = true ↔ SideAdmitted input r k.val s ⦄ := by
  unfold rt0_mesh.side_admitted SideAdmitted
  rw [read r.candidate k (by simpa using hk), read input.leaves k (by simpa using hk)]
  simp only [bind_tc_ok, claim_eq, face_val, opposite_eq]
  generalize hcl : claimOf (leafAt input k.val).sides s = cl at hc
  have hcl' : claimOf (input.leaves.val[k.val]!).sides s = cl := hcl
  rcases cl with _ | m | m | ⟨f, g⟩ <;> simp only [hcl']
  · rw [read r.problem k (by simpa using hk)]
    simp only [bind_tc_ok, WP.spec_ok, decide_eq_true_eq, IScalar.eq_equiv, face_val_eq]
    rfl
  all_goals first
    | (have hm : m.val < 64 := hc
       have hc' : (UScalar.cast .Usize m).val = m.val := by simp
       simp only [lift, bind_tc_ok]
       rw [read r.candidate (UScalar.cast .Usize m) (by simp; omega), hc']
       simp only [bind_tc_ok, WP.spec_ok, decide_eq_true_eq, IScalar.eq_equiv, face_val_eq]
       rfl)
    | (obtain ⟨hf, hg⟩ := hc
       have hcf : (UScalar.cast .Usize f).val = f.val := by simp
       have hcg : (UScalar.cast .Usize g).val = g.val := by simp
       simp only [lift, bind_tc_ok]
       rw [read r.candidate (UScalar.cast .Usize f) (by simp; omega), hcf]
       simp only [bind_tc_ok]
       by_cases h1 : faceWord r.candidate.val[k.val]! s = faceWord r.candidate.val[f.val]! (opp s)
       · simp only [h1, ↓reduceIte]
         rw [read r.candidate (UScalar.cast .Usize g) (by simp; omega), hcg]
         simp only [bind_tc_ok, WP.spec_ok, decide_eq_true_eq, IScalar.eq_equiv, face_val_eq]
         rw [IScalar.eq_equiv] at h1
         simp only [face_val_eq] at h1
         simp only [candidateAt]
         rw [h1]
         exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
       · simp only [h1, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
         rw [IScalar.eq_equiv] at h1
         simp only [face_val_eq] at h1
         simp only [candidateAt, not_and]
         exact fun h => absurd h h1)

theorem admitted_spec (input : Input) (r : Request) (k : Usize) (hk : k.val < 64)
    (hc : ∀ s, IndexOK (claimOf (leafAt input k.val).sides s)) :
    rt0_mesh.admitted input r k ⦃ b => b = true ↔ Admitted input r k.val ⦄ := by
  unfold rt0_mesh.admitted Admitted
  rw [read r.candidate k (by simpa using hk)]
  simp only [bind_tc_ok, lift]
  have he := widen_i32 r.candidate.val[k.val]!.east
  have hw := widen_i32 r.candidate.val[k.val]!.west
  have hn := widen_i32 r.candidate.val[k.val]!.north
  have hs := widen_i32 r.candidate.val[k.val]!.south
  have bE := r.candidate.val[k.val]!.east.hBounds
  have bW := r.candidate.val[k.val]!.west.hBounds
  have bN := r.candidate.val[k.val]!.north.hBounds
  have bS := r.candidate.val[k.val]!.south.hBounds
  step as ⟨i2, h2⟩
  step as ⟨i4, h4⟩
  step as ⟨net, hnet⟩
  rw [read r.problem k (by simpa using hk)]
  simp only [bind_tc_ok]
  have hN := widen_i32 r.problem.val[k.val]!.net
  by_cases hq : net = IScalar.cast .I128 r.problem.val[k.val]!.net
  · simp only [hq, ↓reduceIte]
    have hval : netOf (candidateAt r k.val) = (problemAt r k.val).net.val := by
      rw [IScalar.eq_equiv, hN, hnet, h4, h2, he, hw, hn, hs] at hq
      simp only [netOf, candidateAt, problemAt]
      omega
    apply spec_mono (chain4 (fun s => rt0_mesh.side_admitted input r k s)
      (fun s => side_admitted_spec input r k s hk (hc s)))
    intro b hb
    rw [hb]
    exact ⟨fun h => ⟨hval, h⟩, fun h => h.2⟩
  · simp only [hq, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro hval
    exfalso
    apply hq
    rw [IScalar.eq_equiv, hN, hnet, h4, h2, he, hw, hn, hs]
    simp only [netOf, candidateAt, problemAt] at hval
    omega

/-! ## Residuals and leaf terms -/

def heightOf (input : Input) (k : ℕ) : ℕ := input.depth.val - (leafAt input k).cell.level.val

/-- Candidate minus target on one side, in face words. -/
def errOf (r : Request) (k : ℕ) (s : Side) : ℤ :=
  faceOf (candidateAt r k) s - faceOf (problemAt r k).target s

/-- The leaf's own trace twice, or the traces of the two finer neighbours. -/
def carriedOf (input : Input) (r : Request) (k : ℕ) (s : Side) : ℤ :=
  match claimOf (leafAt input k).sides s with
  | .Finer f g => traceOf (dualAt r f.val).trace (opp s) + traceOf (dualAt r g.val).trace (opp s)
  | _ => 2 * traceOf (dualAt r k).trace s

/-- The residual word of side `s` of leaf `k`. -/
def residualOf (input : Input) (r : Request) (k : ℕ) (s : Side) : ℤ :=
  4 * 2 ^ heightOf input k * (2 * errOf r k s + errOf r k (opp s)) +
    sgn s * (2 * (dualAt r k).potential.val - carriedOf input r k s)

theorem productBound {x y xBound yBound : ℤ} (hx : |x| ≤ xBound) (hy : |y| ≤ yBound) :
    |x * y| ≤ xBound * yBound := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

theorem i32_abs (x : I32) : |x.val| ≤ 2 ^ 31 := by
  have := x.hBounds; rw [abs_le]; constructor <;> simp at this ⊢ <;> omega

theorem i64_abs (x : I64) : |x.val| ≤ 2 ^ 63 := by
  have := x.hBounds; rw [abs_le]; constructor <;> simp at this ⊢ <;> omega

theorem residual_spec (input : Input) (r : Request) (k : Usize) (s : Side) (hk : k.val < 64)
    (hd : input.depth.val ≤ 11) (hl : (leafAt input k.val).cell.level.val ≤ input.depth.val)
    (hc : IndexOK (claimOf (leafAt input k.val).sides s)) :
    rt0_mesh.residual input r k s ⦃ x => x.val = residualOf input r k.val s ∧
      |x.val| ≤ 2 ^ 67 ⦄ := by
  unfold rt0_mesh.residual residualOf carriedOf heightOf errOf
  have hk' : k.val < (64#usize).val := by simpa using hk
  rw [read r.candidate k hk', read r.problem k hk', read r.dual k hk', read input.leaves k hk']
  simp only [bind_tc_ok, opposite_eq, face_val, lift, claim_eq]
  simp only [leafAt] at hl hc
  simp only [candidateAt, problemAt, dualAt, leafAt]
  set u := r.candidate.val[k.val]! with hu
  set q := (r.problem.val[k.val]!).target with hq
  set du := r.dual.val[k.val]! with hdu
  have bu := i32_abs (faceWord u s)
  have bub := i32_abs (faceWord u (opp s))
  have bq := i32_abs (faceWord q s)
  have bqb := i32_abs (faceWord q (opp s))
  have bp := i64_abs du.potential
  simp only [face_val_eq] at bu bub bq bqb
  have wu := widen_i32 (faceWord u s)
  have wub := widen_i32 (faceWord u (opp s))
  have wq := widen_i32 (faceWord q s)
  have wqb := widen_i32 (faceWord q (opp s))
  have wp := widen_i64 du.potential
  simp only [face_val_eq] at wu wub wq wqb
  rw [abs_le] at bu bub bq bqb bp
  step as ⟨e, he⟩
  step as ⟨eb, heb⟩
  step as ⟨p, hp⟩
  have bt := i64_abs (traceWord du.trace s)
  have wt := widen_i64 (traceWord du.trace s)
  simp only [trace_val_eq] at bt wt
  rw [abs_le] at bt
  rcases hcl : claimOf (input.leaves.val[k.val]!).sides s with _ | m | m | ⟨f, g⟩ <;>
    simp only [hcl] at hc
  all_goals first
    | (simp only [trace_val, bind_tc_ok]
       step as ⟨c, hcv⟩
       have hcb : -2 ^ 65 ≤ c.val ∧ c.val ≤ 2 ^ 65 := by rw [hcv, wt]; constructor <;> omega
       have hcv' : c.val = 2 * traceOf du.trace s := by rw [hcv, wt]
       clear hcv)
    | (obtain ⟨hf, hg⟩ := hc
       dsimp only
       have hcf : (UScalar.cast .Usize f).val = f.val := by simp
       have hcg : (UScalar.cast .Usize g).val = g.val := by simp
       rw [read r.dual (UScalar.cast .Usize f) (by simp; omega), hcf,
         read r.dual (UScalar.cast .Usize g) (by simp; omega), hcg]
       simp only [bind_tc_ok, trace_val]
       have b1 := i64_abs (traceWord (r.dual.val[f.val]!).trace (opp s))
       have b2 := i64_abs (traceWord (r.dual.val[g.val]!).trace (opp s))
       have w1 := widen_i64 (traceWord (r.dual.val[f.val]!).trace (opp s))
       have w2 := widen_i64 (traceWord (r.dual.val[g.val]!).trace (opp s))
       simp only [trace_val_eq] at b1 b2 w1 w2
       rw [abs_le] at b1 b2
       step as ⟨c, hcv⟩
       have hcb : -2 ^ 65 ≤ c.val ∧ c.val ≤ 2 ^ 65 := by rw [hcv, w1, w2]; constructor <;> omega
       have hcv' : c.val = traceOf (r.dual.val[f.val]!).trace (opp s) +
           traceOf (r.dual.val[g.val]!).trace (opp s) := by rw [hcv, w1, w2]
       clear hcv)
  all_goals
    step as ⟨h, hh⟩
    step with pow2_spec h (by omega) as ⟨t, ht⟩
    have htb : t.val ≤ 2 ^ 11 := by
      rw [ht, hh]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
    have ht0 : 0 ≤ t.val := by rw [ht]; positivity
    step as ⟨t4, ht4⟩
    step as ⟨e2, he2⟩
    step as ⟨m', hm⟩
    have hmb : |t4.val * m'.val| ≤ 2 ^ 13 * (3 * 2 ^ 32 + 3) :=
      productBound (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; constructor <;> omega)
    rw [abs_le] at hmb
    step as ⟨first, hfirst⟩
    simp only [sign_val, bind_tc_ok]
    step as ⟨d, hdv⟩
    have hsg : |(signWord s).val| ≤ 1 := by
      rw [sign_val_eq]; rcases s with _ | _ | _ | _ <;> simp [sgn]
    have hsd : |(signWord s).val * d.val| ≤ 1 * (2 ^ 64 + 2 ^ 65 + 2) :=
      productBound hsg (by rw [abs_le]; constructor <;> omega)
    rw [abs_le] at hsd
    step as ⟨second, hsecond⟩
    step as ⟨x, hx⟩
    refine ⟨?_, ?_⟩
    · rw [hx, hfirst, hsecond, ht4, hm, hdv, he2, ht, hh, hp, hcv', he, heb, wu, wub, wq, wqb,
        wp, sign_val_eq]
    · rw [hx, abs_le]; constructor <;> omega

def segmentZ (a b : ℤ) : ℤ := a * a + a * b + b * b
def axisZ (a b : ℤ) : ℤ := a * a - a * b + b * b

theorem segmentZ_bounds {a b c : ℤ} (ha : |a| ≤ c) (hb : |b| ≤ c) :
    0 ≤ segmentZ a b ∧ segmentZ a b ≤ 3 * c ^ 2 := by
  rw [abs_le] at ha hb
  unfold segmentZ
  constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

theorem axisZ_bounds {a b c : ℤ} (ha : |a| ≤ c) (hb : |b| ≤ c) :
    0 ≤ axisZ a b ∧ axisZ a b ≤ 3 * c ^ 2 := by
  rw [abs_le] at ha hb
  unfold axisZ
  constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

/-! The two quadratic forms are the form nodes of the range kernel: the mesh's `segment_form`
is the sum form `RangeKernel.Term.segment` of the RT0Repair binding, and `axis_form` is the
difference form on inputs within `2^48`. Each is checked execution of its node, which the checker
shows fits `i128`. -/

/-- Every input box of the axis form is `[-2^48, 2^48]`. -/
def axisEnv (_ : ℕ) : RangeKernel.Box := ⟨-2 ^ 48, 2 ^ 48⟩

/-- The difference form on inputs `0` and `1`. -/
def axisTerm : RangeKernel.Term := .form true (.var 0) (.var 1)

theorem axis_fits : RangeKernel.Term.fits 128 axisEnv axisTerm = true := by decide +kernel

theorem segment_form_eq_exec (a b : I128) :
    rt0_mesh.segment_form a b =
      RangeKernel.Term.exec (RangeKernel.Term.segmentWords a b) RangeKernel.Term.segment := by
  range_exec [rt0_mesh.segment_form, RangeKernel.Term.exec, RangeKernel.Term.segment,
    RangeKernel.Term.segmentWords, Bool.false_eq_true]

theorem axis_form_eq_exec (a b : I128) :
    rt0_mesh.axis_form a b = RangeKernel.Term.exec (RangeKernel.Term.segmentWords a b) axisTerm := by
  range_exec [rt0_mesh.axis_form, RangeKernel.Term.exec, axisTerm, RangeKernel.Term.segmentWords]

theorem segment_form_spec (a b : I128) (ha : |a.val| ≤ 2 ^ 32) (hb : |b.val| ≤ 2 ^ 32) :
    rt0_mesh.segment_form a b ⦃ x => x.val = segmentZ a.val b.val ⦄ := by
  have hσ : ∀ i, (RangeKernel.Term.segmentEnv i).Mem (RangeKernel.Term.segmentWords a b i).val := by
    intro i
    unfold RangeKernel.Term.segmentWords RangeKernel.Term.segmentEnv RangeKernel.Box.Mem
    split_ifs
    · exact abs_le.mp ha
    · exact abs_le.mp hb
  obtain ⟨z, call, value⟩ := RangeKernel.Term.exec_of_fits hσ RangeKernel.Term.segment_fits
  rw [segment_form_eq_exec, call, spec_ok, value]
  simp only [RangeKernel.Term.segment, RangeKernel.Term.eval, RangeKernel.Term.segmentWords,
    ↓reduceIte, Nat.one_ne_zero, RangeKernel.formValue, segmentZ, Bool.false_eq_true]

theorem axis_form_spec (a b : I128) (ha : |a.val| ≤ 2 ^ 48) (hb : |b.val| ≤ 2 ^ 48) :
    rt0_mesh.axis_form a b ⦃ x => x.val = axisZ a.val b.val ⦄ := by
  have hσ : ∀ i, (axisEnv i).Mem (RangeKernel.Term.segmentWords a b i).val := by
    intro i
    unfold RangeKernel.Term.segmentWords axisEnv RangeKernel.Box.Mem
    split_ifs
    · exact abs_le.mp ha
    · exact abs_le.mp hb
  obtain ⟨z, call, value⟩ := RangeKernel.Term.exec_of_fits hσ axis_fits
  rw [axis_form_eq_exec, call, spec_ok, value]
  simp only [axisTerm, RangeKernel.Term.eval, RangeKernel.Term.segmentWords, ↓reduceIte,
    Nat.one_ne_zero, RangeKernel.formValue, axisZ]

theorem within_spec (v bound : I128) (h0 : 0 ≤ bound.val) :
    rt0_mesh.within v bound ⦃ b => b = true ↔ -bound.val ≤ v.val ∧ v.val ≤ bound.val ⦄ := by
  unfold rt0_mesh.within
  step as ⟨nb, hnb⟩
  by_cases h1 : nb ≤ v
  · simp only [h1, ↓reduceIte, WP.spec_ok, decide_eq_true_eq, IScalar.le_equiv]
    rw [IScalar.le_equiv, hnb] at h1
    exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩
  · simp only [h1, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
    rw [IScalar.le_equiv, hnb] at h1
    exact fun h => absurd h h1

/-- `3 · 2^(D − l + 35)`. -/
def guardOf (input : Input) (k : ℕ) : ℤ := 103079215104 * 2 ^ heightOf input k

/-- Every residual word of leaf `k` lies within the guard. -/
def InGuard (input : Input) (r : Request) (k : ℕ) : Prop :=
  ∀ s, -guardOf input k ≤ residualOf input r k s ∧ residualOf input r k s ≤ guardOf input k

/-- `48 · 4^(D − l) Φ(u − q)`. -/
def energyOf (input : Input) (r : Request) (k : ℕ) : ℤ :=
  48 * 4 ^ heightOf input k *
    (segmentZ (errOf r k .West) (errOf r k .East) + segmentZ (errOf r k .South) (errOf r k .North))

/-- `Σ_axes ρ_s² − ρ_s ρ_s̄ + ρ_s̄²`. -/
def gapOf (input : Input) (r : Request) (k : ℕ) : ℤ :=
  axisZ (residualOf input r k .West) (residualOf input r k .East) +
    axisZ (residualOf input r k .South) (residualOf input r k .North)

theorem guard_unit_val : rt0_mesh.GUARD_UNIT.val = 103079215104 := by
  simp [rt0_mesh.GUARD_UNIT]

theorem i32_diff (x y : I32) : |x.val - y.val| ≤ 2 ^ 32 := by
  have hx := x.hBounds; have hy := y.hBounds
  rw [abs_le]; constructor <;> simp at hx hy <;> omega

set_option maxRecDepth 8192 in
theorem leaf_terms_spec (input : Input) (r : Request) (k : Usize) (hk : k.val < 64)
    (hd : input.depth.val ≤ 11) (hl : (leafAt input k.val).cell.level.val ≤ input.depth.val)
    (hc : ∀ s, IndexOK (claimOf (leafAt input k.val).sides s)) :
    rt0_mesh.leaf_terms input r k ⦃ o => match o with
      | none => ¬ InGuard input r k.val
      | some (e, g) => InGuard input r k.val ∧ e.val = energyOf input r k.val ∧
          g.val = gapOf input r k.val ⦄ := by
  have hk' : k.val < (64#usize).val := by simpa using hk
  unfold rt0_mesh.leaf_terms
  step with residual_spec input r k .West hk hd hl (hc .West) as ⟨w, hw, _⟩
  step with residual_spec input r k .East hk hd hl (hc .East) as ⟨e, he, _⟩
  step with residual_spec input r k .South hk hd hl (hc .South) as ⟨so, hso, _⟩
  step with residual_spec input r k .North hk hd hl (hc .North) as ⟨no, hno, _⟩
  rw [read input.leaves k hk']
  simp only [bind_tc_ok]
  simp only [leafAt] at hl
  step as ⟨h, hh⟩
  step with pow2_spec h (by omega) as ⟨t, ht⟩
  have htb : t.val ≤ 2 ^ 11 := by
    rw [ht, hh]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht0 : 0 ≤ t.val := by rw [ht]; positivity
  have hg := guard_unit_val
  step as ⟨bound, hbound⟩
  have hbv : bound.val = guardOf input k.val := by
    rw [hbound, hg, ht, hh]; simp [guardOf, heightOf, leafAt]
  have hb0 : 0 ≤ bound.val := by rw [hbound, hg]; positivity
  have hbb : bound.val ≤ 2 ^ 48 := by rw [hbound, hg]; omega
  have notGuard : ∀ s (x : I128), x.val = residualOf input r k.val s →
      ¬ (-bound.val ≤ x.val ∧ x.val ≤ bound.val) → ¬ InGuard input r k.val := by
    intro s x hx hn hin
    exact hn (by rw [hx, hbv]; exact hin s)
  step with within_spec w bound hb0 as ⟨b0, h0⟩
  by_cases e0 : b0 = true
  swap
  · simp only [e0, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact notGuard .West w hw (fun h => e0 (h0.2 h))
  simp only [e0, ↓reduceIte]
  step with within_spec e bound hb0 as ⟨b1, h1⟩
  by_cases e1 : b1 = true
  swap
  · simp only [e1, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact notGuard .East e he (fun h => e1 (h1.2 h))
  simp only [e1, ↓reduceIte]
  step with within_spec so bound hb0 as ⟨b2, h2⟩
  by_cases e2 : b2 = true
  swap
  · simp only [e2, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact notGuard .South so hso (fun h => e2 (h2.2 h))
  simp only [e2, ↓reduceIte]
  step with within_spec no bound hb0 as ⟨b3, h3⟩
  by_cases e3 : b3 = true
  swap
  · simp only [e3, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact notGuard .North no hno (fun h => e3 (h3.2 h))
  simp only [e3, ↓reduceIte]
  have g0 := h0.1 e0
  have g1 := h1.1 e1
  have g2 := h2.1 e2
  have g3 := h3.1 e3
  have inGuard : InGuard input r k.val := by
    intro s
    rcases s with _ | _ | _ | _
    · rw [← hw, ← hbv]; exact g0
    · rw [← he, ← hbv]; exact g1
    · rw [← hso, ← hbv]; exact g2
    · rw [← hno, ← hbv]; exact g3
  rw [read r.candidate k hk', read r.problem k hk']
  simp only [bind_tc_ok, lift]
  have dW := i32_diff r.candidate.val[k.val]!.west (r.problem.val[k.val]!).target.west
  have dE := i32_diff r.candidate.val[k.val]!.east (r.problem.val[k.val]!).target.east
  have dS := i32_diff r.candidate.val[k.val]!.south (r.problem.val[k.val]!).target.south
  have dN := i32_diff r.candidate.val[k.val]!.north (r.problem.val[k.val]!).target.north
  have aW := abs_le.mp dW
  have aE := abs_le.mp dE
  have aS := abs_le.mp dS
  have aN := abs_le.mp dN
  step as ⟨x1, hx1⟩
  step as ⟨x2, hx2⟩
  rw [widen_i32, widen_i32] at hx1 hx2
  step with segment_form_spec x1 x2 (by rw [hx1]; exact dW) (by rw [hx2]; exact dE)
    as ⟨s1, hs1⟩
  step as ⟨x3, hx3⟩
  step as ⟨x4, hx4⟩
  rw [widen_i32, widen_i32] at hx3 hx4
  step with segment_form_spec x3 x4 (by rw [hx3]; exact dS) (by rw [hx4]; exact dN)
    as ⟨s2, hs2⟩
  have bs1 := segmentZ_bounds (a := x1.val) (b := x2.val) (c := 2 ^ 32)
    (by rw [hx1]; exact dW) (by rw [hx2]; exact dE)
  have bs2 := segmentZ_bounds (a := x3.val) (b := x4.val) (c := 2 ^ 32)
    (by rw [hx3]; exact dS) (by rw [hx4]; exact dN)
  rw [← hs1] at bs1
  rw [← hs2] at bs2
  step as ⟨mis, hmis⟩
  step as ⟨h2, hh2⟩
  step with pow2_spec h2 (by omega) as ⟨t2, ht2⟩
  have ht2b : t2.val ≤ 2 ^ 22 := by
    rw [ht2, hh2]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht20 : 0 ≤ t2.val := by rw [ht2]; positivity
  step as ⟨w48, hw48⟩
  have hprod : |w48.val * mis.val| ≤ (48 * 2 ^ 22) * (6 * 2 ^ 64) :=
    productBound (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; constructor <;> omega)
  rw [abs_le] at hprod
  step as ⟨energy, henergy⟩
  have gb : ∀ x : I128, -bound.val ≤ x.val ∧ x.val ≤ bound.val → |x.val| ≤ 2 ^ 48 := by
    intro x hx; rw [abs_le]; constructor <;> omega
  step with axis_form_spec w e (gb w g0) (gb e g1) as ⟨a1, ha1⟩
  step with axis_form_spec so no (gb so g2) (gb no g3) as ⟨a2, ha2⟩
  have ba1 := axisZ_bounds (gb w g0) (gb e g1)
  have ba2 := axisZ_bounds (gb so g2) (gb no g3)
  rw [← ha1] at ba1
  rw [← ha2] at ba2
  step as ⟨gap, hgap⟩
  refine ⟨inGuard, ?_, ?_⟩
  · rw [henergy, hw48, ht2, hh2, hh, hmis, hs1, hs2, hx1, hx2, hx3, hx4]
    simp only [energyOf, heightOf, errOf, leafAt, candidateAt, problemAt, faceOf]
    rw [pow_mul]
    push_cast
    ring
  · rw [hgap, ha1, ha2, hw, he, hso, hno]
    rfl

/-! ## Bounds, the sign-changing cast and the depth cap -/

/-- `2^32 − 1`, the largest difference of two `i32` words. -/
abbrev wordSpan : ℤ := 2 ^ 32 - 1

theorem err_abs (r : Request) (k : ℕ) (s : Side) : |errOf r k s| ≤ wordSpan := by
  have h1 := (faceWord (candidateAt r k) s).hBounds
  have h2 := (faceWord (problemAt r k).target s).hBounds
  simp only [face_val_eq] at h1 h2
  unfold errOf wordSpan
  rw [abs_le]; constructor <;> simp at h1 h2 <;> omega

/-- The leaf energy is nonnegative and at most `288 (2^32 − 1)² 4^(D − l)`. -/
theorem energyOf_bounds (input : Input) (r : Request) (k : ℕ) :
    0 ≤ energyOf input r k ∧
      energyOf input r k ≤ 288 * wordSpan ^ 2 * 4 ^ heightOf input k := by
  have b1 := segmentZ_bounds (err_abs r k .West) (err_abs r k .East)
  have b2 := segmentZ_bounds (err_abs r k .South) (err_abs r k .North)
  have hp : (0 : ℤ) ≤ 4 ^ heightOf input k := by positivity
  unfold energyOf
  constructor
  · exact mul_nonneg (by positivity) (add_nonneg b1.1 b2.1)
  · nlinarith

/-- Within the guard the leaf gap is nonnegative and at most `6` times the squared guard. -/
theorem gapOf_bounds (input : Input) (r : Request) (k : ℕ) (hg : InGuard input r k) :
    0 ≤ gapOf input r k ∧ gapOf input r k ≤ 6 * guardOf input k ^ 2 := by
  have gw : |residualOf input r k .West| ≤ guardOf input k := abs_le.mpr (hg .West)
  have ge : |residualOf input r k .East| ≤ guardOf input k := abs_le.mpr (hg .East)
  have gs : |residualOf input r k .South| ≤ guardOf input k := abs_le.mpr (hg .South)
  have gn : |residualOf input r k .North| ≤ guardOf input k := abs_le.mpr (hg .North)
  have b1 := axisZ_bounds gw ge
  have b2 := axisZ_bounds gs gn
  unfold gapOf
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- The kernel's one sign-changing cast keeps a nonnegative sum below `2^127` exactly. -/
theorem unsigned_spec (x : I128) (h : 0 ≤ x.val) :
    rt0_mesh.unsigned x ⦃ y => (y.val : ℤ) = x.val ⦄ := by
  unfold rt0_mesh.unsigned
  rw [WP.spec_ok]
  have hb := x.hBounds
  refine (RangeKernel.hcast_val_eq_iff x).2 (RangeKernel.mem_unsignedBox_iff.2 ⟨h, ?_⟩)
  simp only [IScalarTy.numBits, UScalar.max_def, UScalarTy.numBits] at hb ⊢
  push_cast
  omega

/-- The relative test at depth `D` on one leaf of the root level with opposite extreme words:
the squared largest factor times the largest energy. -/
def extremeRelative (D : ℕ) : ℤ := (2 ^ 16 - 1) ^ 2 * (288 * wordSpan ^ 2 * 4 ^ D)

/-- Control for the depth cap `RT0_MESH_MAX_DEPTH`: at the cap the relative product of the
extreme leaf fits `i128`, one level above it exceeds the largest `i128`, and the table of powers
covers `4^D` for every depth up to the cap. -/
theorem depth_cap_sharp :
    extremeRelative rt0_mesh.RT0_MESH_MAX_DEPTH.val ≤ I128.max ∧
      I128.max < extremeRelative (rt0_mesh.RT0_MESH_MAX_DEPTH.val + 1) ∧
      2 * rt0_mesh.RT0_MESH_MAX_DEPTH.val < rt0_mesh.POW2.val.length := by
  have hcap : rt0_mesh.RT0_MESH_MAX_DEPTH.val = 11 := by simp [rt0_mesh.RT0_MESH_MAX_DEPTH]
  rw [hcap, rt0_mesh.POW2.property]
  simp only [extremeRelative, wordSpan, I128.max, I128.numBits]
  refine ⟨by norm_num, by norm_num, by simp⟩

/-- The extreme leaf attains the energy bound: candidate words `i32::MAX`, target `i32::MIN`. -/
theorem extreme_energy (input : Input) (r : Request) (k : ℕ)
    (hu : ∀ s, faceOf (candidateAt r k) s = 2 ^ 31 - 1)
    (hq : ∀ s, faceOf (problemAt r k).target s = -2 ^ 31) :
    energyOf input r k = 288 * wordSpan ^ 2 * 4 ^ heightOf input k := by
  simp only [energyOf, errOf, hu, hq, segmentZ, wordSpan]
  ring

end Navier.HangingFaceFluxSource.RT0Mesh
