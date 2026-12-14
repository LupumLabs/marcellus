import Mathlib

/-! N6: octree meshes of the unit cube in integer coordinates. At resolution `D` a cube of level
`l ≤ D` has integral width `2 ^ (D - l)`. Two closed cubes are in contact of dimension `d` when
they meet and their open projections overlap on exactly `d` axes, `d < 3`. Balance across faces,
edges and vertices bounds the level difference by one across contacts of dimension at least `2`,
`1`, `0`.
A nine-cell chart is a leaf and the eight children of the equal cube across one of its faces.
Every witness is an explicit leaf list whose tiling and balance are decided. -/

namespace Navier.HangingFaceFlux.NineCell.Octree

/-- The cube `[i, i + 1] × [j, j + 1] × [k, k + 1]` scaled by `2 ^ (-l)`. As for the planar
`Quadtree.Cell`, the indices carry no bound; `Tiles` supplies `i, j, k < 2 ^ l` and `l ≤ D`. -/
@[ext] structure Cube where
  l : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  deriving DecidableEq, Repr

namespace Cube

/-- Integral width at resolution `D`, meaningful for `c.l ≤ D` (supplied by `Tiles`); for
`D ≤ c.l` it is `1` (`w_of_le`). -/
def w (D : ℕ) (c : Cube) : ℕ := 2 ^ (D - c.l)

theorem w_of_le {D : ℕ} {c : Cube} (h : D ≤ c.l) : c.w D = 1 := by
  simp [w, Nat.sub_eq_zero_of_le h]

/-- Index along axis `t`. -/
def idx (c : Cube) : Fin 3 → ℕ
  | 0 => c.i
  | 1 => c.j
  | 2 => c.k

/-- Lower corner along each axis at resolution `D`, meaningful for `c.l ≤ D`. -/
def pos (D : ℕ) (c : Cube) (t : Fin 3) : ℕ := c.idx t * c.w D

/-- The child of `c` with bits `a`, `b`, `e` along the three axes. -/
def child (c : Cube) (a b e : Fin 2) : Cube := ⟨c.l + 1, 2 * c.i + a, 2 * c.j + b, 2 * c.k + e⟩

/-- The eight children of `c`, the `x` bit varying fastest. `Composition.cert` zips the positional
multipliers `checkerMu` with rows listed in this order, so reordering needs new multipliers. -/
def children (c : Cube) : List Cube :=
  [c.child 0 0 0, c.child 1 0 0, c.child 0 1 0, c.child 1 1 0, c.child 0 0 1, c.child 1 0 1,
    c.child 0 1 1, c.child 1 1 1]

/-- When `c` lies in the unit cube, the equal cube across face `(t, e)` of `c` if it also lies
there; `none` otherwise (`across_spec`). -/
def across (c : Cube) (t : Fin 3) (e : Fin 2) : Option Cube :=
  if c.i < 2 ^ c.l ∧ c.j < 2 ^ c.l ∧ c.k < 2 ^ c.l then
    let p := c.idx t
    if e = 1 then (if p + 1 < 2 ^ c.l then some (match t with
        | 0 => ⟨c.l, c.i + 1, c.j, c.k⟩ | 1 => ⟨c.l, c.i, c.j + 1, c.k⟩
        | 2 => ⟨c.l, c.i, c.j, c.k + 1⟩)
      else none)
    else (if 0 < p then some (match t with
        | 0 => ⟨c.l, c.i - 1, c.j, c.k⟩ | 1 => ⟨c.l, c.i, c.j - 1, c.k⟩
        | 2 => ⟨c.l, c.i, c.j, c.k - 1⟩)
      else none)
  else none

/-- A cube across has the level of `c`, and both lie in the unit cube. -/
theorem across_spec {c B : Cube} {t : Fin 3} {e : Fin 2} (h : c.across t e = some B) :
    B.l = c.l ∧ c.i < 2 ^ c.l ∧ c.j < 2 ^ c.l ∧ c.k < 2 ^ c.l ∧
      B.i < 2 ^ B.l ∧ B.j < 2 ^ B.l ∧ B.k < 2 ^ B.l := by
  unfold across at h
  fin_cases t <;> fin_cases e <;> simp only [Fin.isValue, idx] at h
  all_goals split_ifs at h with h1 h2
  all_goals simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals exact ⟨rfl, h1.1, h1.2.1, h1.2.2, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega⟩

end Cube

open Cube

/-- The closed intervals `[a, a + w]` and `[b, b + v]` meet; a zero width gives a point, which is
a closed interval, so no width condition is needed. -/
def IvMeet (a w b v : ℕ) : Prop := a ≤ b + v ∧ b ≤ a + w

/-- Both widths are positive and the open intervals `(a, a + w)` and `(b, b + v)` overlap. -/
def IvOpen (a w b v : ℕ) : Prop := 0 < w ∧ 0 < v ∧ a < b + v ∧ b < a + w

/-- A zero width makes `IvOpen` false. -/
theorem not_ivOpen_of_width (a b v : ℕ) : ¬ IvOpen a 0 b v ∧ ¬ IvOpen b v a 0 := by
  simp [IvOpen]

instance (a w b v : ℕ) : Decidable (IvMeet a w b v) := by unfold IvMeet; infer_instance
instance (a w b v : ℕ) : Decidable (IvOpen a w b v) := by unfold IvOpen; infer_instance

/-- The projections of `K` and `M` on axis `t` as open intervals overlap. -/
def AxisOpen (D : ℕ) (K M : Cube) (t : Fin 3) : Prop :=
  IvOpen (K.pos D t) (K.w D) (M.pos D t) (M.w D)

instance (D : ℕ) (K M : Cube) (t : Fin 3) : Decidable (AxisOpen D K M t) := by
  unfold AxisOpen; infer_instance

/-- The closed cubes meet. -/
def Meets (D : ℕ) (K M : Cube) : Prop :=
  IvMeet (K.pos D 0) (K.w D) (M.pos D 0) (M.w D) ∧ IvMeet (K.pos D 1) (K.w D) (M.pos D 1) (M.w D) ∧
    IvMeet (K.pos D 2) (K.w D) (M.pos D 2) (M.w D)

instance (D : ℕ) (K M : Cube) : Decidable (Meets D K M) := by unfold Meets; infer_instance

/-- The number of axes on which the open projections overlap. -/
def openAxes (D : ℕ) (K M : Cube) : ℕ :=
  (if AxisOpen D K M 0 then 1 else 0) + (if AxisOpen D K M 1 then 1 else 0) +
    (if AxisOpen D K M 2 then 1 else 0)

/-- Contact of dimension at least `d` with disjoint interiors; for `3 ≤ d` it never holds
(`not_contact_of_three_le`). -/
def Contact (D d : ℕ) (K M : Cube) : Prop := Meets D K M ∧ d ≤ openAxes D K M ∧ openAxes D K M < 3

instance (D d : ℕ) (K M : Cube) : Decidable (Contact D d K M) := by unfold Contact; infer_instance

/-- 2:1 balance across contacts of dimension at least `d`: faces `2`, edges `1`, vertices `0`. -/
def Balanced (D d : ℕ) (L : List Cube) : Prop :=
  ∀ K ∈ L, ∀ M ∈ L, Contact D d K M → K.l ≤ M.l + 1

instance (D d : ℕ) (L : List Cube) : Decidable (Balanced D d L) := by
  unfold Balanced; infer_instance

/-- `Balanced D d L` implies `Balanced D d' L` for `d ≤ d'`. -/
theorem Balanced.mono {D d d' : ℕ} {L : List Cube} (h : d ≤ d') (hb : Balanced D d L) :
    Balanced D d' L :=
  fun K hK M hM hc => hb K hK M hM ⟨hc.1, le_trans h hc.2.1, hc.2.2⟩

/-- The unit cube with lower corner `(x, y, z)` lies in `c`. -/
def Contains (D : ℕ) (c : Cube) (x y z : ℕ) : Prop :=
  (c.pos D 0 ≤ x ∧ x < c.pos D 0 + c.w D) ∧ (c.pos D 1 ≤ y ∧ y < c.pos D 1 + c.w D) ∧
    (c.pos D 2 ≤ z ∧ z < c.pos D 2 + c.w D)

instance (D : ℕ) (c : Cube) (x y z : ℕ) : Decidable (Contains D c x y z) := by
  unfold Contains; infer_instance

theorem not_contact_of_three_le {D d : ℕ} (h : 3 ≤ d) (K M : Cube) : ¬ Contact D d K M :=
  fun hc => by have := hc.2; omega

/-- Every unit point at resolution `D` lies in exactly one leaf of the unit cube. -/
def Tiles (D : ℕ) (L : List Cube) : Prop :=
  (∀ c ∈ L, c.l ≤ D ∧ c.i < 2 ^ c.l ∧ c.j < 2 ^ c.l ∧ c.k < 2 ^ c.l) ∧
    ∀ x < 2 ^ D, ∀ y < 2 ^ D, ∀ z < 2 ^ D,
      (L.filter fun c => decide (Contains D c x y z)).length = 1

instance (D : ℕ) (L : List Cube) : Decidable (Tiles D L) := by unfold Tiles; infer_instance

/-- Face `(t, e)` of `K` meets `M` in a set of positive area, `M` on the outer side. -/
def OnFace (D : ℕ) (K : Cube) (t : Fin 3) (e : Fin 2) (M : Cube) : Prop :=
  (if e = 1 then K.pos D t + K.w D = M.pos D t else M.pos D t + M.w D = K.pos D t) ∧
    (t = 0 ∨ AxisOpen D K M 0) ∧ (t = 1 ∨ AxisOpen D K M 1) ∧ (t = 2 ∨ AxisOpen D K M 2)

instance (D : ℕ) (K : Cube) (t : Fin 3) (e : Fin 2) (M : Cube) : Decidable (OnFace D K t e M) := by
  unfold OnFace; infer_instance

/-- A face of a leaf meeting a strictly finer leaf. -/
def Hanging (D : ℕ) (L : List Cube) (K : Cube) (t : Fin 3) (e : Fin 2) : Prop :=
  K ∈ L ∧ ∃ M ∈ L, OnFace D K t e M ∧ K.l < M.l

instance (D : ℕ) (L : List Cube) (K : Cube) (t : Fin 3) (e : Fin 2) :
    Decidable (Hanging D L K t e) := by unfold Hanging; infer_instance

/-- The leaf `K` and the eight children of the equal cube across face `(t, e)` are leaves. -/
def Chart (L : List Cube) (K : Cube) (t : Fin 3) (e : Fin 2) : Prop :=
  K ∈ L ∧ ∃ B, K.across t e = some B ∧ ∀ c ∈ B.children, c ∈ L

instance (L : List Cube) (K : Cube) (t : Fin 3) (e : Fin 2) : Decidable (Chart L K t e) := by
  unfold Chart
  cases h : K.across t e with
  | none => exact isFalse (by simp)
  | some B => exact decidable_of_iff (K ∈ L ∧ ∀ c ∈ B.children, c ∈ L) (by simp)

def sides : List (Fin 3 × Fin 2) := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)]

/-- The charts of `L`, one entry per leaf and face; no order is claimed. -/
def charts (L : List Cube) : List (Cube × Fin 3 × Fin 2) :=
  (L.flatMap fun K => sides.map fun s => (K, s)).filter fun p => decide (Chart L p.1 p.2.1 p.2.2)

/-- The charts whose nine cells contain `A`. -/
def multiplicity (L : List Cube) (A : Cube) : ℕ :=
  (charts L).countP fun p =>
    decide (A = p.1 ∨ ∃ B, p.1.across p.2.1 p.2.2 = some B ∧ A ∈ B.children)

/-- On axis `t`, the closed projection of `M` meets the closed interval of length `3 w K` centred
on the projection of `K`. -/
def RingAxis (D : ℕ) (K M : Cube) (t : Fin 3) : Prop :=
  M.pos D t ≤ K.pos D t + 2 * K.w D ∧ K.pos D t ≤ M.pos D t + M.w D + K.w D

instance (D : ℕ) (K M : Cube) (t : Fin 3) : Decidable (RingAxis D K M t) := by
  unfold RingAxis; infer_instance

/-- Every leaf meeting the closed cube of side `3 w K` centred on `K` has level at most
`K.l + 1`. -/
def RingBalanced (D : ℕ) (L : List Cube) : Prop :=
  ∀ K ∈ L, ∀ M ∈ L, RingAxis D K M 0 ∧ RingAxis D K M 1 ∧ RingAxis D K M 2 → M.l ≤ K.l + 1

instance (D : ℕ) (L : List Cube) : Decidable (RingBalanced D L) := by
  unfold RingBalanced; infer_instance

/-! ## Witnesses -/

/-- Unchecked list edit: remove the first occurrence of `c`, if any, and append its children.
Tiling and balance of the witnesses are decided separately. -/
def refine (L : List Cube) (c : Cube) : List Cube := L.erase c ++ c.children

def uniform (l : ℕ) : List Cube :=
  (List.range (2 ^ l)).flatMap fun k => (List.range (2 ^ l)).flatMap fun j =>
    (List.range (2 ^ l)).map fun i => ⟨l, i, j, k⟩

/-- Level one, with `(1,0,0,0)`, `(1,1,0,0)`, `(1,0,1,0)` refined and then the child `(2,1,1,0)`
of `(1,0,0,0)` that touches the edge `x = y = 1/2`. -/
def faceOnlyMesh : List Cube :=
  refine (refine (refine (refine (uniform 1) ⟨1, 0, 0, 0⟩) ⟨1, 1, 0, 0⟩) ⟨1, 0, 1, 0⟩) ⟨2, 1, 1, 0⟩

/-- `faceOnlyMesh` has `36` leaves and satisfies `Tiles 3` and `Balanced 3 2` but not
`Balanced 3 1`; its leaves `(1,1,1,0)` and `(3,3,3,0)` satisfy `Contact 3 1` with `openAxes` `1`. -/
theorem faceOnlyMesh_spec : faceOnlyMesh.length = 36 ∧ Tiles 3 faceOnlyMesh ∧
    Balanced 3 2 faceOnlyMesh ∧ ¬ Balanced 3 1 faceOnlyMesh ∧
    (⟨1, 1, 1, 0⟩ : Cube) ∈ faceOnlyMesh ∧ (⟨3, 3, 3, 0⟩ : Cube) ∈ faceOnlyMesh ∧
    Contact 3 1 ⟨1, 1, 1, 0⟩ ⟨3, 3, 3, 0⟩ ∧ openAxes 3 ⟨1, 1, 1, 0⟩ ⟨3, 3, 3, 0⟩ = 1 := by
  decide +kernel

/-- Level one with `(1,1,0,0)` refined and its far child `(2,3,0,0)` refined. -/
def unchartedMesh : List Cube := refine (refine (uniform 1) ⟨1, 1, 0, 0⟩) ⟨2, 3, 0, 0⟩

/-- `unchartedMesh` has `22` leaves and satisfies `Tiles 3`, `Balanced 3 2`, `Balanced 3 1` and
`Balanced 3 0`; the face `(0, 1)` of `(1,0,0,0)` is `Hanging` and has no `Chart`; six leaf faces
are `Hanging`; `charts` has three entries; `RingBalanced 3` fails. -/
theorem unchartedMesh_spec : unchartedMesh.length = 22 ∧ Tiles 3 unchartedMesh ∧
    Balanced 3 2 unchartedMesh ∧ Balanced 3 1 unchartedMesh ∧ Balanced 3 0 unchartedMesh ∧
    Hanging 3 unchartedMesh ⟨1, 0, 0, 0⟩ 0 1 ∧ ¬ Chart unchartedMesh ⟨1, 0, 0, 0⟩ 0 1 ∧
    ((unchartedMesh.flatMap fun K => sides.map fun s => (K, s)).filter
      fun p => decide (Hanging 3 unchartedMesh p.1 p.2.1 p.2.2)).length = 6 ∧
    (charts unchartedMesh).length = 3 ∧ ¬ RingBalanced 3 unchartedMesh := by
  have hb : Balanced 3 0 unchartedMesh := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, hb.mono (by norm_num), hb.mono (by norm_num), hb,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Level one with `(1,0,0,0)`, `(1,1,0,0)`, `(1,0,1,0)`, `(1,0,0,1)` refined, then `(2,1,1,1)`. -/
def isolatedMesh : List Cube :=
  refine (refine (refine (refine (refine (uniform 1) ⟨1, 0, 0, 0⟩) ⟨1, 1, 0, 0⟩) ⟨1, 0, 1, 0⟩)
    ⟨1, 0, 0, 1⟩) ⟨2, 1, 1, 1⟩

/-- `isolatedMesh` has `43` leaves and satisfies `Tiles 3` and `Balanced 3 2`; the `multiplicity`
of `(3,2,2,2)` is `6`. -/
theorem isolatedMesh_spec : isolatedMesh.length = 43 ∧ Tiles 3 isolatedMesh ∧
    Balanced 3 2 isolatedMesh ∧ multiplicity isolatedMesh ⟨3, 2, 2, 2⟩ = 6 := by
  decide +kernel

end Navier.HangingFaceFlux.NineCell.Octree
