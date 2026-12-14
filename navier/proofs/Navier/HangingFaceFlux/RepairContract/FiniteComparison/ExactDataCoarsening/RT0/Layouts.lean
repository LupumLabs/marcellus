import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0.Geometry

/-! The old spaces are defined by restriction of a single RT₀ polynomial on each
unrefined parent. Their four-coordinate descriptions are consequences of those equations. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0

open OldOptimum (Faces)
open FrozenTrace (Square)

noncomputable section

abbrev Coordinates := Fin 4 → ℝ

def index (p a : Fin 2) : Fin 4 := ⟨2*p.val + a.val, by omega⟩

def parentSquare (i j : Fin 2) : Square := ⟨i.val, j.val, 1, by norm_num⟩

/-- The two interior face values are evaluations of the parent polynomial at its midlines. -/
def halfFaces (f : Faces) (a b : Fin 2) : Faces :=
  ⟨if a = 0 then f.west else (f.west+f.east)/2,
   if a = 0 then (f.west+f.east)/2 else f.east,
   if b = 0 then f.south else (f.south+f.north)/2,
   if b = 0 then (f.south+f.north)/2 else f.north⟩

theorem halfFaces_restrict (f : Faces) (i j a b : Fin 2) (z : ℂ) :
    (halfFaces f a b).onSquare (square (index i a,index j b)) z =
      f.onSquare (parentSquare i j) z := by
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [OldOptimum.Faces.onSquare, OldOptimum.Faces.parent, PhysicalRT0.ParentRT0.eval,
      parentSquare, square, index, halfFaces] <;> ring

def FitsParent (q : Edges) (i j : Fin 2) : Prop :=
  ∃ f : Faces, ∀ a b, faces q (index i a,index j b) = halfFaces f a b

inductive Layout | bottom | right deriving DecidableEq

/-- The bottom-refined mesh keeps the top two unit parents whole. The
right-refined mesh keeps the left two unit parents whole. -/
def Fits : Layout → Edges → Prop
  | .bottom, q => ∀ i, FitsParent q i 1
  | .right, q => ∀ j, FitsParent q 0 j

/-- The center hat at unit scale and three half-unit nodal hats at
`(3/2,1/2)`, `(3/2,3/2)`, and `(3/2,1)`, respectively. -/
def rightNodes (t : Coordinates) : Nodes :=
  ![![t 0/4,t 0/2,t 0/4], ![t 0/2,t 0,t 0/2],
    ![t 0/4+t 1,t 0/2+t 3,t 0/4+t 2]]

private def nodalFaces (sw se nw ne : ℝ) : Faces :=
  ⟨2*(nw-sw),2*(ne-se),-2*(se-sw),-2*(ne-nw)⟩

private theorem right_fits (t : Coordinates) : Fits .right (curl (rightNodes t)) := by
  intro j
  let k := t 0
  let lower : Faces := ⟨0,k,0,-k⟩
  let upper : Faces := ⟨0,-k,-k,0⟩
  refine ⟨if j = 0 then lower else upper, ?_⟩
  intro a b
  fin_cases j <;> fin_cases a <;> fin_cases b
  · change nodalFaces 0 0 0 (k/4) = halfFaces lower 0 0
    ext <;> dsimp [nodalFaces,halfFaces,lower] <;> ring
  · change nodalFaces 0 (k/4) 0 (k/2) = halfFaces lower 0 1
    ext <;> dsimp [nodalFaces,halfFaces,lower] <;> ring
  · change nodalFaces 0 0 (k/4) (k/2) = halfFaces lower 1 0
    ext <;> dsimp [nodalFaces,halfFaces,lower] <;> ring
  · change nodalFaces (k/4) (k/2) (k/2) k = halfFaces lower 1 1
    ext <;> dsimp [nodalFaces,halfFaces,lower] <;> ring
  · change nodalFaces 0 (k/2) 0 (k/4) = halfFaces upper 0 0
    ext <;> dsimp [nodalFaces,halfFaces,upper] <;> ring
  · change nodalFaces 0 (k/4) 0 0 = halfFaces upper 0 1
    ext <;> dsimp [nodalFaces,halfFaces,upper] <;> ring
  · change nodalFaces (k/2) k (k/4) (k/2) = halfFaces upper 1 0
    ext <;> dsimp [nodalFaces,halfFaces,upper] <;> ring
  · change nodalFaces (k/4) (k/2) 0 0 = halfFaces upper 1 1
    ext <;> dsimp [nodalFaces,halfFaces,upper] <;> ring

theorem right_coordinates (v : Nodes) :
    Fits .right (curl v) ↔ ∃ t, rightNodes t = v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h 0
    obtain ⟨q, hq⟩ := h 1
    have vertical (a : Fin 2) (f : Faces) (j : Fin 2)
        (hf : ∀ x y, faces (curl v) (index 0 x,index j y) = halfFaces f x y) :
        (faces (curl v) (index 0 a,index j 0)).east =
          (faces (curl v) (index 0 a,index j 1)).east :=
      (congrArg Faces.east (hf a 0)).trans (congrArg Faces.east (hf a 1)).symm
    have e0 := vertical 0 p 0 hp
    have e1 := vertical 1 p 0 hp
    have e2 := vertical 0 q 1 hq
    have e3 := vertical 1 q 1 hq
    have e4 := (congrArg Faces.north (hp 0 1)).trans (congrArg Faces.north (hp 1 1)).symm
    change 2*(v 0 0-0) = 2*(v 0 1-v 0 0) at e0
    change 2*(v 1 0-0) = 2*(v 1 1-v 1 0) at e1
    change 2*(v 0 2-v 0 1) = 2*(0-v 0 2) at e2
    change 2*(v 1 2-v 1 1) = 2*(0-v 1 2) at e3
    change -2*(v 0 1-0) = -2*(v 1 1-v 0 1) at e4
    refine ⟨![v 1 1, v 2 0-v 1 1/4, v 2 2-v 1 1/4, v 2 1-v 1 1/2], ?_⟩
    have a : v 1 1/4 = v 0 0 := by linarith only [e0,e4]
    have b : v 1 1/2 = v 0 1 := by linarith only [e4]
    have c : v 1 1/4 = v 0 2 := by linarith only [e2,e4]
    have d : v 1 1/2 = v 1 0 := by linarith only [e1]
    have e : v 1 1/2 = v 1 2 := by linarith only [e3]
    have cancel (x y : ℝ) : x + (y-x) = y := by ring
    funext i j
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact a
      | exact b
      | exact c
      | exact d
      | exact e
      | exact cancel _ _
  · rintro ⟨t,rfl⟩
    exact right_fits t

/-- Rotate the square through a quarter turn, taking the top parents to the left parents. -/
def turn (q : Edges) : Edges := (fun i j => -q.2 j i.rev, fun i j => q.1 j i.rev)

private def turnFaces (f : Faces) : Faces := ⟨-f.north,-f.south,f.west,f.east⟩
private def unturnFaces (f : Faces) : Faces := ⟨f.south,f.north,-f.east,-f.west⟩

private theorem unturn_turnFaces (f : Faces) : unturnFaces (turnFaces f) = f := by
  ext <;> simp [unturnFaces,turnFaces]
private theorem turn_unturnFaces (f : Faces) : turnFaces (unturnFaces f) = f := by
  ext <;> simp [unturnFaces,turnFaces]

private theorem turn_cell (q : Edges) (p a b : Fin 2) :
    faces (turn q) (index 0 a,index p b) =
      turnFaces (faces q (index p b,index 1 a.rev)) := by
  fin_cases p <;> fin_cases a <;> fin_cases b <;> rfl

private theorem turn_half (f : Faces) (a b : Fin 2) :
    turnFaces (halfFaces f b a.rev) = halfFaces (turnFaces f) a b := by
  fin_cases a <;> fin_cases b <;> ext <;> dsimp [turnFaces,halfFaces] <;> ring

theorem fits_turn (q : Edges) : Fits .bottom q ↔ Fits .right (turn q) := by
  constructor
  · intro h p
    obtain ⟨f,hf⟩ := h p
    exact ⟨turnFaces f,fun a b => (turn_cell q p a b).trans
      ((congrArg turnFaces (hf b a.rev)).trans (turn_half f a b))⟩
  · intro h p
    obtain ⟨f,hf⟩ := h p
    refine ⟨unturnFaces f,fun a b => ?_⟩
    apply Function.LeftInverse.injective unturn_turnFaces
    have e := hf b.rev a
    rw [turn_cell, Fin.rev_rev] at e
    calc
      _ = halfFaces f b.rev a := e
      _ = halfFaces (turnFaces (unturnFaces f)) b.rev a := by rw [turn_unturnFaces]
      _ = _ := by simpa only [Fin.rev_rev] using (turn_half (unturnFaces f) b.rev a).symm

def turnNodes (v : Nodes) : Nodes := fun i j => v j i.rev
def unturnNodes (v : Nodes) : Nodes := fun i j => v j.rev i

private theorem unturn_turn (v : Nodes) : unturnNodes (turnNodes v) = v := by
  funext i j
  simp [unturnNodes,turnNodes]
private theorem turn_unturn (v : Nodes) : turnNodes (unturnNodes v) = v := by
  funext i j
  simp [unturnNodes,turnNodes]

private theorem five_cases {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (i : Fin 5) : P i := by
  fin_cases i <;> assumption

private theorem grid_turn (v : Nodes) (i j : Fin 5) :
    grid (turnNodes v) i j = grid v j i.rev := by
  have r0 : (0 : Fin 5).rev = 4 := rfl
  have r1 : (1 : Fin 5).rev = 3 := rfl
  have r2 : (2 : Fin 5).rev = 2 := rfl
  have r3 : (3 : Fin 5).rev = 1 := rfl
  have r4 : (4 : Fin 5).rev = 0 := rfl
  have s0 : (0 : Fin 3).rev = 2 := rfl
  have s1 : (1 : Fin 3).rev = 1 := rfl
  have s2 : (2 : Fin 3).rev = 0 := rfl
  revert i j
  apply five_cases <;> apply five_cases <;>
    simp only [r0,r1,r2,r3,r4,grid,Matrix.cons_val,turnNodes,s0,s1,s2,Pi.zero_apply]

theorem turn_curl (v : Nodes) : turn (curl v) = curl (turnNodes v) := by
  apply Prod.ext <;> funext i j <;>
    simp only [turn,curl,curlGrid,grid_turn,Fin.rev_succ,Fin.rev_castSucc] <;> ring

def layoutNodes : Layout → Coordinates → Nodes
  | .right, t => rightNodes t
  | .bottom, t => unturnNodes (rightNodes t)

theorem layout_coordinates (l : Layout) (v : Nodes) :
    Fits l (curl v) ↔ ∃ t, layoutNodes l t = v := by
  cases l with
  | right => exact right_coordinates v
  | bottom =>
    rw [fits_turn, turn_curl, right_coordinates]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t,(congrArg unturnNodes ht).trans (unturn_turn _)⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t,(turn_unturn _).symm⟩

/-- These four degrees of freedom exhaust the full conforming exact-data fiber,
including all competitors on the two unrefined parents and the eight fine leaves. -/
theorem exact_fiber (l : Layout) (q : Edges) :
    retained q = 0 ∧ Fits l q ↔ ∃ t, curl (layoutNodes l t) = q := by
  constructor
  · rintro ⟨hd,hp⟩
    obtain ⟨v,rfl⟩ := exists_curl_of_retained_zero hd
    obtain ⟨t,rfl⟩ := (layout_coordinates l v).mp hp
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨curl_retained _,(layout_coordinates l _).mpr ⟨t,rfl⟩⟩

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0
