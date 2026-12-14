import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingEnergy

/-! The common overlay of the bottom-refined and right-refined meshes of `[0,2]²`.
Each half-unit cell has four coordinate-normal values. Adjacent cells share the
same edge coordinate, including the two overlap segments of a hanging side. -/

open MeasureTheory
namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0

open OldOptimum (Faces Side)
open FrozenTrace (Square gradient)

noncomputable section

abbrev Cell := Fin 4 × Fin 4
abbrev Edges := (Fin 5 → Fin 4 → ℝ) × (Fin 4 → Fin 5 → ℝ)
abbrev Nodes := Fin 3 → Fin 3 → ℝ
abbrev Grid := Fin 5 → Fin 5 → ℝ

def square (c : Cell) : Square := ⟨c.1.val / 2, c.2.val / 2, 1/2, by norm_num⟩

private def overlayGrid : RectGrid 3 3 where
  x i := i.val / 2
  y i := i.val / 2
  x_strict _ _ h := div_lt_div_of_pos_right ((Nat.cast_lt (α := ℝ)).mpr h) (by norm_num)
  y_strict _ _ h := div_lt_div_of_pos_right ((Nat.cast_lt (α := ℝ)).mpr h) (by norm_num)

private theorem overlay_cell (c : Cell) : (square c).cell = overlayGrid.cell c := by
  simp [overlayGrid,square,Square.cell,Square.right,Square.top,RectGrid.cell,
    RectGrid.xLower,RectGrid.xUpper,RectGrid.yLower,RectGrid.yUpper]
  ring_nf

/-- The half-open integration cells partition the square of side two. -/
theorem overlay_tiles :
    (⋃ c : Cell, (square c).cell) = (⟨0,0,2,by norm_num⟩ : Square).cell ∧
      ∀ c d : Cell, c ≠ d → Disjoint (square c).cell (square d).cell := by
  simp only [overlay_cell]
  refine ⟨?_,fun _ _ h => overlayGrid.disjoint_cells h⟩
  rw [overlayGrid.iUnion_cell_eq]
  norm_num [overlayGrid,Square.cell,Square.right,Square.top]

def faces (q : Edges) (c : Cell) : Faces :=
  ⟨q.1 c.1.castSucc c.2, q.1 c.1.succ c.2, q.2 c.1 c.2.castSucc, q.2 c.1 c.2.succ⟩

/-- The normal component is constant on the entire exterior half-edge. -/
def outward (q : Edges) (s : Side) (i : Fin 4) : ℝ :=
  match s with
  | .west => -(q.1 0 i)
  | .east => q.1 4 i
  | .south => -(q.2 i 0)
  | .north => q.2 i 4

/-- Restrict each old leaf's divergence polynomial to every overlap cell and its
exterior normal trace to every overlap segment. Internal edges are shared unknowns. -/
def retained (q : Edges) : (Cell → ℝ) × (Side → Fin 4 → ℝ) :=
  (fun c => (faces q c).net / (square c).side, outward q)

theorem retained_divergence (q : Edges) (c : Cell) (z : ℂ) :
    planarDivergence ((faces q c).onSquare (square c)) z = (retained q).1 c :=
  (faces q c).onSquare_divergence _ _

/-- Public geometric check on the signed exterior rows, for every tangential coordinate. -/
theorem retained_exterior (q : Edges) (i : Fin 4) (r : ℝ) :
    -(((faces q (0,i)).onSquare (square (0,i)) ⟨0,r⟩).re) = (retained q).2 .west i ∧
    ((faces q (3,i)).onSquare (square (3,i)) ⟨2,r⟩).re = (retained q).2 .east i ∧
    -(((faces q (i,0)).onSquare (square (i,0)) ⟨r,0⟩).im) = (retained q).2 .south i ∧
    ((faces q (i,3)).onSquare (square (i,3)) ⟨r,2⟩).im = (retained q).2 .north i := by
  have hw := ((faces q (0,i)).onSquare_faces (square (0,i)) r).1
  have he := ((faces q (3,i)).onSquare_faces (square (3,i)) r).2.1
  have hs := ((faces q (i,0)).onSquare_faces (square (i,0)) r).2.2.1
  have hn := ((faces q (i,3)).onSquare_faces (square (i,3)) r).2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [retained,outward,faces,square] using congrArg Neg.neg hw
  · rw [show (square (3,i)).right = 2 by norm_num [square,Square.right]] at he
    exact he
  · simpa [retained,outward,faces,square] using congrArg Neg.neg hs
  · rw [show (square (i,3)).top = 2 by norm_num [square,Square.top]] at hn
    exact hn

/-- The shared coefficients imply actual equality of pointwise physical normals. -/
theorem internal_normals (q : Edges) (i : Fin 3) (j : Fin 4) (r : ℝ) :
    let l := (i.castSucc,j)
    let e := (i.succ,j)
    let b := (j,i.castSucc)
    let n := (j,i.succ)
    (((faces q l).onSquare (square l) ⟨(square l).right,r⟩).re =
      ((faces q e).onSquare (square e) ⟨(square e).left,r⟩).re) ∧
    (((faces q b).onSquare (square b) ⟨r,(square b).top⟩).im =
      ((faces q n).onSquare (square n) ⟨r,(square n).bottom⟩).im) := by
  dsimp only
  rw [((faces q _).onSquare_faces _ r).2.1, ((faces q _).onSquare_faces _ r).1,
    ((faces q _).onSquare_faces _ r).2.2.2, ((faces q _).onSquare_faces _ r).2.2.1]
  exact ⟨rfl,rfl⟩

/-- Interior Q₁ nodal values with the zero boundary gauge. -/
def grid (v : Nodes) : Grid :=
  let row (i : Fin 3) : Fin 5 → ℝ := ![0,v i 0,v i 1,v i 2,0]
  ![0,row 0,row 1,row 2,0]

/-- On a half-unit edge the coordinate-normal value of the bilinear stream's
curl is its signed endpoint difference divided by the edge length. -/
def curlGrid (g : Grid) : Edges :=
  (fun i j => 2*(g i j.succ - g i j.castSucc),
   fun i j => -2*(g i.succ j - g i.castSucc j))

def curl (v : Nodes) : Edges := curlGrid (grid v)

/-- Bilinear interpolation in the physical coordinates of a half-unit cell. -/
def streamPiece (v : Nodes) (c : Cell) (z : ℂ) : ℝ :=
  let g := grid v
  let a := g c.1.castSucc c.2.castSucc
  let b := g c.1.succ c.2.castSucc
  let d := g c.1.castSucc c.2.succ
  let e := g c.1.succ c.2.succ
  let x := 2*(z.re-(square c).left)
  let y := 2*(z.im-(square c).bottom)
  a + (b-a)*x + (d-a)*y + (e-b-d+a)*(x*y)

/-- The realized RT₀ polynomial is pointwise the physical curl of the Q₁ stream. -/
theorem streamPiece_curl (v : Nodes) (c : Cell) (z : ℂ) :
    (⟨(gradient (streamPiece v c) z).im, -(gradient (streamPiece v c) z).re⟩ : ℂ) =
      (faces (curl v) c).onSquare (square c) z := by
  let g := grid v
  let a := g c.1.castSucc c.2.castSucc
  let b := g c.1.succ c.2.castSucc
  let d := g c.1.castSucc c.2.succ
  let e := g c.1.succ c.2.succ
  have hx := ((Complex.reCLM.hasFDerivAt (x := z)).sub_const (square c).left).const_mul 2
  have hy := ((Complex.imCLM.hasFDerivAt (x := z)).sub_const (square c).bottom).const_mul 2
  have h := (((hx.const_mul (b-a)).const_add a).add (hy.const_mul (d-a))).add
    ((hx.mul hy).const_mul (e-b-d+a))
  change HasFDerivAt (streamPiece v c) _ z at h
  apply Complex.ext <;> simp only [gradient,h.fderiv] <;>
    simp [faces,curl,curlGrid,Faces.onSquare,Faces.parent,PhysicalRT0.ParentRT0.eval,
      square,a,b,d,e,g,smul_apply] <;> ring

private theorem grid_boundary (v : Nodes) (i : Fin 5) :
    grid v i 0 = 0 ∧ grid v i 4 = 0 ∧ grid v 0 i = 0 ∧ grid v 4 i = 0 := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem curl_retained (v : Nodes) : retained (curl v) = 0 := by
  apply Prod.ext
  · funext c
    change (_ - _ + (_ - _)) / _ = 0
    dsimp [curl, curlGrid, faces]
    ring
  · funext s i
    cases s <;> dsimp [retained, outward, curl, curlGrid] <;>
      simp only [(grid_boundary v _).1, (grid_boundary v _).2.1,
        (grid_boundary v _).2.2.1, (grid_boundary v _).2.2.2, sub_self, mul_zero, neg_zero]

/-- Integrate the horizontal flux component upward, starting at the bottom edge. -/
def primitive (q : Edges) (i : Fin 5) : Fin 5 → ℝ :=
  ![0, q.1 i 0 / 2, (q.1 i 0 + q.1 i 1)/2,
    (q.1 i 0 + q.1 i 1 + q.1 i 2)/2,
    (q.1 i 0 + q.1 i 1 + q.1 i 2 + q.1 i 3)/2]

private theorem primitive_step (q : Edges) (i : Fin 5) (j : Fin 4) :
    2 * (primitive q i j.succ - primitive q i j.castSucc) = q.1 i j := by
  fin_cases j <;> dsimp [primitive] <;> ring

theorem primitive_curl (v : Nodes) (i j : Fin 5) : primitive (curl v) i j = grid v i j := by
  fin_cases j <;> dsimp [primitive, curl, curlGrid] <;> rw [(grid_boundary v i).1] <;> ring

theorem curl_injective : Function.Injective curl := by
  intro v w h
  funext i j
  have eqn := congrArg (fun q => primitive q (i.succ.castSucc) (j.succ.castSucc)) h
  rw [primitive_curl, primitive_curl] at eqn
  fin_cases i <;> fin_cases j <;> exact eqn

/-- Every conforming overlay RT₀ field with these retained data is a nodal curl.
The primitive recovers its second component from cell balance and the bottom trace. -/
theorem exists_curl_of_retained_zero {q : Edges} (h : retained q = 0) : ∃ v, curl v = q := by
  have edge (s : Side) (i : Fin 4) : outward q s i = 0 :=
    congrArg (fun d : (Cell → ℝ) × (Side → Fin 4 → ℝ) => d.2 s i) h
  have net (i j : Fin 4) : q.1 i.succ j - q.1 i.castSucc j +
      (q.2 i j.succ - q.2 i j.castSucc) = 0 := by
    have e := congrArg (fun d : (Cell → ℝ) × (Side → Fin 4 → ℝ) => d.1 (i,j)) h
    change (_ - _ + (_ - _)) / (1/2 : ℝ) = 0 at e
    dsimp [faces] at e
    linarith only [e]
  have hor (i : Fin 4) (j : Fin 5) :
      -2*(primitive q i.succ j - primitive q i.castSucc j) = q.2 i j := by
    induction j using Fin.induction with
    | zero =>
      have ez : -(q.2 i 0) = 0 := edge .south i
      dsimp [primitive]
      linarith only [ez]
    | succ j ih => linarith only [ih, primitive_step q i.succ j,
        primitive_step q i.castSucc j, net i j]
  have sides (j : Fin 5) : primitive q 0 j = 0 ∧ primitive q 4 j = 0 := by
    induction j using Fin.induction with
    | zero => exact ⟨rfl,rfl⟩
    | succ j ih =>
      have w : -(q.1 0 j) = 0 := edge .west j
      have e : q.1 4 j = 0 := edge .east j
      constructor
      · linarith only [ih.1, primitive_step q 0 j, w]
      · linarith only [ih.2, primitive_step q 4 j, e]
  have top (i : Fin 5) : primitive q i 4 = 0 := by
    induction i using Fin.induction with
    | zero => exact (sides 4).1
    | succ i ih =>
      have n : q.2 i 4 = 0 := edge .north i
      linarith only [ih, hor i 4, n]
  let v : Nodes := fun i j => primitive q i.succ.castSucc j.succ.castSucc
  have recovers : grid v = primitive q := by
    funext i j
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (sides _).1.symm
      | exact (sides _).2.symm
      | exact (top _).symm
  refine ⟨v, ?_⟩
  unfold curl
  rw [recovers]
  exact Prod.ext (funext fun i => funext fun j => primitive_step q i j)
    (funext fun i => funext fun j => hor i j)

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.RT0
