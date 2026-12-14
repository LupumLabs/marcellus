import Navier.HangingFaceFlux.RepairContract.OldOptimum.Ring

/-! The exact degree-zero repair on the coarse square and its four half-size neighbors.
All trace values are taken with the positive coordinate normal. -/

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Schedule

open OldOptimum (Faces aggregate_balance averagedFaces halfMean)
open PhysicalRT0 (Admits Coeff Data centeredCoordinate fluxPiece referenceCoordinate)
open FiniteComparison.SplitRT0 (cellDivergence coefficientIndex horizontalComponent verticalComponent)
open FrozenTrace (Square)
open TargetGap (Child lo unitSquare)

noncomputable section

structure PatchData where
  coarseSource : ℝ
  coarseWest : ℝ
  coarseSouth : ℝ
  coarseNorth : ℝ
  fineSource : Child → ℝ
  fineEast : Fin 2 → ℝ
  fineSouth : Fin 2 → ℝ
  fineNorth : Fin 2 → ℝ

/-- The three exterior traces and the divergence fix the intact cell's whole east trace. -/
def PatchData.coarse (d : PatchData) : Faces :=
  ⟨d.coarseWest, d.coarseSource + d.coarseWest + d.coarseSouth - d.coarseNorth,
    d.coarseSouth, d.coarseNorth⟩

/-- Both child west traces restrict the same constant on the intact edge. -/
def PatchData.childData (d : PatchData) : Data :=
  ⟨d.fineSource, fun _ => d.coarse.east, d.fineEast, d.fineSouth, d.fineNorth⟩

/-- The incumbent on the right half, together with the forced coarse polynomial,
gives the required feasible anchor. -/
def PatchData.Admissible (d : PatchData) : Prop := ∃ a : Coeff, Admits d.childData a

/-- A unit load confined to the upper-left child with zero exterior normal values. -/
def incompatibleUpperLeft : PatchData :=
  ⟨0, 0, 0, 0, fun c => if c = (0, 1) then 1 else 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem incompatibleUpperLeft_not_admissible : ¬ incompatibleUpperLeft.Admissible := by
  rintro ⟨a, h⟩
  have balance := aggregate_balance h
  norm_num [incompatibleUpperLeft, PatchData.childData, PatchData.coarse, averagedFaces, halfMean]
    at balance

/-- Any broken RT₀ target on the five physical squares. -/
structure Target where
  coarse : Faces
  fine : Coeff

/-- Four coordinate-normal values of a child polynomial in the physical RT₀ basis. -/
def facesOf (u : Coeff) (i j : Fin 2) : Faces :=
  ⟨horizontalComponent u i j (-1), horizontalComponent u i j 1,
    verticalComponent u i j (-1), verticalComponent u i j 1⟩

/-- The lower-left problem has one free face value. Its squared physical objective
is minimized by the following east value, with north fixed by the balance. -/
def lowerLeft (q : Faces) (source west south : ℝ) : Faces :=
  let total := source / 2 + west + south
  let east := (total + q.east - q.north) / 2 + (south - q.south - (west - q.west)) / 4
  ⟨west, east, south, total - east⟩

/-- Integral of the squared mismatch of RT₀ fields on a square of side one half. -/
def cellCost (q p : Faces) : ℝ :=
  let w := p.west - q.west
  let e := p.east - q.east
  let s := p.south - q.south
  let n := p.north - q.north
  (w ^ 2 + w * e + e ^ 2 + s ^ 2 + s * n + n ^ 2) / 12

theorem lowerLeft_cost (q p : Faces) (source west south : ℝ)
    (hsource : p.net = source / 2) (hw : p.west = west) (hs : p.south = south) :
    cellCost q p = cellCost q (lowerLeft q source west south) +
      (p.east - (lowerLeft q source west south).east) ^ 2 / 6 := by
  have hn : p.north = source / 2 + west + south - p.east := by
    dsimp [Faces.net] at hsource
    linarith only [hsource, hw, hs]
  dsimp [cellCost, lowerLeft]
  rw [hw, hs, hn]
  ring

structure Solution where
  coarse : Faces
  lowerLeft : Faces
  lowerRight : Faces
  upperRight : Faces
  upperLeft : Faces

/-- Each solve uses only exterior values and normals already fixed by earlier stages.
At RT₀ the coarse, lower-right, and upper-right solves each have three prescribed
traces. The last receives all four and uses compatibility for its balance. -/
def run (d : PatchData) (_ : d.Admissible) (q : Target) : Solution :=
  let c := d.coarse
  let ll := lowerLeft (facesOf q.fine 0 0) (d.fineSource (0, 0)) c.east (d.fineSouth 0)
  let lr : Faces :=
    ⟨ll.east, d.fineEast 0, d.fineSouth 1,
      d.fineSource (1, 0) / 2 + ll.east + d.fineSouth 1 - d.fineEast 0⟩
  let ur : Faces :=
    ⟨d.fineEast 1 + d.fineNorth 1 - lr.north - d.fineSource (1, 1) / 2,
      d.fineEast 1, lr.north, d.fineNorth 1⟩
  let ul : Faces := ⟨c.east, ur.west, ll.north, d.fineNorth 0⟩
  ⟨c, ll, lr, ur, ul⟩

def Solution.child (s : Solution) (i j : Fin 2) : Faces :=
  if i = 0 then if j = 0 then s.lowerLeft else s.upperLeft
  else if j = 0 then s.lowerRight else s.upperRight

private def faceCoeff (p : Faces) : Fin 4 → ℝ :=
  ![(p.west + p.east) / 2, (p.east - p.west) / 2,
    (p.south + p.north) / 2, (p.north - p.south) / 2]

def Solution.coeff (s : Solution) (k : Fin 16) : ℝ :=
  let i : Fin 2 := ⟨k.val / 8, by omega⟩
  let j : Fin 2 := ⟨k.val / 4 % 2, by omega⟩
  let m : Fin 4 := ⟨k.val % 4, by omega⟩
  faceCoeff (s.child i j) m

theorem Solution.coefficients (s : Solution) (i j : Fin 2) :
    let p := s.child i j
    s.coeff (coefficientIndex i j 0) = (p.west + p.east) / 2 ∧
    s.coeff (coefficientIndex i j 1) = (p.east - p.west) / 2 ∧
    s.coeff (coefficientIndex i j 2) = (p.south + p.north) / 2 ∧
    s.coeff (coefficientIndex i j 3) = (p.north - p.south) / 2 := by
  fin_cases i <;> fin_cases j <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem Solution.facesOf_coeff (s : Solution) (i j : Fin 2) :
    facesOf s.coeff i j = s.child i j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := s.coefficients i j
  ext <;> dsimp [facesOf, horizontalComponent, verticalComponent] <;>
    first | (rw [h₀, h₁]; ring) | (rw [h₂, h₃]; ring)

theorem run_fine_balance {d : PatchData} (ha : d.Admissible) (q : Target) (i j : Fin 2) :
    ((run d ha q).child i j).net = d.fineSource (i, j) / 2 := by
  obtain ⟨a, ha⟩ := ha
  have h := aggregate_balance ha
  dsimp [averagedFaces, halfMean, PatchData.childData] at h
  fin_cases i <;> fin_cases j <;> norm_num [Solution.child, run, lowerLeft, Faces.net] <;>
    linarith only [h]

/-- Solving in the prescribed order yields all coefficient constraints on the four
children, including both restrictions of the same coarse east trace. -/
theorem run_admits {d : PatchData} (ha : d.Admissible) (q : Target) :
    Admits d.childData (run d ha q).coeff := by
  let s := run d ha q
  have hw (i j) := congrArg Faces.west (s.facesOf_coeff i j)
  have he (i j) := congrArg Faces.east (s.facesOf_coeff i j)
  have hs (i j) := congrArg Faces.south (s.facesOf_coeff i j)
  have hn (i j) := congrArg Faces.north (s.facesOf_coeff i j)
  constructor
  · intro i j
    obtain ⟨_, h₁, _, h₃⟩ := s.coefficients i j
    rw [cellDivergence, h₁, h₃]
    have h := run_fine_balance ha q i j
    change (s.child i j).net = _ at h
    dsimp [Faces.net] at h
    change _ = d.fineSource (i, j)
    linarith only [h]
  · intro j; rw [show horizontalComponent s.coeff 0 j 1 = _ from he 0 j,
      show horizontalComponent s.coeff 1 j (-1) = _ from hw 1 j]
    fin_cases j <;> rfl
  · intro i; rw [show verticalComponent s.coeff i 0 1 = _ from hn i 0,
      show verticalComponent s.coeff i 1 (-1) = _ from hs i 1]
    fin_cases i <;> rfl
  · intro j; change (facesOf s.coeff 0 j).west = _
    rw [s.facesOf_coeff]; fin_cases j <;> rfl
  · intro j; change (facesOf s.coeff 1 j).east = _
    rw [s.facesOf_coeff]; fin_cases j <;> rfl
  · intro i; change (facesOf s.coeff i 0).south = _
    rw [s.facesOf_coeff]; fin_cases i <;> rfl
  · intro i; change (facesOf s.coeff i 1).north = _
    rw [s.facesOf_coeff]; fin_cases i <;> rfl

/-- Each of the other four local problems is uniquely determined by its listed traces
and balance. This holds for any represented target. -/
theorem run_forced (d : PatchData) (ha : d.Admissible) (q : Target) :
    let s := run d ha q
    (∀ p : Faces, p.net = d.coarseSource → p.west = d.coarseWest →
      p.south = d.coarseSouth → p.north = d.coarseNorth → p = s.coarse) ∧
    (∀ p : Faces, p.net = d.fineSource (1, 0) / 2 → p.west = s.lowerLeft.east →
      p.south = d.fineSouth 1 → p.east = d.fineEast 0 → p = s.lowerRight) ∧
    (∀ p : Faces, p.net = d.fineSource (1, 1) / 2 → p.south = s.lowerRight.north →
      p.east = d.fineEast 1 → p.north = d.fineNorth 1 → p = s.upperRight) ∧
    (∀ p : Faces, p.west = s.coarse.east → p.south = s.lowerLeft.north →
      p.east = s.upperRight.west → p.north = d.fineNorth 0 → p = s.upperLeft) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hf hw hs hn
    dsimp [Faces.net] at hf
    ext <;> first | exact hw | exact hs | exact hn |
      (dsimp [run, PatchData.coarse]; linarith only [hf, hw, hs, hn])
  · intro p hf hw hs he
    dsimp [Faces.net] at hf
    ext <;> first | exact hw | exact hs | exact he |
      (dsimp [run] at *; linarith only [hf, hw, hs, he])
  · intro p hf hs he hn
    dsimp [Faces.net] at hf
    ext <;> first | exact hs | exact he | exact hn |
      (dsimp [run] at *; linarith only [hf, hs, he, hn])
  · intro p hw hs he hn
    ext <;> assumption

/-- Actual half-size squares in the right half of `(0,2) × (0,1)`. -/
def fineSquare (i j : Fin 2) : Square := ⟨1 + lo i, lo j, 1 / 2, by norm_num⟩

def Solution.coarseAt (s : Solution) : ℂ → ℂ := s.coarse.onSquare unitSquare

def Solution.childAt (s : Solution) (i j : Fin 2) : ℂ → ℂ :=
  (s.child i j).onSquare (fineSquare i j)

theorem Solution.childAt_eq (s : Solution) (i j : Fin 2) (x : ℂ) :
    s.childAt i j x = fluxPiece s.coeff (i, j) (x - 1) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := s.coefficients i j
  apply Complex.ext <;>
    simp [Solution.childAt, Faces.onSquare, fineSquare, Faces.parent, PhysicalRT0.ParentRT0.eval,
      fluxPiece, horizontalComponent, verticalComponent, centeredCoordinate, referenceCoordinate,
      h₀, h₁, h₂, h₃, Complex.sub_re, Complex.sub_im] <;> ring

/-- Pointwise divergence, exterior normals, and common normals on every interface of
the actual patch. The normal identities hold for the full polynomial traces. -/
structure PhysicalAdmits (d : PatchData) (s : Solution) : Prop where
  coarseSource : ∀ z, planarDivergence s.coarseAt z = d.coarseSource
  fineSource : ∀ i j z, planarDivergence (s.childAt i j) z = d.fineSource (i, j)
  coarseExterior : ∀ r, (s.coarseAt ⟨0, r⟩).re = d.coarseWest ∧
    (s.coarseAt ⟨r, 0⟩).im = d.coarseSouth ∧ (s.coarseAt ⟨r, 1⟩).im = d.coarseNorth
  fineExterior : ∀ i j r, (s.childAt 1 j ⟨2, r⟩).re = d.fineEast j ∧
    (s.childAt i 0 ⟨r, 0⟩).im = d.fineSouth i ∧ (s.childAt i 1 ⟨r, 1⟩).im = d.fineNorth i
  hanging : ∀ j r, (s.coarseAt ⟨1, r⟩).re = (s.childAt 0 j ⟨1, r⟩).re
  internalX : ∀ j r, (s.childAt 0 j ⟨3 / 2, r⟩).re = (s.childAt 1 j ⟨3 / 2, r⟩).re
  internalY : ∀ i r, (s.childAt i 0 ⟨r, 1 / 2⟩).im = (s.childAt i 1 ⟨r, 1 / 2⟩).im

theorem run_physical_admits {d : PatchData} (ha : d.Admissible) (q : Target) :
    PhysicalAdmits d (run d ha q) := by
  let s := run d ha q
  have hcoarse r := s.coarse.onSquare_faces unitSquare r
  have hfine i j r := (s.child i j).onSquare_faces (fineSquare i j) r
  simp only [unitSquare, fineSquare, Square.right, Square.top] at hcoarse hfine
  have hw (j : Fin 2) (r : ℝ) : (s.childAt 0 j ⟨1, r⟩).re = (s.child 0 j).west := by
    simpa [Solution.childAt, fineSquare, lo] using (hfine 0 j r).1
  have he (j : Fin 2) (r : ℝ) : (s.childAt 1 j ⟨2, r⟩).re = (s.child 1 j).east := by
    convert (hfine 1 j r).2.1 using 2
    norm_num [Solution.childAt, fineSquare, lo]
  have hs (i : Fin 2) (r : ℝ) : (s.childAt i 0 ⟨r, 0⟩).im = (s.child i 0).south := by
    simpa [Solution.childAt, fineSquare, lo] using (hfine i 0 r).2.2.1
  have hn (i : Fin 2) (r : ℝ) : (s.childAt i 1 ⟨r, 1⟩).im = (s.child i 1).north := by
    convert (hfine i 1 r).2.2.2 using 2
    norm_num [Solution.childAt, fineSquare, lo]
  constructor
  · intro z
    rw [Solution.coarseAt, Faces.onSquare_divergence]
    dsimp [run, PatchData.coarse, unitSquare, Faces.net]; ring
  · intro i j z
    rw [Solution.childAt, Faces.onSquare_divergence, run_fine_balance ha]
    change (d.fineSource (i, j) / 2) / (1 / 2) = _; ring
  · intro r
    refine ⟨?_, ?_, ?_⟩
    · simpa [Solution.coarseAt, s, run, PatchData.coarse, unitSquare] using (hcoarse r).1
    · simpa [Solution.coarseAt, s, run, PatchData.coarse, unitSquare] using (hcoarse r).2.2.1
    · simpa [Solution.coarseAt, s, run, PatchData.coarse, unitSquare] using (hcoarse r).2.2.2
  · intro i j r
    refine ⟨(he j r).trans ?_, (hs i r).trans ?_, (hn i r).trans ?_⟩
    · fin_cases j <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  · intro j r
    rw [hw]
    have h : (s.coarseAt ⟨1, r⟩).re = s.coarse.east := by
      simpa [Solution.coarseAt, unitSquare] using (hcoarse r).2.1
    rw [h]; fin_cases j <;> rfl
  · intro j r
    have h₀ : (s.childAt 0 j ⟨3 / 2, r⟩).re = (s.child 0 j).east := by
      convert (hfine 0 j r).2.1 using 2
      norm_num [Solution.childAt, fineSquare, lo]
    have h₁ : (s.childAt 1 j ⟨3 / 2, r⟩).re = (s.child 1 j).west := by
      convert (hfine 1 j r).1 using 2
      norm_num [Solution.childAt, fineSquare, lo]
    rw [h₀, h₁]; fin_cases j <;> rfl
  · intro i r
    have h₀ : (s.childAt i 0 ⟨r, 1 / 2⟩).im = (s.child i 0).north := by
      simpa [Solution.childAt, fineSquare, lo] using (hfine i 0 r).2.2.2
    have h₁ : (s.childAt i 1 ⟨r, 1 / 2⟩).im = (s.child i 1).south := by
      simpa [Solution.childAt, fineSquare, lo] using (hfine i 1 r).2.2.1
    rw [h₀, h₁]; fin_cases i <;> rfl

end

end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Schedule
