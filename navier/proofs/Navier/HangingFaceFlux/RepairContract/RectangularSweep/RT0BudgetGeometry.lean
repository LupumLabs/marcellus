import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds.Tests
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak.Pairing

/-! Exact geometry and physical norms for five-cell RT₀ certificate coordinates. -/

open InnerProductSpace

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0BudgetGeometry

open FiniteComparison.SplitRT0 (cellDivergence)
open FrozenTrace (Square)
open OldOptimum (Faces)
open Reflection (V square)
open RT0Schedule (PatchData PhysicalAdmits Solution facesOf fineSquare)
open TargetGap (lo unitSquare)

noncomputable section

/-- Each source is multiplied by the corresponding side length to obtain the
positive-coordinate face balance. The remaining equations prescribe every exterior
trace and match the normal on each of the six shared segments. -/
structure CoordinateAdmits (d : PatchData) (s : Solution) : Prop where
  coarseSource : s.coarse.net = d.coarseSource
  lowerLeftSource : s.lowerLeft.net = d.fineSource (0, 0) / 2
  lowerRightSource : s.lowerRight.net = d.fineSource (1, 0) / 2
  upperRightSource : s.upperRight.net = d.fineSource (1, 1) / 2
  upperLeftSource : s.upperLeft.net = d.fineSource (0, 1) / 2
  coarseWest : s.coarse.west = d.coarseWest
  coarseSouth : s.coarse.south = d.coarseSouth
  coarseNorth : s.coarse.north = d.coarseNorth
  lowerRightEast : s.lowerRight.east = d.fineEast 0
  upperRightEast : s.upperRight.east = d.fineEast 1
  lowerLeftSouth : s.lowerLeft.south = d.fineSouth 0
  lowerRightSouth : s.lowerRight.south = d.fineSouth 1
  upperLeftNorth : s.upperLeft.north = d.fineNorth 0
  upperRightNorth : s.upperRight.north = d.fineNorth 1
  lowerHanging : s.coarse.east = s.lowerLeft.west
  upperHanging : s.coarse.east = s.upperLeft.west
  lowerInternalX : s.lowerLeft.east = s.lowerRight.west
  upperInternalX : s.upperLeft.east = s.upperRight.west
  leftInternalY : s.lowerLeft.north = s.upperLeft.south
  rightInternalY : s.lowerRight.north = s.upperRight.south

private theorem CoordinateAdmits.fine_net {d : PatchData} {s : Solution}
    (h : CoordinateAdmits d s) (i j : Fin 2) : (s.child i j).net = d.fineSource (i, j) / 2 := by
  fin_cases i <;> fin_cases j
  · exact h.lowerLeftSource
  · exact h.upperLeftSource
  · exact h.lowerRightSource
  · exact h.upperRightSource

theorem coordinateAdmits_iff_physicalAdmits (d : PatchData) (s : Solution) :
    CoordinateAdmits d s ↔ PhysicalAdmits d s := by
  have coarseDiv (z : ℂ) : planarDivergence s.coarseAt z = s.coarse.net := by
    simpa [Solution.coarseAt, unitSquare] using s.coarse.onSquare_divergence unitSquare z
  have fineDiv (i j : Fin 2) (z : ℂ) :
      planarDivergence (s.childAt i j) z = (s.child i j).net / (1 / 2) :=
    (s.child i j).onSquare_divergence (fineSquare i j) z
  have coarse (r : ℝ) :
      (s.coarseAt ⟨0, r⟩).re = s.coarse.west ∧
      (s.coarseAt ⟨1, r⟩).re = s.coarse.east ∧
      (s.coarseAt ⟨r, 0⟩).im = s.coarse.south ∧
      (s.coarseAt ⟨r, 1⟩).im = s.coarse.north := by
    simpa [Solution.coarseAt, unitSquare, Square.right, Square.top] using
      s.coarse.onSquare_faces unitSquare r
  have fineX (j : Fin 2) (r : ℝ) :
      (s.childAt 0 j ⟨1, r⟩).re = (s.child 0 j).west ∧
      (s.childAt 0 j ⟨3 / 2, r⟩).re = (s.child 0 j).east ∧
      (s.childAt 1 j ⟨3 / 2, r⟩).re = (s.child 1 j).west ∧
      (s.childAt 1 j ⟨2, r⟩).re = (s.child 1 j).east := by
    have a := (s.child 0 j).onSquare_faces (fineSquare 0 j) r
    have b := (s.child 1 j).onSquare_faces (fineSquare 1 j) r
    norm_num [Solution.childAt, fineSquare, lo, Square.right] at a b ⊢
    exact ⟨a.1, a.2.1, b.1, b.2.1⟩
  have fineY (i : Fin 2) (r : ℝ) :
      (s.childAt i 0 ⟨r, 0⟩).im = (s.child i 0).south ∧
      (s.childAt i 0 ⟨r, 1 / 2⟩).im = (s.child i 0).north ∧
      (s.childAt i 1 ⟨r, 1 / 2⟩).im = (s.child i 1).south ∧
      (s.childAt i 1 ⟨r, 1⟩).im = (s.child i 1).north := by
    have a := (s.child i 0).onSquare_faces (fineSquare i 0) r
    have b := (s.child i 1).onSquare_faces (fineSquare i 1) r
    norm_num [Solution.childAt, fineSquare, lo, Square.top] at a b ⊢
    exact ⟨a.2.2.1, a.2.2.2, b.2.2.1, b.2.2.2⟩
  constructor
  · intro h
    constructor
    · intro z
      rw [coarseDiv, h.coarseSource]
    · intro i j z
      rw [fineDiv, h.fine_net]
      ring
    · intro r
      rw [(coarse r).1, (coarse r).2.2.1, (coarse r).2.2.2]
      exact ⟨h.coarseWest, h.coarseSouth, h.coarseNorth⟩
    · intro i j r
      rw [(fineX j r).2.2.2, (fineY i r).1, (fineY i r).2.2.2]
      refine ⟨?_, ?_, ?_⟩
      · fin_cases j
        · exact h.lowerRightEast
        · exact h.upperRightEast
      · fin_cases i
        · exact h.lowerLeftSouth
        · exact h.lowerRightSouth
      · fin_cases i
        · exact h.upperLeftNorth
        · exact h.upperRightNorth
    · intro j r
      rw [(coarse r).2.1, (fineX j r).1]
      fin_cases j
      · exact h.lowerHanging
      · exact h.upperHanging
    · intro j r
      rw [(fineX j r).2.1, (fineX j r).2.2.1]
      fin_cases j
      · exact h.lowerInternalX
      · exact h.upperInternalX
    · intro i r
      rw [(fineY i r).2.1, (fineY i r).2.2.1]
      fin_cases i
      · exact h.leftInternalY
      · exact h.rightInternalY
  · intro h
    have hFine (i j : Fin 2) : (s.child i j).net = d.fineSource (i, j) / 2 := by
      have hz := h.fineSource i j 0
      rw [fineDiv] at hz
      linarith only [hz]
    have hCoarse := h.coarseExterior 0
    rw [(coarse 0).1, (coarse 0).2.2.1, (coarse 0).2.2.2] at hCoarse
    have hExterior (i j : Fin 2) := h.fineExterior i j 0
    simp only [(fineX _ 0).2.2.2, (fineY _ 0).1, (fineY _ 0).2.2.2] at hExterior
    have hHanging (j : Fin 2) := h.hanging j 0
    simp only [(coarse 0).2.1, (fineX _ 0).1] at hHanging
    have hX (j : Fin 2) := h.internalX j 0
    simp only [(fineX _ 0).2.1, (fineX _ 0).2.2.1] at hX
    have hY (i : Fin 2) := h.internalY i 0
    simp only [(fineY _ 0).2.1, (fineY _ 0).2.2.1] at hY
    exact ⟨(coarseDiv 0).symm.trans (h.coarseSource 0), hFine 0 0, hFine 1 0, hFine 1 1, hFine 0 1,
      hCoarse.1, hCoarse.2.1, hCoarse.2.2, (hExterior 0 0).1, (hExterior 0 1).1,
      (hExterior 0 0).2.1, (hExterior 1 0).2.1, (hExterior 0 0).2.2, (hExterior 1 0).2.2,
      hHanging 0, hHanging 1, hX 0, hX 1, hY 0, hY 1⟩

/-- Rows use the chronological cell order of the RT₀ sweep. -/
def solutionFaces (s : Solution) : Cell → Faces :=
  ![s.coarse, s.lowerLeft, s.lowerRight, s.upperRight, s.upperLeft]

/-- The represented field on the five physical cells. -/
def faceField (p : Cell → Faces) : Broken V :=
  WithLp.toLp 2 (fun i => RT0Representation.faceField i (p i))

theorem faceField_sub (p q : Cell → Faces) :
    faceField (fun i => RT0Representation.faceSub (p i) (q i)) = faceField p - faceField q := by
  apply PiLp.ext
  intro i
  rw [PiLp.sub_apply]
  exact RT0Representation.faceField_sub i (p i) (q i)

def form (p : Faces) : ℝ :=
  p.west ^ 2 + p.west * p.east + p.east ^ 2 +
    p.south ^ 2 + p.south * p.north + p.north ^ 2

private theorem sum_five (f : Cell → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- The unit coarse square contributes four times the area of each fine square. -/
theorem faceField_norm_sq (p : Cell → Faces) :
    ‖faceField p‖ ^ 2 = (4 * form (p 0) + form (p 1) + form (p 2) +
      form (p 3) + form (p 4)) / 12 := by
  rw [PiLp.norm_sq_eq_of_L2, sum_five]
  norm_num [faceField, RT0Bounds.face_norm_sq, square, Faces.meanSq, form,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  ring

def pairingForm (p q : Faces) : ℝ :=
  2 * (p.west * q.west + p.east * q.east + p.south * q.south + p.north * q.north) +
    (p.west * q.east + p.east * q.west + p.south * q.north + p.north * q.south)

theorem faceField_inner (p q : Cell → Faces) :
    inner ℝ (faceField p) (faceField q) =
      (4 * pairingForm (p 0) (q 0) + pairingForm (p 1) (q 1) + pairingForm (p 2) (q 2) +
        pairingForm (p 3) (q 3) + pairingForm (p 4) (q 4)) / 24 := by
  have h := norm_sub_sq_real (faceField p) (faceField q)
  rw [← faceField_sub, faceField_norm_sq, faceField_norm_sq, faceField_norm_sq] at h
  dsimp only [form, pairingForm, RT0Representation.faceSub] at h ⊢
  linear_combination h / 2

theorem faceField_inner_witness (p : Cell → Faces) :
    inner ℝ (faceField p)
      (faceField ![⟨0, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 1, 0, 0⟩]) =
      (4 * ((p 0).west + 2 * (p 0).east) + 3 * ((p 1).west + (p 1).east) +
        2 * (p 2).west + (p 2).east + 2 * (p 3).west + (p 3).east +
        3 * ((p 4).west + (p 4).east)) / 24 := by
  rw [faceField_inner]
  norm_num [pairingForm, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  ring

theorem CoordinateAdmits.coarse_eq {d : PatchData} {s : Solution}
    (h : CoordinateAdmits d s) : s.coarse = d.coarse := by
  ext
  · exact h.coarseWest
  · have hb := h.coarseSource
    dsimp [Faces.net] at hb
    dsimp [PatchData.coarse]
    linarith only [hb, h.coarseWest, h.coarseSouth, h.coarseNorth]
  · exact h.coarseSouth
  · exact h.coarseNorth

theorem CoordinateAdmits.coeff_admits {d : PatchData} {s : Solution}
    (h : CoordinateAdmits d s) : PhysicalRT0.Admits d.childData s.coeff := by
  constructor
  · intro i j
    obtain ⟨_, h₁, _, h₃⟩ := s.coefficients i j
    rw [cellDivergence, h₁, h₃]
    have hb := h.fine_net i j
    dsimp [Faces.net] at hb
    change _ = d.fineSource (i, j)
    linarith only [hb]
  · intro j
    change (facesOf s.coeff 0 j).east = (facesOf s.coeff 1 j).west
    rw [s.facesOf_coeff, s.facesOf_coeff]
    fin_cases j
    · exact h.lowerInternalX
    · exact h.upperInternalX
  · intro i
    change (facesOf s.coeff i 0).north = (facesOf s.coeff i 1).south
    rw [s.facesOf_coeff, s.facesOf_coeff]
    fin_cases i
    · exact h.leftInternalY
    · exact h.rightInternalY
  · intro j
    change (facesOf s.coeff 0 j).west = d.coarse.east
    rw [s.facesOf_coeff, ← h.coarse_eq]
    fin_cases j
    · exact h.lowerHanging.symm
    · exact h.upperHanging.symm
  · intro j
    change (facesOf s.coeff 1 j).east = d.fineEast j
    rw [s.facesOf_coeff]
    fin_cases j
    · exact h.lowerRightEast
    · exact h.upperRightEast
  · intro i
    change (facesOf s.coeff i 0).south = d.fineSouth i
    rw [s.facesOf_coeff]
    fin_cases i
    · exact h.lowerLeftSouth
    · exact h.lowerRightSouth
  · intro i
    change (facesOf s.coeff i 1).north = d.fineNorth i
    rw [s.facesOf_coeff]
    fin_cases i
    · exact h.upperLeftNorth
    · exact h.upperRightNorth

theorem solutionFaces_eq_targetFaces (s : Solution) :
    solutionFaces s = RT0Representation.targetFaces ⟨s.coarse, s.coeff⟩ := by
  funext i
  fin_cases i <;> simp [solutionFaces, RT0Representation.targetFaces, s.facesOf_coeff, Solution.child]

theorem CoordinateAdmits.faceField_eq_anchorField {d : PatchData} {s : Solution}
    (h : CoordinateAdmits d s) : faceField (solutionFaces s) = RT0Representation.anchorField d s.coeff := by
  rw [solutionFaces_eq_targetFaces, h.coarse_eq]
  rfl

theorem coordinateAdmits_weakFeasible {d : PatchData} {s : Solution} (h : CoordinateAdmits d s) :
    RT0Weak.WeakFeasible d (faceField (solutionFaces s)) := by
  rw [h.faceField_eq_anchorField]
  exact RT0Weak.admitted_work h.coeff_admits

/-- Two independently admitted repairs differ by an element of the exact weak kernel. -/
theorem coordinateAdmits_sub_mem_weakKernel {d : PatchData} {s t : Solution}
    (hs : CoordinateAdmits d s) (ht : CoordinateAdmits d t) :
    faceField (solutionFaces s) - faceField (solutionFaces t) ∈ RT0Weak.weakKernel := by
  rw [RT0Weak.weakKernel_iff]
  intro φ hφ
  rw [inner_sub_right, coordinateAdmits_weakFeasible hs φ hφ,
    coordinateAdmits_weakFeasible ht φ hφ, sub_self]

theorem physicalAdmits_sub_mem_weakKernel {d : PatchData} {s t : Solution}
    (hs : PhysicalAdmits d s) (ht : PhysicalAdmits d t) :
    faceField (solutionFaces s) - faceField (solutionFaces t) ∈ RT0Weak.weakKernel :=
  coordinateAdmits_sub_mem_weakKernel ((coordinateAdmits_iff_physicalAdmits d s).mpr hs)
    ((coordinateAdmits_iff_physicalAdmits d t).mpr ht)

end

end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0BudgetGeometry
