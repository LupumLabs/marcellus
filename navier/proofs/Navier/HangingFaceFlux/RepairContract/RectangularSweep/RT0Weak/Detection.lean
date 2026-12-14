import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak.Moments
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak.Pairing

/-! Finite detection of the RT₀ loads and normal jumps on the five-cell template. -/

open MeasureTheory InnerProductSpace

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak

open Reflection (V square)
open RT0Representation (faceField faceSub faceSmul faceField_sub faceField_smul
  localStreams targetFaces targetField anchorField)
open RT0Schedule (PatchData Target Solution facesOf)
open OldOptimum (Faces)
open FrozenTrace (Square)

noncomputable section

private abbrev Coords := Cell → Fin 4 → ℝ

private def faces (u : Coords) (i : Cell) : Faces := ⟨u i 0, u i 1, u i 2, u i 3⟩

private def encode (p : Cell → Faces) : Coords := fun i =>
  ![(p i).west, (p i).east, (p i).south, (p i).north]

private theorem faces_encode (p : Cell → Faces) (i : Cell) : faces (encode p) i = p i := by
  ext <;> rfl

private def represented : Coords →ₗ[ℝ] Broken V where
  toFun u := WithLp.toLp 2 (fun i => faceField i (faces u i))
  map_add' u v := by
    apply PiLp.ext
    intro i
    change faceField i (faces (u + v) i) = faceField i (faces u i) + faceField i (faces v i)
    have h : faces (u + v) i = faceSub (faces u i) (faceSmul (-1) (faces v i)) := by
      ext <;> simp [faces, faceSub, faceSmul, Pi.add_apply]
    rw [h, faceField_sub, faceField_smul, neg_one_smul, sub_neg_eq_add]
  map_smul' a u := by
    apply PiLp.ext
    intro i
    change faceField i (faceSmul a (faces u i)) = a • faceField i (faces u i)
    exact faceField_smul _ _ _

/-- All cellwise RT₀ polynomials, before testing source or normal traces. -/
def brokenRT0 : Submodule ℝ (Broken V) := LinearMap.range represented

instance : FiniteDimensional ℝ brokenRT0 := LinearMap.finiteDimensional_range _

theorem target_mem_brokenRT0 (q : Target) : targetField q ∈ brokenRT0 := by
  refine ⟨encode (targetFaces q), ?_⟩
  apply PiLp.ext
  intro i
  change faceField i (faces (encode (targetFaces q)) i) = faceField i (targetFaces q i)
  rw [faces_encode]

private def xEnds : Cell → Fin 4 × Fin 4 := ![(0, 1), (1, 2), (2, 3), (2, 3), (1, 2)]
private def yEnds : Cell → Fin 3 × Fin 3 := ![(0, 2), (0, 1), (0, 1), (1, 2), (1, 2)]
private def xMeans (m : Fin 3 → ℝ) : Cell → ℝ := ![m 0, m 1, m 2, m 2, m 1]
private def yMeans (m : Fin 2 → ℝ) : Cell → ℝ := ![m 0 + m 1, m 0, m 0, m 1, m 1]

private def tensorWork (p : Cell → Faces) (x : Fin 4 → ℝ) (y : Fin 3 → ℝ)
    (mx : Fin 3 → ℝ) (my : Fin 2 → ℝ) : ℝ :=
  ∑ i : Cell, (
    (x (xEnds i).2 * (p i).east - x (xEnds i).1 * (p i).west) * yMeans my i +
    (y (yEnds i).2 * (p i).north - y (yEnds i).1 * (p i).south) * xMeans mx i -
    ((p i).net / (square i).side) * xMeans mx i * yMeans my i)

private def unitAt {n : ℕ} (i j : Fin n) : ℝ := if j = i then 1 else 0

private def zeroData : PatchData := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private theorem sum_cells (f : Cell → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private theorem homogeneous_of_tensorWork (p : Cell → Faces)
    (h : ∀ x y mx my, tensorWork p x y mx my = 0) :
    p 0 = ⟨0, 0, 0, 0⟩ ∧ PhysicalRT0.Admits zeroData.childData
      (Solution.mk (p 0) (p 1) (p 2) (p 3) (p 4)).coeff := by
  have source0 := h 0 0 (unitAt 0) (unitAt 0)
  have source1 := h 0 0 (unitAt 1) (unitAt 0)
  have source2 := h 0 0 (unitAt 2) (unitAt 0)
  have source3 := h 0 0 (unitAt 2) (unitAt 1)
  have source4 := h 0 0 (unitAt 1) (unitAt 1)
  have west0 := h (unitAt 0) 0 0 (unitAt 0)
  have south0 := h 0 (unitAt 0) (unitAt 0) 0
  have north0 := h 0 (unitAt 2) (unitAt 0) 0
  have west1 := h (unitAt 1) 0 0 (unitAt 0)
  have west4 := h (unitAt 1) 0 0 (unitAt 1)
  have east1 := h (unitAt 2) 0 0 (unitAt 0)
  have east4 := h (unitAt 2) 0 0 (unitAt 1)
  have east2 := h (unitAt 3) 0 0 (unitAt 0)
  have east3 := h (unitAt 3) 0 0 (unitAt 1)
  have south1 := h 0 (unitAt 0) (unitAt 1) 0
  have south2 := h 0 (unitAt 0) (unitAt 2) 0
  have north1 := h 0 (unitAt 1) (unitAt 1) 0
  have north2 := h 0 (unitAt 1) (unitAt 2) 0
  have north4 := h 0 (unitAt 2) (unitAt 1) 0
  have north3 := h 0 (unitAt 2) (unitAt 2) 0
  norm_num [tensorWork, sum_cells, xEnds, yEnds, xMeans, yMeans, unitAt, square]
    at source0 source1 source2 source3 source4 west0 south0 north0 west1 west4 east1 east4
      east2 east3 south1 south2 north1 north2 north4 north3
  simp (config := { decide := true })
    at west0 south0 north0 west1 west4 east1 east4 east2 east3 south1 south2 north1 north2
       north4 north3
  dsimp [Faces.net] at source0 source1 source2 source3 source4
  have east0 : (p 0).east = 0 := by linarith only [source0, west0, south0, north0]
  let s := Solution.mk (p 0) (p 1) (p 2) (p 3) (p 4)
  refine ⟨?_, ?_⟩
  · ext <;> dsimp <;> linarith only [west0, east0, south0, north0]
  have hw (i j) := congrArg Faces.west (s.facesOf_coeff i j)
  have he (i j) := congrArg Faces.east (s.facesOf_coeff i j)
  have hs (i j) := congrArg Faces.south (s.facesOf_coeff i j)
  have hn (i j) := congrArg Faces.north (s.facesOf_coeff i j)
  change PhysicalRT0.Admits zeroData.childData s.coeff
  constructor
  · intro i j
    obtain ⟨_, h₁, _, h₃⟩ := s.coefficients i j
    rw [FiniteComparison.SplitRT0.cellDivergence, h₁, h₃]
    fin_cases i <;> fin_cases j <;>
      norm_num [zeroData, PatchData.childData, s, Solution.child] <;>
      linarith only [source1, source2, source3, source4]
  · intro j
    change (facesOf s.coeff 0 j).east = (facesOf s.coeff 1 j).west
    rw [he, hw]
    fin_cases j <;> dsimp [s, Solution.child] <;> linarith only [east1, east4]
  · intro i
    change (facesOf s.coeff i 0).north = (facesOf s.coeff i 1).south
    rw [hn, hs]
    fin_cases i <;> dsimp [s, Solution.child] <;> linarith only [north1, north2]
  · intro j
    change (facesOf s.coeff 0 j).west = _
    rw [hw]
    fin_cases j <;> norm_num [zeroData, s, Solution.child, PatchData.childData, PatchData.coarse] <;>
      linarith only [east0, west1, west4]
  · intro j
    change (facesOf s.coeff 1 j).east = _
    rw [he]
    fin_cases j <;> norm_num [zeroData, s, Solution.child, PatchData.childData] <;>
      linarith only [east2, east3]
  · intro i
    change (facesOf s.coeff i 0).south = _
    rw [hs]
    fin_cases i <;> norm_num [zeroData, s, Solution.child, PatchData.childData] <;>
      linarith only [south1, south2]
  · intro i
    change (facesOf s.coeff i 1).north = _
    rw [hn]
    fin_cases i <;> norm_num [zeroData, s, Solution.child, PatchData.childData] <;>
      linarith only [north4, north3]

private theorem xBounds (i : Cell) :
    (square i).left = xNode (xEnds i).1 ∧ (square i).right = xNode (xEnds i).2 := by
  fin_cases i <;> constructor <;> norm_num [square, Square.right, xEnds, xNode] <;> rfl

private theorem yBounds (i : Cell) :
    (square i).bottom = yNode (yEnds i).1 ∧ (square i).top = yNode (yEnds i).2 := by
  fin_cases i <;> constructor <;> norm_num [square, Square.top, yEnds, yNode] <;> rfl

private theorem xMean_eq (i : Cell) {f : ℝ → ℝ} {m : Fin 3 → ℝ}
    (h : ∀ j : Fin 3, (∫ x in (xNode j.castSucc)..(xNode j.succ), f x) = m j) :
    (∫ x in (square i).left..(square i).right, f x) = xMeans m i := by
  rw [(xBounds i).1, (xBounds i).2]
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 2
  · exact h 1

private theorem yMean_eq (i : Cell) {g : ℝ → ℝ} {m : Fin 2 → ℝ} (hg : ContDiff ℝ 1 g)
    (h : ∀ j : Fin 2, (∫ y in (yNode j.castSucc)..(yNode j.succ), g y) = m j) :
    (∫ y in (square i).bottom..(square i).top, g y) = yMeans m i := by
  rw [(yBounds i).1, (yBounds i).2]
  fin_cases i
  · change (∫ y in (yNode 0)..(yNode 2), g y) = m 0 + m 1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.continuous.intervalIntegrable (yNode 0) (yNode 1))
      (hg.continuous.intervalIntegrable (yNode 1) (yNode 2))]
    exact congrArg₂ (· + ·) (h 0) (h 1)
  · exact h 0
  · exact h 0
  · exact h 1
  · exact h 1

private theorem tensorWork_zero {v : Coords} (hv : represented v ∈ weakKernel)
    (x : Fin 4 → ℝ) (y : Fin 3 → ℝ) (mx : Fin 3 → ℝ) (my : Fin 2 → ℝ) :
    tensorWork (faces v) x y mx my = 0 := by
  obtain ⟨f, hf, fx, fi⟩ := exists_xMoments x mx
  obtain ⟨g, hg, gy, gi⟩ := exists_yMoments y my
  let φ := PhysicalRT0.tensor f g
  have hφ : ContDiff ℝ 1 φ := PhysicalRT0.tensor_smooth hf hg
  have h := (weakKernel_iff _).mp hv φ hφ
  rw [PiLp.inner_apply] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  change _ = inner ℝ (gradientField φ hφ i) (faceField i (faces v i))
  rw [tensor_pairing i (faces v i) hf hg]
  rw [(xBounds i).1, (xBounds i).2, (yBounds i).1, (yBounds i).2, fx, fx, gy, gy,
    ← (xBounds i).1, ← (xBounds i).2, ← (yBounds i).1, ← (yBounds i).2,
    xMean_eq i fi, yMean_eq i hg gi]

private theorem zero_admits : PhysicalRT0.Admits zeroData.childData 0 := by
  constructor <;> intros <;>
    norm_num [zeroData, PatchData.childData, PatchData.coarse,
      FiniteComparison.SplitRT0.cellDivergence, FiniteComparison.SplitRT0.horizontalComponent,
      FiniteComparison.SplitRT0.verticalComponent]

private theorem zero_anchor : anchorField zeroData 0 = 0 := by
  rw [← represented.map_zero]
  apply PiLp.ext
  intro i
  change faceField i (targetFaces ⟨zeroData.coarse, 0⟩ i) = faceField i (faces 0 i)
  have he : targetFaces ⟨zeroData.coarse, 0⟩ i = faces 0 i := by
    fin_cases i <;> ext <;>
      norm_num [targetFaces, faces, zeroData, PatchData.coarse, facesOf,
        FiniteComparison.SplitRT0.horizontalComponent, FiniteComparison.SplitRT0.verticalComponent]
  rw [he]

/-- Weakly admissible homogeneous RT₀ fields satisfy every native coefficient constraint. -/
theorem weakKernel_mem_native {w : Broken V} (hr : w ∈ brokenRT0) (hw : w ∈ weakKernel) :
    w ∈ PhysicalComparison.native localStreams := by
  obtain ⟨v, rfl⟩ := hr
  let p := faces v
  let s := Solution.mk (p 0) (p 1) (p 2) (p 3) (p 4)
  obtain ⟨hc, ha⟩ := homogeneous_of_tensorWork p (tensorWork_zero hw)
  have he : represented v = anchorField zeroData s.coeff := by
    apply PiLp.ext
    intro i
    change faceField i (p i) = faceField i (targetFaces ⟨zeroData.coarse, s.coeff⟩ i)
    fin_cases i
    · change faceField 0 (p 0) = faceField 0 zeroData.coarse
      rw [hc]
      congr 1
      ext <;> norm_num [zeroData, PatchData.coarse]
    · change faceField 1 (p 1) = faceField 1 (facesOf s.coeff 0 0)
      rw [s.facesOf_coeff]
      rfl
    · change faceField 2 (p 2) = faceField 2 (facesOf s.coeff 1 0)
      rw [s.facesOf_coeff]
      rfl
    · change faceField 3 (p 3) = faceField 3 (facesOf s.coeff 1 1)
      rw [s.facesOf_coeff]
      rfl
    · change faceField 4 (p 4) = faceField 4 (facesOf s.coeff 0 1)
      rw [s.facesOf_coeff]
      rfl
  have hn := (RT0Representation.mem_native_iff zero_admits _).mpr ⟨s.coeff, ha, he⟩
  simpa only [zero_anchor, sub_zero] using hn

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak
