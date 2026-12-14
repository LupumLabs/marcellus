import Navier.HangingFaceFlux.NineCell.Composition

/-! One RT₀ component on a parent split into eight children. A transverse quarter
of the parent carries three nodal values along the component axis. The middle
value is shared by the two children. All masses below are divided by the parent
volume. Multiplication by that volume gives the physical squared norm. -/

namespace Navier.HangingFaceFlux.NineCell.Excess.Hierarchy

noncomputable section

/-- Squared mass of the affine function with the indicated endpoint values,
divided by the volume of its cell. -/
def segmentMass (a b : ℝ) : ℝ := (a ^ 2 + a * b + b ^ 2) / 3

/-- The mass here is the real extension of the existing octree cell mass. -/
theorem cast_cellSq (f : Fin 6 → ℚ) :
    (Octree.cellSq f : ℝ) = ∑ t : Fin 3,
      segmentMass (f (Octree.faceIx t 0)) (f (Octree.faceIx t 1)) := by
  simp [Octree.cellSq, segmentMass]

theorem segmentMass_nonneg (a b : ℝ) : 0 ≤ segmentMass a b := by
  unfold segmentMass
  nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]

/-- One boundary trace can be charged to this component of its incident cell. -/
theorem endpoint_sq_le_four_mass (a b : ℝ) :
    a ^ 2 ≤ 4 * segmentMass a b ∧ b ^ 2 ≤ 4 * segmentMass a b := by
  unfold segmentMass
  constructor <;> nlinarith [sq_nonneg (a + 2 * b), sq_nonneg (2 * a + b)]

abbrev Column := Fin 3 → ℝ

/-- Physical axial mass on the two equal half-intervals. -/
def columnMass (v : Column) : ℝ :=
  (segmentMass (v 0) (v 1) + segmentMass (v 1) (v 2)) / 2

theorem columnMass_nonneg (v : Column) : 0 ≤ columnMass v :=
  div_nonneg (add_nonneg (segmentMass_nonneg _ _) (segmentMass_nonneg _ _)) (by norm_num)

/-- Restriction of the coarse affine interpolant to the three fine nodes. -/
def interpolate (v : Column) : Column := ![v 0, (v 0 + v 2) / 2, v 2]

theorem interpolate_mass (v : Column) :
    columnMass (interpolate v) = segmentMass (v 0) (v 2) := by
  simp [columnMass, segmentMass, interpolate]
  ring

/-- Both one-dimensional squared operator norms are bounded by four. -/
theorem column_bounds (v : Column) :
    columnMass (interpolate v) ≤ 4 * columnMass v ∧
      columnMass (v - interpolate v) ≤ 4 * columnMass v := by
  simp [columnMass, segmentMass, interpolate]
  constructor
  · nlinarith [sq_nonneg (v 0 + v 2 + 4 * v 1), sq_nonneg (v 0 - v 2)]
  · nlinarith [sq_nonneg (v 0 + v 2 + 2 * v 1), sq_nonneg (v 0 - v 2)]

/-- Equality modes for the two different operators. Endpoint interpolation
in the physical mass can increase squared energy by a factor of four. -/
theorem sharp_column_bounds :
    let x : Column := ![1, -1/2, 1]
    let y : Column := ![1, -1, 1]
    columnMass x = 1/4 ∧ columnMass (interpolate x) = 1 ∧
      columnMass y = 1/3 ∧ columnMass (y - interpolate y) = 4/3 := by
  norm_num [columnMass, segmentMass, interpolate, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]

/-- The four transverse columns of one RT₀ component on a cubical parent. -/
abbrev Columns := Fin 4 → Column

def meanColumn (u : Columns) : Column := fun k =>
  (u 0 k + u 1 k + u 2 k + u 3 k) / 4

def parentMass (u : Columns) : ℝ := (∑ j, columnMass (u j)) / 4

private theorem parentMass_nonneg (u : Columns) : 0 ≤ parentMass u :=
  div_nonneg (Finset.sum_nonneg fun j _ => columnMass_nonneg (u j)) (by norm_num)

/-- Splitting off the transverse mean is orthogonal, including when the
common column being subtracted is an oblique interpolant. -/
theorem transverse_variance (u : Columns) (c : Column) :
    parentMass (fun j => u j - c) =
      parentMass (fun j => u j - meanColumn u) + columnMass (meanColumn u - c) := by
  simp only [parentMass, Fin.sum_univ_four, columnMass, segmentMass, Pi.sub_apply, meanColumn]
  ring

/-- The full three-dimensional, one-component parent calculation, including
the averaging of four transverse traces. The second inequality charges the
actual complement of the combined averaging and interpolation map. -/
theorem parent_component_bounds (u : Columns) :
    columnMass (interpolate (meanColumn u)) ≤ 4 * parentMass u ∧
      parentMass (fun j => u j - interpolate (meanColumn u)) ≤ 4 * parentMass u := by
  have hsplit : parentMass u =
      parentMass (fun j => u j - meanColumn u) + columnMass (meanColumn u) := by
    simpa using transverse_variance u 0
  rw [transverse_variance, hsplit]
  have hvar := parentMass_nonneg (fun j => u j - meanColumn u)
  obtain ⟨hc, hd⟩ := column_bounds (meanColumn u)
  constructor <;> linarith

/-- The two squared costs hold in the physical three-component cube mass
at every side length. -/
theorem parent_cube_bounds {H : ℝ} (hH : 0 ≤ H) (u : Fin 3 → Columns) :
    H ^ 3 * (∑ t, columnMass (interpolate (meanColumn (u t)))) ≤
        4 * (H ^ 3 * ∑ t, parentMass (u t)) ∧
      H ^ 3 * (∑ t, parentMass (fun j => u t j - interpolate (meanColumn (u t)))) ≤
        4 * (H ^ 3 * ∑ t, parentMass (u t)) := by
  have work {f : Fin 3 → ℝ} (hf : ∀ t, f t ≤ 4 * parentMass (u t)) :
      H ^ 3 * (∑ t, f t) ≤ 4 * (H ^ 3 * ∑ t, parentMass (u t)) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hf t)
    rw [← Finset.mul_sum] at hsum
    calc
      _ ≤ H ^ 3 * (4 * ∑ t, parentMass (u t)) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hH _)
      _ = _ := by ring
  exact ⟨work (fun t => (parent_component_bounds (u t)).1),
    work (fun t => (parent_component_bounds (u t)).2)⟩

end
end Navier.HangingFaceFlux.NineCell.Excess.Hierarchy
