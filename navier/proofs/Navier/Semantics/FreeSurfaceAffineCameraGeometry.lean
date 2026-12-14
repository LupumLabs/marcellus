import Navier.FreeSurface.CameraModel
import Navier.Semantics.FreeSurfaceAffineCameraMeasure

/-! Real soundness of the actual integer affine-box geometry certificate. -/

namespace Navier.Semantics.FreeSurfaceAffineCameraGeometry

open Set Navier.FreeSurface FreeSurfaceHorizontalRealization FreeSurfaceAffineCameraMeasure

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- One constant choice of all six raw coefficients, shared by every source point. -/
def selection (c : CameraModel.Coefficients) (v : Fin 6 → ℝ) : Prop :=
  ∀ i, (c i).lower ≤ v i ∧ v i ≤ (c i).upper

def matrix (v : Fin 6 → ℝ) : Matrix2 :=
  ![![v 0 / CameraModel.scale, v 1 / CameraModel.scale],
    ![v 2 / CameraModel.scale, v 3 / CameraModel.scale]]

def offset (v : Fin 6 → ℝ) : Horizontal :=
  ![v 4 / CameraModel.scale, v 5 / CameraModel.scale]

def rawDeterminant (v : Fin 6 → ℝ) : ℝ := v 0 * v 3 - v 1 * v 2

theorem scale_real_pos : 0 < (CameraModel.scale : ℝ) := by
  exact_mod_cast CameraModel.scale_pos

theorem product_enclosure (first second : CameraModel.Box) (x y : ℝ)
    (hx : (first.lower : ℝ) ≤ x ∧ x ≤ first.upper)
    (hy : (second.lower : ℝ) ≤ y ∧ y ≤ second.upper) :
    (CameraModel.productLower first second : ℝ) ≤ x * y ∧
      x * y ≤ (CameraModel.productUpper first second : ℝ) := by
  have lowerLL : (CameraModel.productLower first second : ℝ) ≤
      (first.lower : ℝ) * second.lower := by
    exact_mod_cast (show CameraModel.productLower first second ≤ first.lower * second.lower by
      unfold CameraModel.productLower
      omega)
  have lowerLU : (CameraModel.productLower first second : ℝ) ≤
      (first.lower : ℝ) * second.upper := by
    exact_mod_cast (show CameraModel.productLower first second ≤ first.lower * second.upper by
      unfold CameraModel.productLower
      omega)
  have lowerUL : (CameraModel.productLower first second : ℝ) ≤
      (first.upper : ℝ) * second.lower := by
    exact_mod_cast (show CameraModel.productLower first second ≤ first.upper * second.lower by
      unfold CameraModel.productLower
      omega)
  have lowerUU : (CameraModel.productLower first second : ℝ) ≤
      (first.upper : ℝ) * second.upper := by
    exact_mod_cast (show CameraModel.productLower first second ≤ first.upper * second.upper by
      unfold CameraModel.productLower
      omega)
  have upperLL : (first.lower : ℝ) * second.lower ≤
      (CameraModel.productUpper first second : ℝ) := by
    exact_mod_cast (show first.lower * second.lower ≤ CameraModel.productUpper first second by
      unfold CameraModel.productUpper
      omega)
  have upperLU : (first.lower : ℝ) * second.upper ≤
      (CameraModel.productUpper first second : ℝ) := by
    exact_mod_cast (show first.lower * second.upper ≤ CameraModel.productUpper first second by
      unfold CameraModel.productUpper
      omega)
  have upperUL : (first.upper : ℝ) * second.lower ≤
      (CameraModel.productUpper first second : ℝ) := by
    exact_mod_cast (show first.upper * second.lower ≤ CameraModel.productUpper first second by
      unfold CameraModel.productUpper
      omega)
  have upperUU : (first.upper : ℝ) * second.upper ≤
      (CameraModel.productUpper first second : ℝ) := by
    exact_mod_cast (show first.upper * second.upper ≤ CameraModel.productUpper first second by
      unfold CameraModel.productUpper
      omega)
  constructor
  · rcases le_total 0 y with hy0 | hy0
    · have lowerX := mul_le_mul_of_nonneg_right hx.1 hy0
      rcases le_total 0 (first.lower : ℝ) with hfirst | hfirst
      · exact lowerLL.trans ((mul_le_mul_of_nonneg_left hy.1 hfirst).trans lowerX)
      · exact lowerLU.trans ((mul_le_mul_of_nonpos_left hy.2 hfirst).trans lowerX)
    · have lowerX := mul_le_mul_of_nonpos_right hx.2 hy0
      rcases le_total 0 (first.upper : ℝ) with hfirst | hfirst
      · exact lowerUL.trans ((mul_le_mul_of_nonneg_left hy.1 hfirst).trans lowerX)
      · exact lowerUU.trans ((mul_le_mul_of_nonpos_left hy.2 hfirst).trans lowerX)
  · rcases le_total 0 y with hy0 | hy0
    · have upperX := mul_le_mul_of_nonneg_right hx.2 hy0
      rcases le_total 0 (first.upper : ℝ) with hfirst | hfirst
      · exact upperX.trans ((mul_le_mul_of_nonneg_left hy.2 hfirst).trans upperUU)
      · exact upperX.trans ((mul_le_mul_of_nonpos_left hy.1 hfirst).trans upperUL)
    · have upperX := mul_le_mul_of_nonpos_right hx.1 hy0
      rcases le_total 0 (first.lower : ℝ) with hfirst | hfirst
      · exact upperX.trans ((mul_le_mul_of_nonneg_left hy.2 hfirst).trans upperLU)
      · exact upperX.trans ((mul_le_mul_of_nonpos_left hy.1 hfirst).trans upperLL)

theorem determinant_enclosure (c : CameraModel.Coefficients) (v : Fin 6 → ℝ)
    (selected : selection c v) :
    (CameraModel.determinantLower c : ℝ) ≤ rawDeterminant v ∧
      rawDeterminant v ≤ (CameraModel.determinantUpper c : ℝ) := by
  have diagonal := product_enclosure (c 0) (c 3) (v 0) (v 3) (selected 0) (selected 3)
  have offDiagonal := product_enclosure (c 1) (c 2) (v 1) (v 2) (selected 1) (selected 2)
  simp only [CameraModel.determinantLower, CameraModel.determinantUpper, Int.cast_sub,
    rawDeterminant]
  constructor <;> linarith

theorem matrix_determinant (v : Fin 6 → ℝ) :
    Matrix.det (matrix v) = rawDeterminant v / (CameraModel.scale : ℝ) ^ 2 := by
  rw [Matrix.det_fin_two]
  change (v 0 / (CameraModel.scale : ℝ)) * (v 3 / CameraModel.scale) -
    (v 1 / CameraModel.scale) * (v 2 / CameraModel.scale) =
      (v 0 * v 3 - v 1 * v 2) / (CameraModel.scale : ℝ) ^ 2
  field_simp [ne_of_gt scale_real_pos]

theorem determinantFloor_le_abs (c : CameraModel.Coefficients) (v : Fin 6 → ℝ)
    (geometry : CameraModel.Geometry c) (selected : selection c v) :
    (CameraModel.determinantFloor c : ℝ) ≤ |rawDeterminant v| := by
  have bounds := determinant_enclosure c v selected
  by_cases positive : 0 < CameraModel.determinantLower c
  · have floor : ((CameraModel.determinantFloor c : ℕ) : ℤ) =
        CameraModel.determinantLower c := by
      simp [CameraModel.determinantFloor, positive, Int.toNat_of_nonneg positive.le]
    have floorReal : (CameraModel.determinantFloor c : ℝ) =
        (CameraModel.determinantLower c : ℝ) := by exact_mod_cast floor
    rw [floorReal]
    exact bounds.1.trans (le_abs_self _)
  · have negative := geometry.1.resolve_left positive
    have nonnegative : 0 ≤ -CameraModel.determinantUpper c := neg_nonneg.mpr negative.le
    have floor : ((CameraModel.determinantFloor c : ℕ) : ℤ) =
        -CameraModel.determinantUpper c := by
      simp [CameraModel.determinantFloor, positive, Int.toNat_of_nonneg nonnegative]
    have floorReal : (CameraModel.determinantFloor c : ℝ) =
        -(CameraModel.determinantUpper c : ℝ) := by exact_mod_cast floor
    rw [floorReal]
    linarith [neg_le_abs (rawDeterminant v)]

theorem determinant_nonzero (c : CameraModel.Coefficients) (v : Fin 6 → ℝ)
    (geometry : CameraModel.Geometry c) (selected : selection c v) :
    Matrix.det (matrix v) ≠ 0 := by
  have floorPositive : 0 < (CameraModel.determinantFloor c : ℝ) := by
    exact_mod_cast CameraModel.determinantFloor_pos geometry
  have rawPositive := lt_of_lt_of_le floorPositive (determinantFloor_le_abs c v geometry selected)
  rw [matrix_determinant]
  exact div_ne_zero (abs_pos.mp rawPositive) (pow_ne_zero _ (ne_of_gt scale_real_pos))

theorem inverse_bound (c : CameraModel.Coefficients) (v : Fin 6 → ℝ)
    (geometry : CameraModel.Geometry c) (selected : selection c v) :
    |Matrix.det (matrix v)|⁻¹ ≤ (CameraModel.density c : ℝ) / CameraModel.scale := by
  have floorPositive : 0 < (CameraModel.determinantFloor c : ℝ) := by
    exact_mod_cast CameraModel.determinantFloor_pos geometry
  have floorBound := determinantFloor_le_abs c v geometry selected
  have rawPositive := lt_of_lt_of_le floorPositive floorBound
  have covers : (CameraModel.densityNumerator : ℝ) ≤
      (CameraModel.density c : ℝ) * (CameraModel.determinantFloor c : ℝ) := by
    exact_mod_cast CameraModel.ceilDensity_covers (CameraModel.determinantFloor_pos geometry)
  have numerator : (CameraModel.densityNumerator : ℝ) = (CameraModel.scale : ℝ) ^ 3 := by
    exact_mod_cast CameraModel.densityNumerator_eq
  have densityNonnegative : 0 ≤ (CameraModel.density c : ℝ) := Nat.cast_nonneg _
  have scaled : (CameraModel.scale : ℝ) ^ 3 ≤
      (CameraModel.density c : ℝ) * |rawDeterminant v| := by
    rw [← numerator]
    exact covers.trans (mul_le_mul_of_nonneg_left floorBound densityNonnegative)
  rw [matrix_determinant, abs_div,
    abs_of_nonneg (sq_nonneg (CameraModel.scale : ℝ)), inv_div]
  apply (div_le_div_iff₀ rawPositive scale_real_pos).mpr
  nlinarith only [scaled]

theorem unit_product_enclosure (box : CameraModel.Box) (x y : ℝ)
    (hx : (box.lower : ℝ) ≤ x ∧ x ≤ box.upper) (hy : 0 ≤ y ∧ y ≤ 1) :
    ((min 0 box.lower : ℤ) : ℝ) ≤ x * y ∧
      x * y ≤ ((max 0 box.upper : ℤ) : ℝ) := by
  have lowerZero : ((min 0 box.lower : ℤ) : ℝ) ≤ 0 := by
    exact_mod_cast (min_le_left 0 box.lower)
  have lowerX : ((min 0 box.lower : ℤ) : ℝ) ≤ x := by
    have bound : ((min 0 box.lower : ℤ) : ℝ) ≤ (box.lower : ℝ) := by
      exact_mod_cast (min_le_right 0 box.lower)
    exact bound.trans hx.1
  have upperZero : 0 ≤ ((max 0 box.upper : ℤ) : ℝ) := by
    exact_mod_cast (le_max_left 0 box.upper)
  have upperX : x ≤ ((max 0 box.upper : ℤ) : ℝ) := by
    have bound : (box.upper : ℝ) ≤ ((max 0 box.upper : ℤ) : ℝ) := by
      exact_mod_cast (le_max_right 0 box.upper)
    exact hx.2.trans bound
  rcases le_total 0 x with hx0 | hx0
  · refine ⟨lowerZero.trans (mul_nonneg hx0 hy.1), ?_⟩
    have bound := mul_le_mul_of_nonneg_left hy.2 hx0
    have productBound : x * y ≤ x := by simpa only [mul_one] using bound
    exact productBound.trans upperX
  · refine ⟨?_, (mul_nonpos_of_nonpos_of_nonneg hx0 hy.1).trans upperZero⟩
    have bound := mul_le_mul_of_nonpos_left hy.2 hx0
    exact lowerX.trans (by simpa only [mul_one] using bound)

theorem row_enclosure (first second shift : CameraModel.Box) (x z b y0 y1 : ℝ)
    (hx : (first.lower : ℝ) ≤ x ∧ x ≤ first.upper)
    (hz : (second.lower : ℝ) ≤ z ∧ z ≤ second.upper)
    (hb : (shift.lower : ℝ) ≤ b ∧ b ≤ shift.upper)
    (hy0 : 0 ≤ y0 ∧ y0 ≤ 1) (hy1 : 0 ≤ y1 ∧ y1 ≤ 1) :
    (CameraModel.rowLower first second shift : ℝ) ≤ x * y0 + z * y1 + b ∧
      x * y0 + z * y1 + b ≤ (CameraModel.rowUpper first second shift : ℝ) := by
  have firstBound := unit_product_enclosure first x y0 hx hy0
  have secondBound := unit_product_enclosure second z y1 hz hy1
  simp only [CameraModel.rowLower, CameraModel.rowUpper, Int.cast_add]
  constructor <;> linarith

theorem affine_zero (v : Fin 6 → ℝ) (y : Horizontal) :
    affine (matrix v) (offset v) y 0 =
      (v 0 * y 0 + v 1 * y 1 + v 4) / CameraModel.scale := by
  change (Matrix.toLin' (matrix v) y) 0 + (offset v) 0 = _
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change (v 0 / (CameraModel.scale : ℝ) * y 0 + v 1 / CameraModel.scale * y 1) +
    v 4 / CameraModel.scale = _
  ring

theorem affine_one (v : Fin 6 → ℝ) (y : Horizontal) :
    affine (matrix v) (offset v) y 1 =
      (v 2 * y 0 + v 3 * y 1 + v 5) / CameraModel.scale := by
  change (Matrix.toLin' (matrix v) y) 1 + (offset v) 1 = _
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change (v 2 / (CameraModel.scale : ℝ) * y 0 + v 3 / CameraModel.scale * y 1) +
    v 5 / CameraModel.scale = _
  ring

theorem image_inside (c : CameraModel.Coefficients) (v : Fin 6 → ℝ)
    (geometry : CameraModel.Geometry c) (selected : selection c v) :
    MapsTo (affine (matrix v) (offset v)) unitPatch unitPatch := by
  intro y hy
  have y0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := ⟨hy.1 0, hy.2 0⟩
  have y1 : 0 ≤ y 1 ∧ y 1 ≤ 1 := ⟨hy.1 1, hy.2 1⟩
  have row0 := row_enclosure (c 0) (c 1) (c 4) (v 0) (v 1) (v 4) (y 0) (y 1)
    (selected 0) (selected 1) (selected 4) y0 y1
  have row1 := row_enclosure (c 2) (c 3) (c 5) (v 2) (v 3) (v 5) (y 0) (y 1)
    (selected 2) (selected 3) (selected 5) y0 y1
  have low0 : (0 : ℝ) ≤ CameraModel.rowLower (c 0) (c 1) (c 4) := by
    exact_mod_cast geometry.2.1.1
  have high0 : (CameraModel.rowUpper (c 0) (c 1) (c 4) : ℝ) ≤ CameraModel.scale := by
    exact_mod_cast geometry.2.1.2
  have low1 : (0 : ℝ) ≤ CameraModel.rowLower (c 2) (c 3) (c 5) := by
    exact_mod_cast geometry.2.2.1
  have high1 : (CameraModel.rowUpper (c 2) (c 3) (c 5) : ℝ) ≤ CameraModel.scale := by
    exact_mod_cast geometry.2.2.2
  constructor
  · intro i
    fin_cases i
    · change 0 ≤ affine (matrix v) (offset v) y 0
      rw [affine_zero]
      exact div_nonneg (low0.trans row0.1) scale_real_pos.le
    · change 0 ≤ affine (matrix v) (offset v) y 1
      rw [affine_one]
      exact div_nonneg (low1.trans row1.1) scale_real_pos.le
  · intro i
    fin_cases i
    · change affine (matrix v) (offset v) y 0 ≤ 1
      rw [affine_zero]
      apply (div_le_iff₀ scale_real_pos).mpr
      simpa only [one_mul] using row0.2.trans high0
    · change affine (matrix v) (offset v) y 1 ≤ 1
      rw [affine_one]
      apply (div_le_iff₀ scale_real_pos).mpr
      simpa only [one_mul] using row1.2.trans high1

theorem geometry_sound (c : CameraModel.Coefficients) (geometry : CameraModel.Geometry c)
    (v : Fin 6 → ℝ) (selected : selection c v) :
    Matrix.det (matrix v) ≠ 0 ∧
      |Matrix.det (matrix v)|⁻¹ ≤ (CameraModel.density c : ℝ) / CameraModel.scale ∧
      MapsTo (affine (matrix v) (offset v)) unitPatch unitPatch :=
  ⟨determinant_nonzero c v geometry selected, inverse_bound c v geometry selected,
    image_inside c v geometry selected⟩

end
end Navier.Semantics.FreeSurfaceAffineCameraGeometry
