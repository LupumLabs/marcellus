import Mathlib.Tactic

/-! Exact integer geometry of a finite affine camera in Q32 turns. -/

namespace Navier.FreeSurface.CameraModel

set_option autoImplicit false
set_option maxHeartbeats 2000000

def scale : ℤ := 4294967296
def densityNumerator : ℕ := 79228162514264337593543950336
def maxBranches : ℕ := 16

structure Box where
  lower : ℤ
  upper : ℤ

def Box.Valid (box : Box) : Prop :=
  -scale ≤ box.lower ∧ box.lower ≤ box.upper ∧ box.upper ≤ scale

instance (box : Box) : Decidable box.Valid :=
  inferInstanceAs (Decidable (-scale ≤ box.lower ∧ box.lower ≤ box.upper ∧ box.upper ≤ scale))

abbrev Coefficients := Fin 6 → Box

def Valid (coefficients : Coefficients) : Prop := ∀ i, (coefficients i).Valid

def productLower (first second : Box) : ℤ :=
  min (min (first.lower * second.lower) (first.lower * second.upper))
    (min (first.upper * second.lower) (first.upper * second.upper))

def productUpper (first second : Box) : ℤ :=
  max (max (first.lower * second.lower) (first.lower * second.upper))
    (max (first.upper * second.lower) (first.upper * second.upper))

def determinantLower (c : Coefficients) : ℤ := productLower (c 0) (c 3) - productUpper (c 1) (c 2)
def determinantUpper (c : Coefficients) : ℤ := productUpper (c 0) (c 3) - productLower (c 1) (c 2)

def rowLower (first second offset : Box) : ℤ := offset.lower + min 0 first.lower + min 0 second.lower
def rowUpper (first second offset : Box) : ℤ := offset.upper + max 0 first.upper + max 0 second.upper
def RowInside (first second offset : Box) : Prop :=
  0 ≤ rowLower first second offset ∧ rowUpper first second offset ≤ scale

instance (first second offset : Box) : Decidable (RowInside first second offset) :=
  inferInstanceAs (Decidable (0 ≤ rowLower first second offset ∧ rowUpper first second offset ≤ scale))

def Geometry (c : Coefficients) : Prop :=
  (0 < determinantLower c ∨ determinantUpper c < 0) ∧
  RowInside (c 0) (c 1) (c 4) ∧ RowInside (c 2) (c 3) (c 5)

def determinantFloor (c : Coefficients) : ℕ :=
  if 0 < determinantLower c then (determinantLower c).toNat else (-determinantUpper c).toNat

def ceilDensity (floor : ℕ) : ℕ :=
  densityNumerator / floor + if densityNumerator % floor = 0 then 0 else 1

def density (c : Coefficients) : ℕ := ceilDensity (determinantFloor c)

theorem scale_pos : 0 < scale := by norm_num [scale]
theorem densityNumerator_eq : (densityNumerator : ℤ) = scale ^ 3 := by norm_num [scale, densityNumerator]

theorem Box.Valid.lower_bounds {box : Box} (h : box.Valid) : -scale ≤ box.lower ∧ box.lower ≤ scale :=
  ⟨h.1, h.2.1.trans h.2.2⟩

theorem Box.Valid.upper_bounds {box : Box} (h : box.Valid) : -scale ≤ box.upper ∧ box.upper ≤ scale :=
  ⟨h.1.trans h.2.1, h.2.2⟩

theorem product_bound {x y : ℤ} (hx : -scale ≤ x ∧ x ≤ scale)
    (hy : -scale ≤ y ∧ y ≤ scale) : -(scale ^ 2) ≤ x * y ∧ x * y ≤ scale ^ 2 := by
  have ax : |x| ≤ scale := abs_le.mpr hx
  have ay : |y| ≤ scale := abs_le.mpr hy
  have bound := mul_le_mul ax ay (abs_nonneg y) scale_pos.le
  rw [← abs_mul, ← pow_two] at bound
  exact abs_le.mp bound

theorem product_bounds {first second : Box} (hf : first.Valid) (hs : second.Valid) :
    -(scale ^ 2) ≤ productLower first second ∧
      productLower first second ≤ productUpper first second ∧
      productUpper first second ≤ scale ^ 2 := by
  have ll := product_bound hf.lower_bounds hs.lower_bounds
  have lu := product_bound hf.lower_bounds hs.upper_bounds
  have ul := product_bound hf.upper_bounds hs.lower_bounds
  have uu := product_bound hf.upper_bounds hs.upper_bounds
  dsimp only [productLower, productUpper]
  constructor
  · exact le_min (le_min ll.1 lu.1) (le_min ul.1 uu.1)
  constructor
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  · exact max_le (max_le ll.2 lu.2) (max_le ul.2 uu.2)

theorem determinant_bounds {c : Coefficients} (h : Valid c) :
    -(2 * scale ^ 2) ≤ determinantLower c ∧ determinantLower c ≤ determinantUpper c ∧
      determinantUpper c ≤ 2 * scale ^ 2 := by
  have diagonal := product_bounds (h 0) (h 3)
  have offDiagonal := product_bounds (h 1) (h 2)
  dsimp only [determinantLower, determinantUpper]
  omega

theorem determinantFloor_pos {c : Coefficients} (h : Geometry c) : 0 < determinantFloor c := by
  have sign := h.1
  unfold determinantFloor
  split <;> omega

theorem determinantFloor_bound {c : Coefficients} (valid : Valid c) :
    determinantFloor c ≤ 36893488147419103232 := by
  have bounds := determinant_bounds valid
  norm_num [scale] at bounds
  unfold determinantFloor
  split <;> omega

theorem ceilDensity_bound (floor : ℕ) :
    ceilDensity floor ≤ densityNumerator + 1 := by
  have quotient := Nat.div_le_self densityNumerator floor
  unfold ceilDensity
  split <;> omega

theorem ceilDensity_covers {floor : ℕ} (positive : 0 < floor) :
    densityNumerator ≤ ceilDensity floor * floor := by
  have remainder := Nat.mod_lt densityNumerator positive
  have decomposition := Nat.div_add_mod densityNumerator floor
  unfold ceilDensity
  split <;> nlinarith

end Navier.FreeSurface.CameraModel
