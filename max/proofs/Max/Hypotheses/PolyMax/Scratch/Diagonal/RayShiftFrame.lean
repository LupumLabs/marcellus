import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftRadial
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesTransport

/-! # Geometry of the shifted rational frame

For a nearest-site chart put H = D + 5t/2 at anchor distance D,
where t lies between half the nearest distance and the whole one.
A unit-scale radial code and three normalized Cartesian coordinates
supply a common quartic shift. The variable t is not frozen when
differentiating the frame.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftFrame

open RayRationalFrame RayShiftRadial
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {f : Chart n} {x : Space} {β : ℝ}

def D (p : Fin n → Space) (f : Chart n) (i : Fin n) := dist (p f.1) (p i)

def H (p : Fin n → Space) (f : Chart n) (i : Fin n) (x : Space) :=
  D p f i + 5/2 * height p f x

def axis (p : Fin n → Space) (f : Chart n) (i : Fin n) (k : Fin 3) (x : Space) :=
  (p i - p f.1) k / H p f i x

def radial (p : Fin n → Space) (f : Chart n) (i : Fin n) (x : Space) :=
  code (D p f) (height p f x) i

def factor (p : Fin n → Space) (f : Chart n) (β : ℝ) (i : Fin n) (x : Space) :=
  33/32 + β * (radial p f i x + β * (axis p f i 0 x +
    β * (axis p f i 1 x + β * axis p f i 2 x)))

def Small (β : ℝ) := 0 ≤ β ∧ β ≤ 1/256

theorem d0 (p : Fin n → Space) (f : Chart n) (i : Fin n) : 0 ≤ D p f i := dist_nonneg

theorem positive (pos : 0 < height p f x) (i : Fin n) : 0 < H p f i x :=
  add_pos_of_nonneg_of_pos (d0 ..) (mul_pos (by norm_num) pos)

theorem lengths (h : Fits p f x) (i : Fin n) :
    height p f x / 2 ≤ H p f i x - dist x (p i) ∧
      H p f i x - dist x (p i) ≤ 9/2 * height p f x := by
  rw [H,D]
  constructor
  · linarith only [dist_triangle x (p f.1) (p i),h.upper]
  linarith only [dist_triangle_left (p f.1) (p i) x,h.upper]

theorem bounds (h : Fits p f x) (i : Fin n) :
    dist x (p i) < H p f i x ∧ H p f i x ≤ 9/2 * dist x (p i) := by
  constructor
  · linarith only [(lengths h i).1,h.pos]
  rw [H,D]
  linarith only [dist_triangle_left (p f.1) (p i) x,h.lower,h.near i]

theorem axis_le (pos : 0 < height p f x) (i : Fin n) (k : Fin 3) :
    |axis p f i k x| ≤ 1 := by
  rw [axis,abs_div,abs_of_pos (positive pos i),div_le_one (positive pos i)]
  refine (RaySeriesScale.axis ..).trans ?_
  rw [H,D,dist_comm (p i)]
  exact le_add_of_nonneg_right (by positivity)

theorem shrink (h : Small β) {v w : ℝ} (a : |v| ≤ 1) (b : |w| ≤ 2) :
    |v + β*w| ≤ 2 := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg h.1]
  linarith only [a,mul_le_mul h.2 b (abs_nonneg _) (by norm_num)]

variable [NeZero n]

theorem radial_le (pos : 0 < height p f x) (i : Fin n) :
    |radial p f i x| ≤ 1 := by
  obtain ⟨lo,hi⟩ := RayShiftRadial.range (d0 p f) pos i
  rw [radial,abs_of_nonneg lo]
  exact hi

theorem factor_le (pos : 0 < height p f x) (sm : Small β) (i : Fin n) :
    1 < factor p f β i x ∧ factor p f β i x ≤ 10/9 := by
  have hi := shrink sm (radial_le pos i) (shrink sm (axis_le pos i 0)
    (shrink sm (axis_le pos i 1) ((axis_le pos i 2).trans (by norm_num))))
  have b := mul_le_mul ((abs_of_nonneg sm.1).trans_le sm.2) hi (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at b
  rw [factor]
  constructor <;> linarith only [(abs_le.mp b).1,(abs_le.mp b).2]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftFrame
