import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Exact trace and determinant enclosures for the real two-dimensional slow matrix.
Independence of the four entry intervals allows each bound to be attained within the box. -/

namespace Navier.Stokes3Analytic.LongWaveSign

open scoped Matrix

/-- A closed interval with ordered rational endpoints. -/
structure RationalInterval where
  lower : ℚ
  upper : ℚ
  ordered : lower ≤ upper

namespace RationalInterval

/-- Check the endpoint ordering when constructing an interval from external data. -/
def ofBounds? (lower upper : ℚ) : Option RationalInterval :=
  if h : lower ≤ upper then some ⟨lower, upper, h⟩ else none

def singleton (x : ℚ) : RationalInterval := ⟨x, x, le_rfl⟩

def Contains (I : RationalInterval) (x : ℝ) : Prop :=
  (I.lower : ℝ) ≤ x ∧ x ≤ (I.upper : ℝ)

theorem contains_lower (I : RationalInterval) : I.Contains I.lower :=
  ⟨le_rfl, Rat.cast_le.mpr I.ordered⟩

theorem contains_upper (I : RationalInterval) : I.Contains I.upper :=
  ⟨Rat.cast_le.mpr I.ordered, le_rfl⟩

def prodLower (I K : RationalInterval) : ℚ :=
  min (min (I.lower * K.lower) (I.lower * K.upper))
    (min (I.upper * K.lower) (I.upper * K.upper))

def prodUpper (I K : RationalInterval) : ℚ :=
  max (max (I.lower * K.lower) (I.lower * K.upper))
    (max (I.upper * K.lower) (I.upper * K.upper))

private theorem mul_bounds {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) (y : ℝ) :
    min (l * y) (u * y) ≤ x * y ∧ x * y ≤ max (l * y) (u * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_right hl hy),
      (mul_le_mul_of_nonneg_right hu hy).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_right hu hy),
      (mul_le_mul_of_nonpos_right hl hy).trans (le_max_left ..)⟩

theorem prod_bounds {I K : RationalInterval} {x y : ℝ} (hx : I.Contains x)
    (hy : K.Contains y) : (I.prodLower K : ℝ) ≤ x * y ∧ x * y ≤ (I.prodUpper K : ℝ) := by
  have h₁ := mul_bounds hx.1 hx.2 y
  have h₂ := mul_bounds hy.1 hy.2 (I.lower : ℝ)
  have h₃ := mul_bounds hy.1 hy.2 (I.upper : ℝ)
  simp only [mul_comm _ (I.lower : ℝ)] at h₂
  simp only [mul_comm _ (I.upper : ℝ)] at h₃
  simp only [prodLower, prodUpper, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  exact ⟨(le_min ((min_le_left ..).trans h₂.1) ((min_le_right ..).trans h₃.1)).trans h₁.1,
    h₁.2.trans (max_le (h₂.2.trans (le_max_left ..)) (h₃.2.trans (le_max_right ..)))⟩

theorem prodLower_attained (I K : RationalInterval) :
    ∃ x y : ℝ, I.Contains x ∧ K.Contains y ∧ x * y = (I.prodLower K : ℝ) := by
  unfold prodLower
  rcases min_choice (min (I.lower * K.lower) (I.lower * K.upper))
      (min (I.upper * K.lower) (I.upper * K.upper)) with h | h
  · rw [h]
    rcases min_choice (I.lower * K.lower) (I.lower * K.upper) with h | h
    · exact ⟨I.lower, K.lower, I.contains_lower, K.contains_lower, by rw [h, Rat.cast_mul]⟩
    · exact ⟨I.lower, K.upper, I.contains_lower, K.contains_upper, by rw [h, Rat.cast_mul]⟩
  · rw [h]
    rcases min_choice (I.upper * K.lower) (I.upper * K.upper) with h | h
    · exact ⟨I.upper, K.lower, I.contains_upper, K.contains_lower, by rw [h, Rat.cast_mul]⟩
    · exact ⟨I.upper, K.upper, I.contains_upper, K.contains_upper, by rw [h, Rat.cast_mul]⟩

theorem prodUpper_attained (I K : RationalInterval) :
    ∃ x y : ℝ, I.Contains x ∧ K.Contains y ∧ x * y = (I.prodUpper K : ℝ) := by
  unfold prodUpper
  rcases max_choice (max (I.lower * K.lower) (I.lower * K.upper))
      (max (I.upper * K.lower) (I.upper * K.upper)) with h | h
  · rw [h]
    rcases max_choice (I.lower * K.lower) (I.lower * K.upper) with h | h
    · exact ⟨I.lower, K.lower, I.contains_lower, K.contains_lower, by rw [h, Rat.cast_mul]⟩
    · exact ⟨I.lower, K.upper, I.contains_lower, K.contains_upper, by rw [h, Rat.cast_mul]⟩
  · rw [h]
    rcases max_choice (I.upper * K.lower) (I.upper * K.upper) with h | h
    · exact ⟨I.upper, K.lower, I.contains_upper, K.contains_lower, by rw [h, Rat.cast_mul]⟩
    · exact ⟨I.upper, K.upper, I.contains_upper, K.contains_upper, by rw [h, Rat.cast_mul]⟩

end RationalInterval

/-- Four independently specified entry intervals in row-major order. -/
structure EntryBox where
  a00 : RationalInterval
  a01 : RationalInterval
  a10 : RationalInterval
  a11 : RationalInterval

namespace EntryBox

def Contains (B : EntryBox) (J : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  B.a00.Contains (J 0 0) ∧ B.a01.Contains (J 0 1) ∧
    B.a10.Contains (J 1 0) ∧ B.a11.Contains (J 1 1)

def traceLower (B : EntryBox) : ℚ := B.a00.lower + B.a11.lower

def traceUpper (B : EntryBox) : ℚ := B.a00.upper + B.a11.upper

def detLower (B : EntryBox) : ℚ := B.a00.prodLower B.a11 - B.a01.prodUpper B.a10

def detUpper (B : EntryBox) : ℚ := B.a00.prodUpper B.a11 - B.a01.prodLower B.a10

theorem trace_bounds {B : EntryBox} {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : B.Contains J) :
    (B.traceLower : ℝ) ≤ J.trace ∧ J.trace ≤ (B.traceUpper : ℝ) := by
  rcases hJ with ⟨ha, _, _, hd⟩
  simp only [traceLower, traceUpper, Matrix.trace_fin_two, Rat.cast_add]
  exact ⟨add_le_add ha.1 hd.1, add_le_add ha.2 hd.2⟩

theorem det_bounds {B : EntryBox} {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : B.Contains J) :
    (B.detLower : ℝ) ≤ J.det ∧ J.det ≤ (B.detUpper : ℝ) := by
  rcases hJ with ⟨ha, hb, hc, hd⟩
  have had := RationalInterval.prod_bounds ha hd
  have hbc := RationalInterval.prod_bounds hb hc
  simp only [detLower, detUpper, Matrix.det_fin_two, Rat.cast_sub]
  exact ⟨sub_le_sub had.1 hbc.2, sub_le_sub had.2 hbc.1⟩

theorem traceLower_attained (B : EntryBox) :
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ, B.Contains J ∧ J.trace = (B.traceLower : ℝ) :=
  ⟨!![B.a00.lower, B.a01.lower; B.a10.lower, B.a11.lower],
    ⟨B.a00.contains_lower, B.a01.contains_lower, B.a10.contains_lower, B.a11.contains_lower⟩,
    by rw [Matrix.trace_fin_two_of, traceLower, Rat.cast_add]⟩

theorem traceUpper_attained (B : EntryBox) :
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ, B.Contains J ∧ J.trace = (B.traceUpper : ℝ) :=
  ⟨!![B.a00.upper, B.a01.lower; B.a10.lower, B.a11.upper],
    ⟨B.a00.contains_upper, B.a01.contains_lower, B.a10.contains_lower, B.a11.contains_upper⟩,
    by rw [Matrix.trace_fin_two_of, traceUpper, Rat.cast_add]⟩

theorem detLower_attained (B : EntryBox) :
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ, B.Contains J ∧ J.det = (B.detLower : ℝ) := by
  obtain ⟨a, d, ha, hd, had⟩ := B.a00.prodLower_attained B.a11
  obtain ⟨b, c, hb, hc, hbc⟩ := B.a01.prodUpper_attained B.a10
  exact ⟨!![a, b; c, d], ⟨ha, hb, hc, hd⟩,
    by rw [Matrix.det_fin_two_of, had, hbc, detLower, Rat.cast_sub]⟩

theorem detUpper_attained (B : EntryBox) :
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ, B.Contains J ∧ J.det = (B.detUpper : ℝ) := by
  obtain ⟨a, d, ha, hd, had⟩ := B.a00.prodUpper_attained B.a11
  obtain ⟨b, c, hb, hc, hbc⟩ := B.a01.prodLower_attained B.a10
  exact ⟨!![a, b; c, d], ⟨ha, hb, hc, hd⟩,
    by rw [Matrix.det_fin_two_of, had, hbc, detUpper, Rat.cast_sub]⟩

end EntryBox

end Navier.Stokes3Analytic.LongWaveSign
