import Max.Arithmetic.FourLogProjection
import Max.Arithmetic.CubeProjectionAndThreeLogSchedule

/-! Integral left inverses and the two-log descent of a four-coordinate relation. -/

namespace Max.Arithmetic.FourLogDescent

open FourLogProjection CubeProjectionAndThreeLogSchedule

set_option autoImplicit false

/-- Pass four evaluated integers. Taking a function here would let Lean
defer all four reads until each index lookup and replay the entire history. -/
@[noinline] def packed (a b c d : ℤ) : Vector4 := ![a, b, c, d]

theorem packed_eq (v : Vector4) : packed (v 0) (v 1) (v 2) (v 3) = v := by
  funext i
  fin_cases i <;> rfl

def combine (u v : Vector4) (x y : ℤ) : Vector4 := fun i => x * u i + y * v i

def dot (a u : Vector4) : ℤ :=
  (a 0 * u 0 + a 1 * u 1) + (a 2 * u 2 + a 3 * u 3)

def cost (h : Fin 4 → ℕ) (u : Vector4) : ℕ :=
  ((u 0).natAbs * h 0 + (u 1).natAbs * h 1) + ((u 2).natAbs * h 2 + (u 3).natAbs * h 3)

/-- A split injection of the integer plane. No distinguished coordinate pivot. -/
structure LeftInverse (u v a b : Vector4) : Prop where
  au : dot a u = 1
  av : dot a v = 0
  bu : dot b u = 0
  bv : dot b v = 1

variable {u v a b : Vector4}

theorem LeftInverse.coordinates (h : LeftInverse u v a b) (x y : ℤ) :
    dot a (combine u v x y) = x ∧ dot b (combine u v x y) = y := by
  have linear (r : Vector4) : dot r (combine u v x y) = x * dot r u + y * dot r v := by
    unfold dot combine
    ring
  simp [linear, h.au, h.av, h.bu, h.bv]

/-- If a nonzero multiple lies in the plane, the point already has integral
coordinates. This is saturation in the ambient lattice. -/
theorem LeftInverse.saturated (h : LeftInverse u v a b) (z : Vector4) {n x y : ℤ}
    (hn : n ≠ 0) (he : ∀ i, n * z i = combine u v x y i) :
    z = combine u v (dot a z) (dot b z) := by
  have linear (r : Vector4) : n * dot r z = dot r (combine u v x y) := by
    unfold dot
    simp only [← he]
    ring
  obtain ⟨hx, hy⟩ := h.coordinates x y
  funext i
  apply mul_left_cancel₀ hn
  calc
    _ = combine u v x y i := he i
    _ = (n * dot a z) * u i + (n * dot b z) * v i := by rw [linear, linear, hx, hy]; rfl
    _ = _ := by unfold combine; ring

/-- The dual rows recover every common divisor in the ambient relation. -/
theorem LeftInverse.primitive (h : LeftInverse u v a b) {x y : ℤ}
    (hxy : Nat.Coprime x.natAbs y.natAbs) {d : ℕ}
    (hd : ∀ i, (d : ℤ) ∣ combine u v x y i) : d = 1 := by
  have divides (r : Vector4) : (d : ℤ) ∣ dot r (combine u v x y) :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right (hd 0) _) (dvd_mul_of_dvd_right (hd 1) _))
      (dvd_add (dvd_mul_of_dvd_right (hd 2) _) (dvd_mul_of_dvd_right (hd 3) _))
  have hx := divides a
  have hy := divides b
  rw [(h.coordinates x y).1] at hx
  rw [(h.coordinates x y).2] at hy
  have hg := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hx))
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hy))
  rw [hxy.gcd_eq_one] at hg
  exact Nat.eq_one_of_dvd_one hg

/-- Rational span suffices for the covering hypothesis in the box estimate.
The two lower bounds still need their own geometric evidence. -/
def LeftInverse.fiberDirections (h : LeftInverse u v a b)
    {q μ ν : ℕ} {A : Type*} {π : Vector4 → A}
    (along : ∃ i, μ ≤ (u i).natAbs)
    (transverse : ∀ x y : ℤ, y ≠ 0 → ∃ i, ν ≤ (x * u i + y * v i).natAbs)
    (span : ∀ z, FiberDifference q π z →
      ∃ n x y : ℤ, n ≠ 0 ∧ ∀ i, n * z i = combine u v x y i) :
    FiberDirections q π μ ν where
  u := u
  w := v
  along := along
  transverse := transverse
  cover z hz := by
    obtain ⟨n, x, y, hn, he⟩ := span z hz
    exact ⟨dot a z, dot b z, congrFun (h.saturated z hn he)⟩

/-- Product of the original bases with the indicated signed exponents. -/
def monomial (g : Fin 4 → ℚ) (z : Vector4) : ℚ :=
  (g 0 ^ z 0 * g 1 ^ z 1) * (g 2 ^ z 2 * g 3 ^ z 3)

theorem power_identity {g : Fin 4 → ℚ} (hg : ∀ i, g i ≠ 0) (x y : ℤ) :
    monomial g (combine u v x y) = monomial g u ^ x * monomial g v ^ y := by
  have factor (i : Fin 4) : g i ^ combine u v x y i = (g i ^ u i) ^ x * (g i ^ v i) ^ y := by
    rw [combine, zpow_add₀ (hg i), mul_comm x, mul_comm y, zpow_mul, zpow_mul]
  simp only [monomial, factor, mul_zpow]
  ring

/-- Weighted height at any common nonnegative scale. -/
theorem height_le (S : RealLogSpec) {g : Fin 4 → ℚ} (hg : ∀ i, g i ≠ 0)
    {scale : ℝ} (hs : 0 ≤ scale) {h : Fin 4 → ℕ} (hc : ∀ i, scale * ratHeight S (g i) ≤ h i)
    (z : Vector4) : scale * ratHeight S (monomial g z) ≤ cost h z := by
  have each (i : Fin 4) : scale * ratHeight S (g i ^ z i) ≤ (z i).natAbs * (h i : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (ratHeight_zpow_le S (hg i) (z i)) hs).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc i) (by positivity)
  have pair (i j : Fin 4) : scale * ratHeight S (g i ^ z i * g j ^ z j) ≤
      (z i).natAbs * (h i : ℝ) + (z j).natAbs * (h j : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (ratHeight_mul_le S _ _) hs).trans ?_
    rw [mul_add]
    exact add_le_add (each i) (each j)
  unfold monomial cost
  push_cast
  refine (mul_le_mul_of_nonneg_left (ratHeight_mul_le S _ _) hs).trans ?_
  rw [mul_add]
  exact add_le_add (pair 0 1) (pair 2 3)

end Max.Arithmetic.FourLogDescent
