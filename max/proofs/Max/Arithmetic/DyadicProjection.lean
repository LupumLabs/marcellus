import Max.Arithmetic.SixRowInterpolation

/-! One cleared relation controls every column, including negative projections. -/

namespace Max.Arithmetic.DyadicProjection

open scoped Padic
open PadicInterpolationDeterminant SixRowInterpolation

set_option autoImplicit false

/-- The integral determinant on the original three-dimensional grid. -/
def grid (A B C r k : ℕ) (i j z : Fin 6 → ℕ) : ℤ :=
  let x := fun t => (i t : ℤ) - r * (z t : ℤ)
  let y := fun t => (j t : ℤ) + k * (z t : ℤ)
  let Y := fun t => (A : ℤ) ^ i t * (B : ℤ) ^ j t * (C : ℤ) ^ z t
  det x y Y (x * Y) (y * Y)

private lemma cast_difference {a b n : ℕ} (h : a ≡ b [MOD 2 ^ n]) :
    (2 : ℤ_[2]) ^ n ∣ (a : ℤ_[2]) - b := by
  simpa using map_dvd (Int.castRingHom ℤ_[2]) h.symm.dvd

private lemma principal_add {s : ℕ} (hs : 0 < s) (a x y : ℤ_[2]) :
    principalPower hs a (x + y) = principalPower hs a x * principalPower hs a y := by
  simp only [principalPower, InterpolationBinomial.deformation, PowerSeries.binomialSeries_add,
    map_mul]

private lemma column {s A B C r k : ℕ} (hs : 0 < s) {a b : ℤ_[2]}
    (ha : (A : ℤ_[2]) = 1 + 2 ^ s * a) (hb : (B : ℤ_[2]) = 1 + 2 ^ s * b)
    (h : A ^ r * C ≡ B ^ k [MOD 2 ^ (3 * s - 1)]) (i j z : ℕ) :
    (2 : ℤ_[2]) ^ (3 * s - 1) ∣ (A : ℤ_[2]) ^ i * (B : ℤ_[2]) ^ j * (C : ℤ_[2]) ^ z -
      principalPower hs a (i - (r : ℤ_[2]) * z) * principalPower hs b (j + (k : ℤ_[2]) * z) := by
  let x := (i : ℤ_[2]) - (r : ℤ_[2]) * z
  have hx : principalPower hs a x * ((A : ℤ_[2]) ^ r) ^ z = (A : ℤ_[2]) ^ i := by
    have hpow (n : ℕ) : principalPower hs a n = (A : ℤ_[2]) ^ n := by
      rw [principalPower_natCast, ha]
      norm_num
    rw [← pow_mul, ← hpow, ← principal_add, Nat.cast_mul,
      show x + r * (z : ℤ_[2]) = i from sub_add_cancel _ _, hpow]
  have hy : principalPower hs b (j + (k : ℤ_[2]) * z) = (B : ℤ_[2]) ^ j * ((B : ℤ_[2]) ^ k) ^ z := by
    rw [← Nat.cast_mul, ← Nat.cast_add, principalPower_natCast, hb, pow_add, pow_mul]
    norm_num
  have hd := cast_difference (h.pow z)
  simp only [Nat.cast_pow, Nat.cast_mul, mul_pow] at hd
  rw [hy, ← hx]
  convert dvd_mul_of_dvd_right hd (principalPower hs a x * (B : ℤ_[2]) ^ j) using 1
  dsimp [x]
  ring

private lemma reflect_depth {n : ℕ} (d : ℤ) (h : (2 : ℤ_[2]) ^ n ∣ (d : ℤ_[2])) :
    (2 : ℤ) ^ n ∣ d := by
  have hm : (d : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    simpa using h
  rw [RingHom.mem_ker, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
  simpa using hm

/-- No restriction on the signs of the projected coordinates or the grid size. -/
theorem grid_dvd {s A B C r k : ℕ} (hs : 0 < s)
    (hA : A ≡ 1 [MOD 2 ^ s]) (hB : B ≡ 1 [MOD 2 ^ s])
    (h : A ^ r * C ≡ B ^ k [MOD 2 ^ (3 * s - 1)]) (i j z : Fin 6 → ℕ) :
    (2 : ℤ) ^ (5 * s) ∣ grid A B C r k i j z := by
  obtain ⟨a, ha⟩ := cast_difference hA
  obtain ⟨b, hb⟩ := cast_difference hB
  rw [Nat.cast_one, sub_eq_iff_eq_add'] at ha hb
  let x := fun t => (i t : ℤ_[2]) - r * (z t : ℤ_[2])
  let y := fun t => (j t : ℤ_[2]) + k * (z t : ℤ_[2])
  let Y := fun t => (A : ℤ_[2]) ^ i t * (B : ℤ_[2]) ^ j t * (C : ℤ_[2]) ^ z t
  have hd := dyadic_bound hs (by omega : s < 3 * s - 1) a b x y Y
    (fun t => column hs ha hb h (i t) (j t) (z t))
  rw [min_eq_left (by omega : 5 * s ≤ 3 * s - 1 + 2 * s + 1)] at hd
  apply reflect_depth
  change _ ∣ Int.castRingHom ℤ_[2] (grid A B C r k i j z)
  dsimp only [grid, det]
  rw [RingHom.map_det]
  convert hd using 2
  unfold det
  congr 1
  ext t u
  fin_cases t <;> simp [RingHom.mapMatrix_apply, x, y, Y]

end Max.Arithmetic.DyadicProjection
