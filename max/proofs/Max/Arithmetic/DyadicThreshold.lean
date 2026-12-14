import Max.Arithmetic.DyadicTransport

/-! Project a natural grid without dividing or imposing a sign on its first coordinate. -/

namespace Max.Arithmetic.DyadicThreshold

open InterpolationJetRank DyadicNormalization DyadicTransport

set_option autoImplicit false

variable {n K L : ℕ}

/-- Complete polynomial rows evaluated on the original powers and signed projection. -/
def grid (A B C r k : ℕ) (rows : Fin n → Row K L) (i j z : Fin n → ℕ) : ℤ :=
  (Matrix.of fun a t =>
    let x := (i t : ℤ) - r * (z t : ℤ)
    let y := (j t : ℤ) + k * (z t : ℤ)
    let Y := (A : ℤ) ^ i t * (B : ℤ) ^ j t * (C : ℤ) ^ z t
    x ^ (rows a).2.1.val * y ^ (rows a).1.val * Y ^ (rows a).2.2.val).det

-- The exponent 2^T - 1 represents inversion at precision T for every principal base.
private lemma inverse {A : ℕ} (ha : A ≡ 1 [MOD 8]) (T r : ℕ) :
    (A ^ r) ^ (2 ^ T - 1 : ℕ) * A ^ r ≡ 1 [MOD 2 ^ T] := by
  rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ 2 ^ T from Nat.one_le_pow' _ _), pow_right_comm]
  simpa using (pow_period ha T).pow r

/-- Clear the pivot once at the target precision. The same perturbation works
for every column, even when the projected x coordinate is negative. -/
theorem grid_dvd {V T A B C r k : ℕ} (ht : V ≤ T)
    (hA : A ≡ 1 [MOD 8]) (hB : B ≡ 1 [MOD 8])
    (hc : A ^ r * C ≡ B ^ k [MOD 2 ^ V]) (rows : Fin n → Row K L)
    (bound : ∀ U, U ≡ 1 [MOD 2 ^ V] → ∀ x y z : Fin n → ℕ,
      (2 : ℤ) ^ T ∣ (Matrix.of fun a t => entry A B U (x t) (y t) (z t) (rows a)).det)
    (i j z : Fin n → ℕ) : (2 : ℤ) ^ T ∣ grid A B C r k rows i j z := by
  let q := 2 ^ T - 1
  let U := (B ^ k) ^ q * (A ^ r * C)
  have hU : U ≡ 1 [MOD 2 ^ V] :=
    (hc.mul_left _).trans ((inverse hB T k).of_dvd (pow_dvd_pow 2 ht))
  have hbase : A ^ (q * r) * B ^ k * U ≡ C [MOD 2 ^ T] := by
    calc
      _ = ((A ^ r) ^ q * A ^ r) * ((B ^ k) ^ q * B ^ k) * C := by
        unfold U
        rw [mul_comm q r, pow_mul]
        ring
      _ ≡ 1 * 1 * C [MOD 2 ^ T] := ((inverse hA T r).mul (inverse hB T k)).mul_right _
      _ = C := by simp
  let x := fun t => i t + q * r * z t
  let y := fun t => j t + k * z t
  have ord (t) : A ^ x t * B ^ y t * U ^ z t ≡ A ^ i t * B ^ j t * C ^ z t [MOD 2 ^ T] := by
    calc
      _ = A ^ i t * B ^ j t * (A ^ (q * r) * B ^ k * U) ^ z t := by
        simp only [x, y, pow_add, pow_mul, mul_pow]
        ring
      _ ≡ _ [MOD 2 ^ T] := (hbase.pow _).mul_left _
  have hx (t) : (x t : ZMod (2 ^ T)) = i t - (r : ZMod (2 ^ T)) * z t := by
    have hq : (q : ZMod (2 ^ T)) = -1 := by
      rw [show q = 2 ^ T - 1 from rfl, Nat.cast_sub (show 1 ≤ (2 : ℕ) ^ T from Nat.one_le_pow' _ _), ZMod.natCast_self]
      simp
    simp [x, hq, sub_eq_add_neg]
  have hd := bound U hU x y z
  unfold grid
  rw [dvd_iff] at hd ⊢
  convert hd using 2
  ext a t
  have ho := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ord t)
  push_cast at ho
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, entry,
    map_mul, map_pow, map_natCast, map_sub, map_add, ho, hx]
  simp only [y, Nat.cast_add, Nat.cast_mul]

end Max.Arithmetic.DyadicThreshold
