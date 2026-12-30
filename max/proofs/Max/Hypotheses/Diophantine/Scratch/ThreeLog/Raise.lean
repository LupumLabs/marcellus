import Max.Hypotheses.Diophantine.Scratch.ThreeLog.FivePrime

/-! # A finite precision linear congruence

If q divides D, raising a congruence modulo D to the qth power gives a
congruence modulo qD. The geometric sum supplies the extra factor q.
At this precision products of terms 1 + D u add their coordinates modulo
q. These two facts turn the even-power sign identity into a linear test
on the three exponents. Primality and logarithm laws are unnecessary here.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Raise

open Equation

set_option autoImplicit false

variable {q a b e : ℕ} {x y z D u v w : ℤ}

theorem power (hd : (q : ℤ) ∣ D) (h : D ∣ x - y) :
    (q : ℤ) * D ∣ x ^ q - y ^ q := by
  rw [← geom_sum₂_mul]
  refine mul_dvd_mul ?_ h
  have e : (q : ℤ) ∣ (∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i)) -
      ∑ _i ∈ Finset.range q, y ^ (q - 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i hi => ?_
    have le := Finset.mem_range.mp hi
    have eq : y ^ (q - 1) = y ^ i * y ^ (q - 1 - i) := by
      rw [← pow_add, show i + (q - 1 - i) = q - 1 by omega]
    rw [eq, ← sub_mul]
    exact dvd_mul_of_dvd_left ((hd.trans h).trans (sub_dvd_pow_sub_pow _ _ i)) _
  have s : (q : ℤ) ∣ ∑ _i ∈ Finset.range q, y ^ (q - 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact dvd_mul_right _ _
  simpa only [sub_add_cancel] using dvd_add e s

theorem product (hd : (q : ℤ) ∣ D) (h : x ≡ 1 + D * u [ZMOD q * D])
    (g : y ≡ 1 + D * v [ZMOD q * D]) : x * y ≡ 1 + D * (u + v) [ZMOD q * D] := by
  refine (h.mul g).trans ?_
  rw [Int.modEq_iff_dvd]
  obtain ⟨r, e⟩ := hd
  refine ⟨-(r * u * v), ?_⟩
  rw [e]
  ring

theorem scale (hd : (q : ℤ) ∣ D) (h : x ≡ 1 + D * u [ZMOD q * D]) (n : ℕ) :
    x ^ n ≡ 1 + D * (u * n) [ZMOD q * D] := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ, mul_add] using product hd ih h

theorem linear (hd : (q : ℤ) ∣ D) (hn : D ≠ 0)
    (hx : x ^ q ≡ 1 + D * u [ZMOD q * D]) (hy : y ^ q ≡ 1 + D * v [ZMOD q * D])
    (hz : z ^ q ≡ 1 + D * w [ZMOD q * D]) (h : D ∣ x ^ a * y ^ b - z ^ e) :
    (q : ℤ) ∣ u * a + v * b - w * e := by
  have g := power hd h
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm a q, mul_comm b q, mul_comm e q,
    pow_mul, pow_mul, pow_mul] at g
  have first := product hd (scale hd hx a) (scale hd hy b)
  have second := scale hd hz e
  have test := Int.modEq_iff_dvd.mp (second.symm.trans ((Int.modEq_iff_dvd.mpr g).trans first))
  rw [add_sub_add_left_eq_sub, ← mul_sub, mul_comm (q : ℤ)] at test
  exact (mul_dvd_mul_iff_left hn).mp test

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Raise
