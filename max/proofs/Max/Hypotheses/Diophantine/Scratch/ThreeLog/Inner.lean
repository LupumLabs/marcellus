import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneBound
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Powered

/-! # The primitive pair inside a short relation

For a primitive triple orthogonal to a relation with nonzero last coordinate,
the gcd of the first two components divides that coordinate. Dividing both
by this positive gcd expresses the new two-base product as a nonzero signed
power of the old product. Either component of the pair may vanish.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Inner

open Pullback OneGrid OneProject
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

structure Split (a c : Triple) (g : ℕ) (b : Pair) (d : ℤ) : Prop where
  pos : 0 < g
  first : c 0 = g * b.1
  second : c 1 = g * b.2
  pivot : a 2 = g * d
  ne : d ≠ 0
  coprime : IsCoprime b.1 b.2

variable {a c γ : Triple} {g : ℕ} {b : Pair} {d : ℤ}

theorem extract (hc : IsPrimitive3 c) (ha : a 2 ≠ 0) (ort : Orthogonal a c) :
    ∃ g b d, Split a c g b d := by
  let g := Nat.gcd (c 0).natAbs (c 1).natAbs
  have hg : 0 < g := by
    by_contra! h
    have z := Nat.eq_zero_of_le_zero h
    simp only [g, Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero] at z
    have e : c 2 = 0 := by
      simpa [Orthogonal, z.1, z.2, ha] using ort
    simp [IsPrimitive3, z.1, z.2, e] at hc
  have cop : IsCoprime (g : ℤ) (c 2) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast, Nat.gcd_assoc]
    exact hc
  obtain ⟨x, hx⟩ : (g : ℤ) ∣ c 0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)
  obtain ⟨y, hy⟩ : (g : ℤ) ∣ c 1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  have dvd : (g : ℤ) ∣ a 2 * c 2 := by
    refine ⟨-(a 0 * x + a 1 * y), ?_⟩
    rw [Orthogonal, hx, hy] at ort
    linear_combination ort
  obtain ⟨d, hd⟩ := cop.dvd_of_dvd_mul_right dvd
  refine ⟨g, (x, y), d, hg, hx, hy, hd, ?_, ?_⟩
  · exact fun h => ha (by rw [hd, h, mul_zero])
  have e : g = Nat.gcd (c 0).natAbs (c 1).natAbs := rfl
  rw [hx, hy, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left] at e
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
  exact Nat.eq_of_mul_eq_mul_left hg (e.symm.trans (Nat.mul_one _).symm)

theorem size (h : Split a c g b d) : OneGrid.norm b ≤ vecInfNorm c := by
  have e := Schedule.size (le_refl (vecInfNorm c))
  have x := e 0
  have y := e 1
  rw [h.first, Int.natAbs_mul, Int.natAbs_natCast] at x
  rw [h.second, Int.natAbs_mul, Int.natAbs_natCast] at y
  exact max_le ((Nat.le_mul_of_pos_left _ h.pos).trans x)
    ((Nat.le_mul_of_pos_left _ h.pos).trans y)

def base (γ a : Triple) (i : Fin 3) : ℚ := (γ i : ℚ) ^ a 2 * (γ 2 : ℚ) ^ (-a i)

theorem formula (h : Split a c g b d) (ort : Orthogonal a c) (hg : γ 2 ≠ 0) :
    form b (base γ a 0) (base γ a 1) = Form.value γ c ^ d := by
  have x : a 2 * b.1 = c 0 * d := by rw [h.pivot, h.first]; ring
  have y : a 2 * b.2 = c 1 * d := by rw [h.pivot, h.second]; ring
  have z : -a 0 * b.1 + -a 1 * b.2 = c 2 * d := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr h.pos.ne')
    rw [Orthogonal, h.first, h.second, h.pivot] at ort
    linear_combination -ort
  simp only [form, base, Form.value, mul_zpow, ← zpow_mul, x, y]
  rw [mul_mul_mul_comm, ← zpow_add₀ (Int.cast_ne_zero.mpr hg), z]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Inner
