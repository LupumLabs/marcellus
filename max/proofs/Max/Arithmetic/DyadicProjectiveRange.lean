import Max.Arithmetic.DyadicLinearCoset

/-!. Projective coordinates are invertible at every finite precision.
The first four abscissas already bound the possible linearization depth. -/

namespace Max.Arithmetic.DyadicProjective

open DyadicExchange

set_option autoImplicit false

variable {g d a b c : ℤ} {s R : ℕ}

private theorem solve (hd : Odd d) (q : ℤ) (k : ℕ) : ∃ z : ℕ, q ≡ d * z [ZMOD 2 ^ k] := by
  apply (DyadicLinearCoset.lift_bits (V := 0) (fun z => d * z) _ k q).mpr
  · simp [Int.ModEq]
  · intro z t
    refine ⟨d, hd, ?_⟩
    push_cast
    ring

theorem forward (hb : Even b) (x k : ℕ) (a : ℤ) :
    ∃ t : ℕ, (1 + b * x) * t ≡ a * x [ZMOD 2 ^ k] := by
  obtain ⟨t, ht⟩ := solve (odd_one.add_even (hb.mul_right (x : ℤ))) (a * x) k
  exact ⟨t, ht.symm⟩

theorem backward (ha : Odd a) (hb : Even b) (t k : ℕ) :
    ∃ x : ℕ, (1 + b * x) * t ≡ a * x [ZMOD 2 ^ k] := by
  obtain ⟨x, hx⟩ := solve (ha.sub_even (hb.mul_right (t : ℤ))) t k
  refine ⟨x, ?_⟩
  rw [Int.modEq_iff_dvd] at hx ⊢
  convert hx using 1
  ring

/-- A fractional linear fit to the normalized exponential at 0,1,2,3
forces R < 2s, even allowing an arbitrary numerator and odd denominator
constant. This obstructs the coordinate change, not slope dominance. -/
theorem four_points (hg : depth (g - 1) = s) (hs : 1 ≤ s) (hd : Odd d)
    (fit : ∀ x : Fin 4, (d + b * x.val) * (g ^ x.val - 1) ≡
      (g - 1) * (a * x.val + c) [ZMOD 2 ^ (s + R)]) :
    R < 2 * s := by
  let r := g - 1
  have he : Even r := by
    rw [even_iff_two_dvd]
    have hh : (2 : ℤ) ^ s ∣ r := pow_dvd_iff_le_emultiplicity.mpr
      (by rw [← depth_eq]; exact hg.ge)
    exact dvd_trans (dvd_pow_self _ (by omega : s ≠ 0)) hh
  obtain ⟨u, hu⟩ := he
  let D := (2 : ℤ) ^ (s + R)
  let f := fun x : ℕ => r * (a * x + c) - (d + b * x) * (g ^ x - 1)
  have mk (x : ℕ) (hx : x < 4) : D ∣ f x := Int.modEq_iff_dvd.mp (fit ⟨x, hx⟩)
  have h₂ := dvd_add (dvd_sub (mk 2 (by decide))
    (dvd_mul_of_dvd_right (mk 1 (by decide)) 2)) (mk 0 (by decide))
  have h₃ := dvd_add (dvd_sub (mk 3 (by decide))
    (dvd_mul_of_dvd_right (mk 1 (by decide)) 3)) (dvd_mul_of_dvd_right (mk 0 (by decide)) 2)
  have obstruction : (2 : ℤ) ^ (s + R + 1) ∣ d * r ^ 3 := by
    rw [pow_succ]
    have combo := dvd_sub h₃ (dvd_mul_of_dvd_right h₂ (3 * (1 + u)))
    have eq : 2 * (f 3 - 3 * f 1 + 2 * f 0 - 3 * (1 + u) * (f 2 - 2 * f 1 + f 0)) =
        d * r ^ 3 := by
      have eg : g = 1 + 2 * u := by unfold r at hu; omega
      simp only [f, r, eg, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
      ring
    rw [← eq, mul_comm _ 2]
    exact mul_dvd_mul_left _ combo
  have hd0 : emultiplicity (2 : ℤ) d = 0 := by
    rw [emultiplicity_eq_zero, ← even_iff_two_dvd, Int.not_even_iff_odd]
    exact hd
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul Int.prime_two, hd0, zero_add,
    emultiplicity_pow Int.prime_two, ← depth_eq, show depth r = s from hg,
    ← ENat.coe_mul, ENat.coe_le_coe] at obstruction
  omega

theorem depth_nine_fails (a b c d : ℤ) (hd : Odd d) :
    ¬ ∀ x : Fin 4, (d + b * x.val) * (9 ^ x.val - 1) ≡
      8 * (a * x.val + c) [ZMOD 2 ^ 9] := by
  intro h
  have bad := four_points (s := 3) (R := 6) (g := 9) (a := a) (b := b) (c := c)
    ((depth_iff _ _).mpr ⟨1, odd_one, rfl⟩) (by decide) hd h
  omega

end Max.Arithmetic.DyadicProjective
