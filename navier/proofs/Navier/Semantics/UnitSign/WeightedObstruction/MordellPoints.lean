import Navier.Semantics.UnitSign.WeightedObstruction.MordellDescent
import Navier.Semantics.UnitSign.WeightedObstruction.Curve

/-! The rational points of `Y^2 = X^3 + 1`.

A rational point is `x = a / d^2`, `y = b / d^3` with `d > 0` and `a`, `d` coprime
(`nat_sq_eq_cube`: the denominators satisfy `den y ^ 2 = den x ^ 3`), so `b^2 = a^3 + d^6`. Then
`(a + d^2)(a^2 - a d^2 + d^4) = b^2` with the second factor positive and the gcd dividing `3`
(`int_points`): either `a + d^2 = 0`, or `a + d^2 = l^2` and `a^2 - a d^2 + d^4 = quarticF l d`
is a square, or `a + d^2 = 3 l^2` and `quarticF d l` is a square. `quartic_descent` leaves
`(a, d) = (-1, 1), (0, 1), (2, 1)`. No Mordell-Weil theorem, height or L-function is used. -/

namespace Navier.Semantics.UnitSign

set_option autoImplicit false

namespace WeightedObstruction

/-- `s^2 = q^3` in `ℕ` forces `q = k^2`, `s = k^3`. -/
theorem nat_sq_eq_cube {q s : ℕ} (h : s ^ 2 = q ^ 3) : ∃ k : ℕ, q = k ^ 2 ∧ s = k ^ 3 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨0, rfl, ?_⟩
    simpa using h
  have hdvd : q ∣ s := by
    have : q ^ 2 ∣ s ^ 2 := ⟨q, by rw [h]; ring⟩
    exact (Nat.pow_dvd_pow_iff two_ne_zero).mp this
  obtain ⟨k, rfl⟩ := hdvd
  have hk : k ^ 2 = q := by
    have : q ^ 2 * k ^ 2 = q ^ 2 * q := by rw [← mul_pow, h]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  exact ⟨k, hk.symm, by rw [← hk]; ring⟩

/-- Integer form: `b^2 = a^3 + d^6` with `d > 0` and `a`, `d` coprime has
`d = 1` and `a ∈ {-1, 0, 2}`. -/
theorem int_points {a b d : ℤ} (hd : 0 < d) (had : IsCoprime a d) (h : b ^ 2 = a ^ 3 + d ^ 6) :
    d = 1 ∧ (a = -1 ∨ a = 0 ∨ a = 2) := by
  set L := a + d ^ 2 with hL
  set Q := a ^ 2 - a * d ^ 2 + d ^ 4 with hQ
  have hLQ : L * Q = b ^ 2 := by rw [hL, hQ, h]; ring
  have hd4 : 0 < d ^ 4 := by positivity
  have hQ0 : 0 < Q := by rw [hQ]; nlinarith [sq_nonneg (2 * a - d ^ 2)]
  have hL0 : 0 ≤ L := by
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg b]
  have hLd : IsCoprime L d := by
    rw [hL, show d ^ 2 = d * d by ring]
    exact had.add_mul_left_left d
  have hd1 : ∀ e : ℤ, e ^ 2 = 1 → 0 < e → e = 1 := by
    intro e he hpos
    nlinarith
  rcases hL0.eq_or_lt with hL00 | hLpos
  · -- `a = -d^2`
    have ha : a = -d ^ 2 := by linarith
    have hu : IsUnit d := had.isUnit_of_dvd' (by rw [ha]; exact ⟨-d, by ring⟩) dvd_rfl
    rcases Int.isUnit_iff.mp hu with h1 | h1
    · refine ⟨h1, Or.inl ?_⟩
      rw [ha, h1]
      norm_num
    · omega
  -- a common prime of `L` and `Q` is `3`
  have hcommon : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ L → (p : ℤ) ∣ Q → p = 3 := by
    intro p hp hpL hpQ
    by_contra h3
    have h1 : (p : ℤ) ∣ ((3 : ℕ) : ℤ) * (a * d ^ 2) := by
      rw [show ((3 : ℕ) : ℤ) * (a * d ^ 2) = L * L - Q by rw [hL, hQ]; push_cast; ring]
      exact dvd_sub (dvd_mul_of_dvd_left hpL L) hpQ
    have h2 := int_prime_dvd_of_dvd_mul hp (not_dvd_prime_of_ne hp Nat.prime_three h3) h1
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with hpa | hpd2
    · have hpd : (p : ℤ) ∣ d := by
        have : (p : ℤ) ∣ d ^ 2 := by
          rw [show d ^ 2 = L - a by rw [hL]; ring]
          exact dvd_sub hpL hpa
        exact int_prime_dvd_of_dvd_pow hp this
      exact not_dvd_both hp had hpa hpd
    · exact not_dvd_both hp hLd hpL (int_prime_dvd_of_dvd_pow hp hpd2)
  by_cases h3L : (3 : ℤ) ∣ L
  · -- `L = 3 l^2`, `Q = 3 q^2`
    obtain ⟨L', hL'⟩ := h3L
    have hQ3 : Q = 3 * (3 * L' ^ 2 - a * d ^ 2) := by
      rw [hQ]
      have : a = 3 * L' - d ^ 2 := by rw [← hL']; ring
      rw [this]
      ring
    set Q' := 3 * L' ^ 2 - a * d ^ 2 with hQ'
    have hL'0 : 0 < L' := by linarith
    have hQ'0 : 0 < Q' := by linarith
    have hcop : Nat.Coprime L'.natAbs Q'.natAbs := coprime_natAbs_of_primes fun p hp h1 h2 => by
      have hp3 : p = 3 := hcommon p hp (by rw [hL']; exact dvd_mul_of_dvd_right h1 3)
        (by rw [hQ3]; exact dvd_mul_of_dvd_right h2 3)
      subst hp3
      have h4 : ((3 : ℕ) : ℤ) ∣ a * d ^ 2 := by
        rw [show a * d ^ 2 = 3 * L' ^ 2 - Q' by rw [hQ']; ring]
        exact dvd_sub (dvd_mul_of_dvd_left (by norm_num) _) h2
      rcases (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_or_dvd h4 with h5 | h5
      · have h6 : ((3 : ℕ) : ℤ) ∣ d := by
          refine int_prime_dvd_of_dvd_pow Nat.prime_three (k := 2) ?_
          rw [show d ^ 2 = L - a by rw [hL]; ring, hL']
          exact dvd_sub (dvd_mul_of_dvd_left (by norm_num) _) h5
        exact not_dvd_both Nat.prime_three had h5 h6
      · exact not_dvd_both Nat.prime_three hLd (by rw [hL']; exact dvd_mul_right _ _)
          (int_prime_dvd_of_dvd_pow Nat.prime_three h5)
    have hb3 : (3 : ℤ) ∣ b := by
      refine int_prime_dvd_of_dvd_pow (p := 3) Nat.prime_three (k := 2) ⟨3 * (L' * Q'), ?_⟩
      push_cast
      rw [← hLQ, hL', hQ3]
      ring
    obtain ⟨b', hb'⟩ := hb3
    have hprod : L' * Q' = b' ^ 2 := by
      have : 9 * (L' * Q') = 9 * b' ^ 2 := by
        have := hLQ
        rw [hL', hQ3, hb'] at this
        linarith
      linarith
    have hgcd : Int.gcd L' Q' = 1 := hcop
    obtain ⟨l, hl⟩ := Int.sq_of_gcd_eq_one hgcd hprod
    obtain ⟨q, hq⟩ := Int.sq_of_gcd_eq_one (Int.gcd_comm L' Q' ▸ hgcd)
      ((mul_comm Q' L').trans hprod)
    have hl' : L' = l ^ 2 := by
      rcases hl with h | h
      · exact h
      · nlinarith [sq_nonneg l]
    have hq' : Q' = q ^ 2 := by
      rcases hq with h | h
      · exact h
      · nlinarith [sq_nonneg q]
    have ha : a = 3 * l ^ 2 - d ^ 2 := by rw [← hl']; linarith
    have hF : q ^ 2 = quarticF d l := by
      rw [← hq', hQ', quarticF, ha, hl'.symm.symm, ← hl']
      rw [hl']
      ring
    have hl0 : l ≠ 0 := by
      intro h0
      rw [h0] at hl'
      linarith
    have hdl : IsCoprime d l := by
      have h1 : IsCoprime (3 * (l * l)) d := by
        rw [show 3 * (l * l) = L by rw [hL', hl']; ring]
        exact hLd
      exact (h1.of_mul_left_right.of_mul_left_left).symm
    obtain ⟨hd2, hl2⟩ := quartic_descent l.natAbs d l q rfl hdl hl0 hF
    have hd1' := hd1 d hd2 hd
    refine ⟨hd1', Or.inr (Or.inr ?_)⟩
    rw [ha, hl2, hd1']
    norm_num
  · -- `L = l^2`, `Q = q^2`
    have hcop : Nat.Coprime L.natAbs Q.natAbs := coprime_natAbs_of_primes fun p hp h1 h2 => by
      have hp3 : p = 3 := hcommon p hp h1 h2
      subst hp3
      exact h3L (by exact_mod_cast h1)
    have hgcd : Int.gcd L Q = 1 := hcop
    obtain ⟨l, hl⟩ := Int.sq_of_gcd_eq_one hgcd hLQ
    obtain ⟨q, hq⟩ := Int.sq_of_gcd_eq_one (Int.gcd_comm L Q ▸ hgcd) ((mul_comm Q L).trans hLQ)
    have hl' : L = l ^ 2 := by
      rcases hl with h | h
      · exact h
      · nlinarith [sq_nonneg l]
    have hq' : Q = q ^ 2 := by
      rcases hq with h | h
      · exact h
      · nlinarith [sq_nonneg q]
    have ha : a = l ^ 2 - d ^ 2 := by rw [← hl']; ring
    have hF : q ^ 2 = quarticF l d := by
      rw [← hq', hQ, quarticF, ha]
      ring
    have hld : IsCoprime l d := by
      have h1 : IsCoprime (l * l) d := by
        rw [show l * l = L by rw [hl']; ring]
        exact hLd
      exact h1.of_mul_left_left
    obtain ⟨hl2, hd2⟩ := quartic_descent d.natAbs l d q rfl hld hd.ne' hF
    have hd1' := hd1 d hd2 hd
    refine ⟨hd1', Or.inr (Or.inl ?_)⟩
    rw [ha, hl2, hd1']
    norm_num

/-- O4b. The rational points of `Y^2 = X^3 + 1` are `(-1, 0)`, `(0, ±1)`, `(2, ±3)`. -/
theorem mordellPoints : MordellPoints := by
  intro x y h
  have hq0 := x.den_pos
  have hs0 := y.den_pos
  set p := x.num with hp
  set r := y.num with hr
  have hqQ : (x.den : ℚ) ≠ 0 := by positivity
  have hsQ : (y.den : ℚ) ≠ 0 := by positivity
  have keyQ :
      (r : ℚ) ^ 2 * (x.den : ℚ) ^ 3 = (y.den : ℚ) ^ 2 * ((p : ℚ) ^ 3 + (x.den : ℚ) ^ 3) := by
    have h' := h
    rw [← Rat.num_div_den x, ← Rat.num_div_den y] at h'
    field_simp at h'
    linear_combination h'
  have key : r ^ 2 * (x.den : ℤ) ^ 3 = (y.den : ℤ) ^ 2 * (p ^ 3 + (x.den : ℤ) ^ 3) := by
    exact_mod_cast keyQ
  set q : ℤ := (x.den : ℤ) with hqdef
  set s : ℤ := (y.den : ℤ) with hsdef
  have hpq : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr (by
    simpa [Int.gcd, hqdef] using x.reduced)
  have hrs : IsCoprime r s := Int.isCoprime_iff_gcd_eq_one.mpr (by
    simpa [Int.gcd, hsdef] using y.reduced)
  have h1 : s ^ 2 ∣ q ^ 3 := by
    have hc : IsCoprime (s ^ 2) (r ^ 2) := hrs.symm.pow
    exact hc.dvd_of_dvd_mul_left ⟨p ^ 3 + q ^ 3, by linarith [key]⟩
  have h2 : q ^ 3 ∣ s ^ 2 := by
    have hc : IsCoprime (q ^ 3) (p ^ 3 + q ^ 3 * 1) := hpq.symm.pow.add_mul_left_right 1
    rw [mul_one] at hc
    exact hc.dvd_of_dvd_mul_right ⟨r ^ 2, by linarith [key]⟩
  have hsq : s ^ 2 = q ^ 3 := Int.dvd_antisymm (by positivity) (by positivity) h1 h2
  have hsqN : y.den ^ 2 = x.den ^ 3 := by
    have h' : (y.den : ℤ) ^ 2 = (x.den : ℤ) ^ 3 := by rw [← hsdef, ← hqdef]; exact hsq
    exact_mod_cast h'
  obtain ⟨k, hk2, hk3⟩ := nat_sq_eq_cube hsqN
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hk2
      omega
    · exact h0
  have hqk : q = (k : ℤ) ^ 2 := by rw [hqdef, hk2]; push_cast; ring
  have hsk : s = (k : ℤ) ^ 3 := by rw [hsdef, hk3]; push_cast; ring
  have hrk : r ^ 2 = p ^ 3 + (k : ℤ) ^ 6 := by
    rw [hqk, hsk] at key
    have hk6 : (k : ℤ) ^ 6 ≠ 0 := by positivity
    apply mul_right_cancel₀ hk6
    linear_combination key
  have hpk : IsCoprime p (k : ℤ) := by
    rw [hqk, sq] at hpq
    exact hpq.of_mul_right_left
  obtain ⟨hk1, hp3⟩ := int_points (by exact_mod_cast hk0) hpk hrk
  have hden1 : x.den = 1 := by
    have h' : (x.den : ℤ) = 1 := by rw [← hqdef, hqk, hk1]; norm_num
    exact_mod_cast h'
  have hx : x = (p : ℚ) := by
    rw [← Rat.num_div_den x, ← hp, hden1]
    simp
  rcases hp3 with h3 | h3 | h3
  · have hx' : x = -1 := by rw [hx, h3]; norm_num
    rw [hx'] at h
    have hy : y ^ 2 = 0 := by rw [h]; norm_num
    exact Or.inl ⟨hx', pow_eq_zero_iff two_ne_zero |>.mp hy⟩
  · have hx' : x = 0 := by rw [hx, h3]; norm_num
    rw [hx'] at h
    exact Or.inr (Or.inl ⟨hx', sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h]; norm_num)⟩)
  · have hx' : x = 2 := by rw [hx, h3]; norm_num
    rw [hx'] at h
    exact Or.inr (Or.inr ⟨hx', sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h]; norm_num)⟩)

end WeightedObstruction

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.WeightedObstruction.mordellPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedObstruction.mordellPoints

/-- info: 'Navier.Semantics.UnitSign.WeightedObstruction.int_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedObstruction.int_points
