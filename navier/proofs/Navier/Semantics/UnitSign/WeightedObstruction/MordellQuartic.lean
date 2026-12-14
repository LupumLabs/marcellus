import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-! The quartics of a 2-isogeny descent for `Y^2 = X^3 + 1`, with the arithmetic lemmas and base
cases of the descent in `MordellDescent`.

`quarticF s t = s^4 - 3 s^2 t^2 + 3 t^4` and `quarticG u v = u^4 + 6 u^2 v^2 - 3 v^4` are the
quartic coverings of the 2-isogeny descent for `Y^2 = X (X^2 - 3X + 3)` (the curve shifted by
`X ↦ X - 1`) and for its 2-isogenous curve `Y^2 = X (X^2 + 6X - 3)`: `(r, z) ↦ (r^2, r z)` on the
chart `t = 1`, of degree two. Here: a coprime product `3 c^4` splits as `3 u^4 · v^4` or
`u^4 · 3 v^4` (`coprime_mul_eq_three_pow_four`); in primitive solutions `s` is odd and `3 ∤ s`
(`quarticF_odd`, `quarticF_three`), `3 ∤ u` (`quarticG_three`). Base cases:
`τ^2 = 1` forces `σ^2 = 1` (`quarticF (±1) τ = 1`, `quarticF 0 τ = 3`, and for `|σ| ≥ 2` the value
lies strictly between consecutive squares); `v^2 = 1` forces `u^2 = 1` (`quarticG (±1) v = 4`,
`quarticG 0 v = -3`, and for `|u| ≥ 2` the value lies strictly between consecutive squares);
`τ^2 = 4` with `σ` odd has no solution; and `u^2 = 1` forces `v^2 ≤ 1` (otherwise `quarticG` is
negative). -/

namespace Navier.Semantics.UnitSign

set_option autoImplicit false

namespace WeightedObstruction

/-- The quartic covering `s^4 - 3 s^2 t^2 + 3 t^4` of `Y^2 = X (X^2 - 3X + 3)`. -/
def quarticF (s t : ℤ) : ℤ := s ^ 4 - 3 * s ^ 2 * t ^ 2 + 3 * t ^ 4

/-- The quartic covering `u^4 + 6 u^2 v^2 - 3 v^4` of the isogenous curve. -/
def quarticG (u v : ℤ) : ℤ := u ^ 4 + 6 * u ^ 2 * v ^ 2 - 3 * v ^ 4

/-- No square lies strictly between `a^2` and `(a + 1)^2`. -/
theorem no_square_between {n a : ℤ} (ha : 0 ≤ a) (h1 : a ^ 2 < n ^ 2)
    (h2 : n ^ 2 < (a + 1) ^ 2) : False := by
  have h3 : |a| < |n| := sq_lt_sq.mp h1
  have h4 : |n| < |a + 1| := sq_lt_sq.mp h2
  rw [abs_of_nonneg ha] at h3
  rw [abs_of_nonneg (show (0 : ℤ) ≤ a + 1 by linarith)] at h4
  omega

/-- A coprime factorization `α β = 3 c^4` in `ℕ` is `3 u^4 · v^4` or `u^4 · 3 v^4`, `c = u v`. -/
theorem coprime_mul_eq_three_pow_four {α β c : ℕ} (h : Nat.Coprime α β)
    (hm : α * β = 3 * c ^ 4) :
    ∃ u v : ℕ, c = u * v ∧ ((α = 3 * u ^ 4 ∧ β = v ^ 4) ∨ (α = u ^ 4 ∧ β = 3 * v ^ 4)) := by
  have h3 : 3 ∣ α * β := ⟨c ^ 4, hm⟩
  have hpow {a b e : ℕ} (hab : Nat.Coprime a b) (he : a * b = e ^ 4) :
      ∃ u v : ℕ, a = u ^ 4 ∧ b = v ^ 4 ∧ e = u * v := by
    obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hab) he
    obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hab.symm)
      ((mul_comm b a).trans he)
    refine ⟨u, v, hu, hv, ?_⟩
    have : e ^ 4 = (u * v) ^ 4 := by rw [← he, hu, hv]; ring
    exact Nat.pow_left_injective (by norm_num) this
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · have hm' : a' * β = c ^ 4 := by
      have : 3 * (a' * β) = 3 * c ^ 4 := by rw [← hm]; ring
      omega
    obtain ⟨u, v, hu, hv, hc⟩ := hpow (Nat.Coprime.coprime_mul_left h) hm'
    exact ⟨u, v, hc, Or.inl ⟨by rw [hu], hv⟩⟩
  · have hm' : α * b' = c ^ 4 := by
      have : 3 * (α * b') = 3 * c ^ 4 := by rw [← hm]; ring
      omega
    obtain ⟨u, v, hu, hv, hc⟩ := hpow (Nat.Coprime.coprime_mul_left_right h) hm'
    exact ⟨u, v, hc, Or.inr ⟨hu, by rw [hv]⟩⟩

/-- A prime dividing an integer power divides the base. -/
theorem int_prime_dvd_of_dvd_pow {p : ℕ} (hp : p.Prime) {a : ℤ} {k : ℕ} (h : (p : ℤ) ∣ a ^ k) :
    (p : ℤ) ∣ a :=
  (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h

/-- A prime dividing `m * a` with `p ∤ m` (for `m` a natural) divides `a`. -/
theorem int_prime_dvd_of_dvd_mul {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) {a : ℤ}
    (h : (p : ℤ) ∣ (m : ℤ) * a) : (p : ℤ) ∣ a := by
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h1 | h1
  · exact absurd (Int.natCast_dvd_natCast.mp h1) hpm
  · exact h1

/-- A prime cannot divide both members of a coprime pair. -/
theorem not_dvd_both {p : ℕ} (hp : p.Prime) {a b : ℤ} (hab : IsCoprime a b) (ha : (p : ℤ) ∣ a)
    (hb : (p : ℤ) ∣ b) : False := by
  have := hab.isUnit_of_dvd' ha hb
  rw [Int.isUnit_iff] at this
  have h2 := hp.two_le
  omega

/-- Natural coprimality of absolute values from "every common prime is excluded". -/
theorem coprime_natAbs_of_primes {a b : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → False) :
    Nat.Coprime a.natAbs b.natAbs :=
  Nat.coprime_of_dvd fun k hk ha hb =>
    h k hk (Int.ofNat_dvd_left.mpr ha) (Int.ofNat_dvd_left.mpr hb)

theorem isCoprime_of_natAbs {a b : ℤ} (h : Nat.Coprime a.natAbs b.natAbs) : IsCoprime a b :=
  Int.isCoprime_iff_gcd_eq_one.mpr h

theorem isCoprime_natCast {u v : ℕ} (h : Nat.Coprime u v) : IsCoprime (u : ℤ) (v : ℤ) :=
  Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using h)

/-- In a primitive solution of `n^2 = quarticF s t`, `s` is odd. -/
theorem quarticF_odd {s t n : ℤ} (hst : IsCoprime s t) (hn : n ^ 2 = quarticF s t) : Odd s := by
  by_contra hs
  rw [Int.not_odd_iff_even] at hs
  have ht : Odd t := by
    by_contra ht
    rw [Int.not_odd_iff_even] at ht
    exact not_dvd_both Nat.prime_two hst (even_iff_two_dvd.mp hs) (even_iff_two_dvd.mp ht)
  obtain ⟨k, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := ht
  have h4 := congrArg (Int.cast : ℤ → ZMod 4) hn
  simp only [quarticF] at h4
  push_cast at h4
  generalize (k : ZMod 4) = K at h4
  generalize (j : ZMod 4) = J at h4
  generalize (n : ZMod 4) = N at h4
  revert K J N
  decide

/-- In a primitive solution of `n^2 = quarticF s t`, `3 ∤ s`. -/
theorem quarticF_three {s t n : ℤ} (hst : IsCoprime s t) (hn : n ^ 2 = quarticF s t) :
    ¬ (3 : ℤ) ∣ s := by
  rintro ⟨k, rfl⟩
  have h3n : (3 : ℤ) ∣ n := by
    refine int_prime_dvd_of_dvd_pow (p := 3) Nat.prime_three (k := 2)
      ⟨27 * k ^ 4 - 9 * k ^ 2 * t ^ 2 + t ^ 4, ?_⟩
    rw [hn, quarticF]
    ring
  obtain ⟨m, rfl⟩ := h3n
  have h3t : (3 : ℤ) ∣ t := by
    refine int_prime_dvd_of_dvd_pow (p := 3) Nat.prime_three (k := 4)
      ⟨m ^ 2 - 9 * k ^ 4 + 3 * k ^ 2 * t ^ 2, ?_⟩
    have : (3 * m) ^ 2 = (3 * k) ^ 4 - 3 * (3 * k) ^ 2 * t ^ 2 + 3 * t ^ 4 := hn
    have h' : 3 * t ^ 4 = 3 * (3 * (m ^ 2 - 9 * k ^ 4 + 3 * k ^ 2 * t ^ 2)) := by
      linear_combination -this
    push_cast
    exact mul_left_cancel₀ (by norm_num) h'
  exact not_dvd_both Nat.prime_three hst ⟨k, rfl⟩ h3t

/-- In a primitive solution of `w^2 = quarticG u v`, `3 ∤ u`. -/
theorem quarticG_three {u v w : ℤ} (huv : IsCoprime u v) (hw : w ^ 2 = quarticG u v) :
    ¬ (3 : ℤ) ∣ u := by
  rintro ⟨k, rfl⟩
  have h3w : (3 : ℤ) ∣ w := by
    refine int_prime_dvd_of_dvd_pow (p := 3) Nat.prime_three (k := 2)
      ⟨27 * k ^ 4 + 18 * k ^ 2 * v ^ 2 - v ^ 4, ?_⟩
    rw [hw, quarticG]
    ring
  obtain ⟨m, rfl⟩ := h3w
  have h3v : (3 : ℤ) ∣ v := by
    refine int_prime_dvd_of_dvd_pow (p := 3) Nat.prime_three (k := 4)
      ⟨9 * k ^ 4 + 6 * k ^ 2 * v ^ 2 - m ^ 2, ?_⟩
    have : (3 * m) ^ 2 = (3 * k) ^ 4 + 6 * (3 * k) ^ 2 * v ^ 2 - 3 * v ^ 4 := hw
    have h' : 3 * v ^ 4 = 3 * (3 * (9 * k ^ 4 + 6 * k ^ 2 * v ^ 2 - m ^ 2)) := by
      linear_combination this
    push_cast
    exact mul_left_cancel₀ (by norm_num) h'
  exact not_dvd_both Nat.prime_three huv ⟨k, rfl⟩ h3v

/-- Base case `τ^2 = 1`: `σ^4 - 3 σ^2 + 3` is a square only for `σ^2 = 1`. -/
theorem quarticF_base_one {σ τ n : ℤ} (hτ : τ ^ 2 = 1) (hn : n ^ 2 = quarticF σ τ) :
    σ ^ 2 = 1 := by
  have hF : n ^ 2 = (σ ^ 2) ^ 2 - 3 * σ ^ 2 + 3 := by
    rw [hn, quarticF, show τ ^ 4 = (τ ^ 2) ^ 2 by ring, hτ]
    ring
  have hx : 0 ≤ σ ^ 2 := sq_nonneg σ
  rcases (by omega : σ ^ 2 = 0 ∨ σ ^ 2 = 1 ∨ σ ^ 2 = 2 ∨ 3 ≤ σ ^ 2) with h | h | h | h
  · rw [h] at hF
    exact (no_square_between (a := 1) (n := n) (by norm_num) (by nlinarith)
      (by nlinarith)).elim
  · exact h
  · exfalso
    rcases le_or_gt |σ| 1 with h1 | h1
    · have : σ ^ 2 ≤ 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
      omega
    · have : 4 ≤ σ ^ 2 := by nlinarith [sq_abs σ, abs_nonneg σ]
      omega
  · exact (no_square_between (a := σ ^ 2 - 2) (n := n) (by omega) (by nlinarith)
      (by nlinarith)).elim

/-- Base case for `quarticG` with `v^2 = 1`: `u^4 + 6 u^2 - 3` is a square only for `u^2 = 1`. -/
theorem quarticG_base_one {u v w : ℤ} (hv : v ^ 2 = 1) (hw : w ^ 2 = quarticG u v) :
    u ^ 2 = 1 := by
  have hG : w ^ 2 = (u ^ 2) ^ 2 + 6 * u ^ 2 - 3 := by
    rw [hw, quarticG, show v ^ 4 = (v ^ 2) ^ 2 by ring, hv]
    ring
  have hx : 0 ≤ u ^ 2 := sq_nonneg u
  have hnot (m : ℤ) (hm1 : 1 < m) (hm2 : m < 4) : u ^ 2 ≠ m := by
    intro h
    rcases le_or_gt |u| 1 with h1 | h1
    · have : u ^ 2 ≤ 1 := by nlinarith [sq_abs u, abs_nonneg u]
      omega
    · have : 4 ≤ u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
      omega
  rcases (by omega : u ^ 2 = 0 ∨ u ^ 2 = 1 ∨ u ^ 2 = 2 ∨ u ^ 2 = 3 ∨ 4 ≤ u ^ 2) with
    h | h | h | h | h
  · rw [h] at hG
    nlinarith [sq_nonneg w]
  · exact h
  · exact absurd h (hnot 2 (by norm_num) (by norm_num))
  · exact absurd h (hnot 3 (by norm_num) (by norm_num))
  · exact (no_square_between (a := u ^ 2 + 2) (n := w) (by omega) (by nlinarith)
      (by nlinarith)).elim

/-- Base case for `quarticG` with `u^2 = 1`: `1 + 6 v^2 - 3 v^4 ≥ 0` forces `v^2 ≤ 1`. -/
theorem quarticG_base_left {u v w : ℤ} (hu : u ^ 2 = 1) (hw : w ^ 2 = quarticG u v) :
    v ^ 2 ≤ 1 := by
  have hG : w ^ 2 = 1 + 6 * v ^ 2 - 3 * (v ^ 2) ^ 2 := by
    rw [hw, quarticG, show u ^ 4 = (u ^ 2) ^ 2 by ring, hu]
    ring
  by_contra h
  push Not at h
  have h4 : 4 ≤ v ^ 2 := by
    rcases le_or_gt |v| 1 with h1 | h1
    · nlinarith [sq_abs v, abs_nonneg v]
    · nlinarith [sq_abs v, abs_nonneg v]
  nlinarith [sq_nonneg w]

/-- Base case `τ^2 = 4` with `σ` odd: `σ^4 - 12 σ^2 + 48 = (σ^2 - 6)^2 + 12` is not a square
(at the even `σ = ±2` it is `16`). -/
theorem quarticF_base_two {σ τ n : ℤ} (hτ : τ ^ 2 = 4) (hσ : Odd σ) (hn : n ^ 2 = quarticF σ τ) :
    False := by
  have hF : n ^ 2 = (σ ^ 2) ^ 2 - 12 * σ ^ 2 + 48 := by
    rw [hn, quarticF, show τ ^ 4 = (τ ^ 2) ^ 2 by ring, hτ]
    ring
  rcases le_or_gt 12 (σ ^ 2) with h | h
  · exact no_square_between (a := σ ^ 2 - 6) (n := n) (by omega) (by nlinarith) (by nlinarith)
  · have hb : |σ| ≤ 3 := by nlinarith [sq_abs σ, abs_nonneg σ]
    have h1 := (abs_le.mp hb).1
    have h2 := (abs_le.mp hb).2
    obtain ⟨k, rfl⟩ := hσ
    have hk1 : -2 ≤ k := by omega
    have hk2 : k ≤ 1 := by omega
    interval_cases k
    · exact no_square_between (a := 4) (n := n) (by norm_num) (by nlinarith) (by nlinarith)
    · exact no_square_between (a := 6) (n := n) (by norm_num) (by nlinarith) (by nlinarith)
    · exact no_square_between (a := 6) (n := n) (by norm_num) (by nlinarith) (by nlinarith)
    · exact no_square_between (a := 4) (n := n) (by norm_num) (by nlinarith) (by nlinarith)

end WeightedObstruction

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.WeightedObstruction.coprime_mul_eq_three_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedObstruction.coprime_mul_eq_three_pow_four

/-- info: 'Navier.Semantics.UnitSign.WeightedObstruction.quarticF_base_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.WeightedObstruction.quarticF_base_two
