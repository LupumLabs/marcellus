import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBits
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Signs

/-! # The local four-base ratio for one of the six primes

Each of the other two monomials has two bases. Their quotient raised
to an even power removes every sign ambiguity. If the monomials are
equal, their coprimality forces both to be one and the local term is two.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRatio

open SixMatrix SixPrimitive
open Equation (sign)

set_option autoImplicit false
noncomputable section

variable {p s r u v w z a b c d n k x y : ℕ}

def roots (u v w z r : ℕ) : Roots 3 :=
  fun i => ((![u, v, w, z] i ^ r : ℕ) : ℚ)

def keys (a b c d : ℕ) : Keys 3 := ![(a : ℤ), (b : ℤ), -(c : ℤ), -(d : ℤ)]

structure Place (p s r u v w z : ℕ) : Prop where
  prime : p.Prime
  depth : 0 < s
  even : p = 2 → 2 ≤ s
  small : s ≤ 3
  power : 0 < r
  parity : Even r
  base : 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < z
  distinct : Nat.Coprime (u * v) (w * z)
  denom : Nat.Coprime p (w * z)
  unit : ∀ i : Fin 4, (p : ℤ) ^ s ∣ ((![u, v, w, z] i ^ r : ℕ) : ℤ) - 1
  size : ∀ i : Fin 4, ![u, v, w, z] i ^ r ≤ 2 ^ 64

theorem coprime (h : Nat.Coprime (u * v) (w * z)) (a b c d : ℕ) :
    Nat.Coprime (u ^ a * v ^ b) (w ^ c * z ^ d) := by
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right] at h
  exact ((h.1.1.pow a c).mul_right (h.2.1.pow a d)).mul_left
    ((h.1.2.pow b c).mul_right (h.2.2.pow b d))

theorem expand (u v w z r a b c d : ℕ) :
    form (roots u v w z r) (keys a b c d) =
      (((u ^ a * v ^ b) ^ r : ℕ) : ℚ) / (((w ^ c * z ^ d) ^ r : ℕ) : ℚ) := by
  rw [form, Fin.prod_univ_four]
  simp [roots, keys, zpow_neg, div_eq_mul_inv, mul_pow, ← pow_mul, mul_assoc, mul_comm]

theorem powered {x y : ℕ} (hr : 0 < r) (ne : x ≠ y) :
    (x : ℤ) ^ r - (y : ℤ) ^ r ≠ 0 := by
  apply sub_ne_zero.mpr
  exact_mod_cast (Nat.pow_left_inj hr.ne').ne.mpr ne

theorem quotient {x y : ℕ} (hr : 0 < r) (ne : x ≠ y) (hy : 0 < y) :
    ((x ^ r : ℕ) : ℚ) / ((y ^ r : ℕ) : ℚ) ≠ 1 := by
  rw [Ne, div_eq_one_iff_eq (by positivity), Nat.cast_inj, Nat.pow_left_inj hr.ne']
  exact ne

theorem valuation {x y : ℕ} (hr : 0 < r) (ne : x ≠ y) (hy : 0 < y)
    (den : Nat.Coprime p y) (hp : p.Prime)
    (hd : (p : ℤ) ^ k ∣ (x : ℤ) ^ r - (y : ℤ) ^ r) :
    (k : ℤ) ≤ padicValRat p (((x ^ r : ℕ) : ℚ) / ((y ^ r : ℕ) : ℚ) - 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := powered hr ne
  have e : ((x ^ r : ℕ) : ℚ) / ((y ^ r : ℕ) : ℚ) - 1 =
      (((x : ℤ) ^ r - (y : ℤ) ^ r : ℤ) : ℚ) / ((y ^ r : ℕ) : ℚ) := by
    rw [div_sub_one (by positivity)]
    push_cast
    rfl
  rw [e, padicValRat.div (Int.cast_ne_zero.mpr h) (by positivity), padicValRat.of_int,
    padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd
      (hp.coprime_iff_not_dvd.mp (den.pow_right r)), Nat.cast_zero, sub_zero]
  exact_mod_cast ((padicValInt_dvd_iff _ _).mp hd).resolve_left h

theorem data [Fact p.Prime] (h : Place p s r u v w z)
    (size : max (max a b) (max c d) ≤ 2 ^ n) (ne : u ^ a * v ^ b ≠ w ^ c * z ^ d) :
    Data p s n 64 (roots u v w z r) (keys a b c d) := by
  obtain ⟨hu, hv, hw, hz⟩ := h.base
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [roots] <;> positivity
  · intro i
    simpa only [roots, Int.cast_natCast] using OneUnit.integer (h.unit i)
  · intro i
    simp only [roots, OneClear.height, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
    exact max_le (h.size i) (by decide)
  · intro i
    fin_cases i <;> simp [keys] <;> omega
  rw [expand]
  exact quotient h.power ne (by positivity)

/-- Sufficient local precision at a fixed exponent bit bound. -/
def Estimate (n : ℕ) : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime], 0 < s → (p = 2 → 2 ≤ s) → s ≤ 3 →
    ∀ {γ : Roots 3} {c : Keys 3}, Data p s n 64 γ c →
      padicValRat p (form γ c - 1) < ((2 ^ (n - 1) : ℕ) : ℤ)

theorem coarse (hn : 12288 ≤ n) : Estimate n := by
  intro p s hp hs even small γ c h
  exact SixBits.bound hs even small hn h

theorem at_place (vbound : Estimate n) (hn : 2 ≤ n) (h : Place p s r u v w z)
    (sol : sign x (u ^ a * v ^ b) (w ^ c * z ^ d)) (hx : 0 < x) (hd : p ^ k ∣ x)
    (size : max (max a b) (max c d) ≤ 2 ^ n) : k < 2 ^ (n - 1) := by
  letI : Fact p.Prime := ⟨h.prime⟩
  by_cases same : u ^ a * v ^ b = w ^ c * z ^ d
  · have one := (coprime h.distinct a b c d).eq_one_of_dvd (dvd_of_eq same)
    rw [← same, one] at sol
    have tiny := (Nat.le_of_dvd hx hd).trans_eq (Equation.unit sol hx)
    have t := (Nat.pow_le_pow_left h.prime.two_le k).trans tiny
    have bnd : k ≤ 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa)
    exact bnd.trans_lt (one_lt_pow₀ (by decide) (by omega))
  have v := vbound h.depth h.even h.small (data h size same)
  rw [expand] at v
  obtain ⟨_, _, hw, hz⟩ := h.base
  obtain ⟨left, right⟩ := Nat.coprime_mul_iff_right.mp h.denom
  have dv : (p : ℤ) ^ k ∣ (x : ℤ) := by exact_mod_cast hd
  have low := valuation h.power same (by positivity)
    ((left.pow_right c).mul_right (right.pow_right d)) h.prime
    (dv.trans (Signs.powers sol h.parity))
  exact Nat.cast_lt.mp (low.trans_lt v)

theorem local_bound (h : Place p s r u v w z) (hn : 12288 ≤ n)
    (sol : sign x (u ^ a * v ^ b) (w ^ c * z ^ d)) (hx : 0 < x) (hd : p ^ k ∣ x)
    (size : max (max a b) (max c d) ≤ 2 ^ n) : k < 2 ^ (n - 1) :=
  at_place (coarse hn) (by omega) h sol hx hd size

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRatio
