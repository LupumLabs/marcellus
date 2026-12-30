import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Equation

/-! # Even-power reduction at each of the four places

Whichever term is the sum of the other two, the first term divides the
difference of the other two squares. This gives the needed divisibility
for every even power, including signs with the two terms opposite modulo
the prime. The local bound requires a nonzero exponent vector.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Signs

open Pullback Powered Equation Character Cleared
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {x y z r k p s a b e M : ℕ} {γ c : Triple} {K : ℝ}

theorem square (h : sign x y z) : (x : ℤ) ∣ (y : ℤ) ^ 2 - (z : ℤ) ^ 2 := by
  rw [sq_sub_sq]
  rcases h with h | h | h
  · apply dvd_mul_of_dvd_right
    exact ⟨-1, by omega⟩
  · apply dvd_mul_of_dvd_right
    exact ⟨1, by omega⟩
  apply dvd_mul_of_dvd_left
  exact ⟨1, by omega⟩

theorem powers (h : sign x y z) (hr : Even r) : (x : ℤ) ∣ (y : ℤ) ^ r - (z : ℤ) ^ r := by
  obtain ⟨u, rfl⟩ := hr
  rw [← two_mul, pow_mul, pow_mul]
  exact (square h).trans (sub_dvd_pow_sub_pow _ _ u)

def bases (x y z r : ℕ) : Triple := ![(x : ℤ) ^ r, (y : ℤ) ^ r, (z : ℤ) ^ r]

theorem expand (x y z r a b e : ℕ) :
    difference (bases x y z r) (exponents a b e) =
      ((x ^ a * y ^ b : ℕ) : ℤ) ^ r - ((z ^ e : ℕ) : ℤ) ^ r := by
  simp [difference, weight, positive, bases, exponents, mul_pow, ← pow_mul, Nat.mul_comm]

theorem divides {w : ℕ} (h : sign w (x ^ a * y ^ b) (z ^ e)) (hr : Even r) (hw : p ^ k ∣ w) :
    (p : ℤ) ^ k ∣ difference (bases x y z r) (exponents a b e) := by
  rw [expand]
  exact dvd_trans (by exact_mod_cast hw : (p : ℤ) ^ k ∣ (w : ℤ)) (powers h hr)

theorem local_lower (m : Model p s γ) (hc : c ≠ 0) (hd : (p : ℤ) ^ k ∣ difference γ c) :
    (k : ℝ) ≤ (padicValRat p (Form.value γ c - 1) : ℝ) := by
  letI : Fact p.Prime := ⟨m.prime⟩
  have ne := nonzero m hc
  rw [Form.valuation m.depth (fun i => lt_trans zero_lt_one (m.large i)) m.principal ne]
  exact_mod_cast ((padicValInt_dvd_iff _ _).mp hd).resolve_left ne

theorem local_bound (S : RealLogSpec) (m : Model p s γ) (budget : Ceiling.Budget s K)
    (hm : 2 ≤ M) (bound : vecInfNorm c ≤ M) (hc : c ≠ 0)
    (hd : (p : ℤ) ^ k ∣ difference γ c) :
    (k : ℝ) < K * S.L M ^ 4 :=
  (local_lower m hc hd).trans_lt (Ceiling.valuation S m budget hm bound hc)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Signs
