import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBlocks
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixEquation

/-! # A local bound for disjoint prime supports

Take three disjoint finite sets of primes at most P. Each monomial is
the product over one set with arbitrary natural exponents, including zero.
At a prime of the first set, only the number of factors needed to express
the other two powered monomials matters. Four in total suffice.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSupport

open SixBlocks SixProducts SixUniform

set_option autoImplicit false
noncomputable section

structure Problem (P : ℕ) (A B C : Support) (e : Exponents) : Prop where
  first : Valid P A
  second : Valid P B
  third : Valid P C
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C
  equation : Equation.sign (value A e) (value B e) (value C e)

def Sized (A B C : Support) (e : Exponents) (n : ℕ) : Prop :=
  ∀ i ∈ A ∪ B ∪ C, e i ≤ 2 ^ n

variable {P p n T m k : ℕ} {A B C : Support} {e : Exponents}

theorem rotate (h : Problem P A B C e) : Problem P C A B e :=
  ⟨h.third, h.first, h.second, h.ac.symm, h.bc.symm, h.ab, SixEquation.rotate h.equation⟩

theorem swap (h : Problem P A B C e) : Problem P B A C e :=
  ⟨h.second, h.first, h.third, h.ab.symm, h.bc, h.ac, Equation.swap h.equation⟩

theorem flip (h : Problem P A B C e) : Problem P A C B e := swap (rotate h)

theorem rotate_size (h : Sized A B C e n) : Sized C A B e n := by
  unfold Sized at *
  rw [Finset.union_assoc, Finset.union_comm]
  exact h

theorem swap_size (h : Sized A B C e n) : Sized B A C e n := by
  unfold Sized at *
  rwa [Finset.union_comm B A]

theorem flip_size (h : Sized A B C e n) : Sized A C B e n := swap_size (rotate_size h)

theorem foreign_left (h : Problem P A B C e) (hp : p ∈ A) : p ∉ B :=
  Finset.disjoint_left.mp h.ab hp

theorem foreign_right (h : Problem P A B C e) (hp : p ∈ A) : p ∉ C :=
  Finset.disjoint_left.mp h.ac hp

theorem large (ht : 0 < T) (hn : 16 ≤ n) : 1 < bound T n := by
  have np : 0 < n := by omega
  exact (show 1 < 2 ^ 730 from one_lt_pow₀ (by decide) (by decide)).trans_le
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos ht)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos np)))

theorem local_bound [hp : Fact p.Prime] (h : Problem P A B C e) (mem : p ∈ A)
    (hn : 16 ≤ n) (ht : 0 < T)
    (left : Factors p (depth p) n T m ((value B e ^ scale p : ℕ) : ℚ))
    (right : Factors p (depth p) n T k ((value C e ^ scale p : ℕ) : ℚ))
    (small : m + k ≤ 4) : e p < bound T n := by
  by_cases same : value B e = value C e
  · have one := (coprime h.second h.third h.bc e).eq_one_of_dvd (dvd_of_eq same)
    have sol := h.equation
    rw [← same, one] at sol
    have pos := SixBlocks.pos h.first e
    have tiny := (Nat.le_of_dvd pos (divides mem e)).trans_eq (Equation.unit sol pos)
    have t := (Nat.pow_le_pow_left hp.out.two_le (e p)).trans tiny
    have bnd : e p ≤ 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa)
    exact bnd.trans_lt (large ht hn)
  have scale_pos := SixBlocks.scale_pos hp.out
  have nz := SixRatio.quotient scale_pos same (pos h.third e)
  obtain ⟨hs, he, hs'⟩ := deep p
  have high := SixProducts.valuation hs he hs' hn ht (divide left right) small nz
  have dvd : (p : ℤ) ^ e p ∣ (value A e : ℤ) := by exact_mod_cast divides mem e
  have low := SixRatio.valuation scale_pos same (pos h.third e)
    (foreign hp.out h.third (foreign_right h mem) e) hp.out
    (dvd.trans (Signs.powers h.equation (even hp.out)))
  exact Nat.cast_lt.mp (low.trans_lt high)

/-- A direct local estimate when the two other supports have at most four elements. -/
theorem direct (h : Problem P A B C e) (hn : 16 ≤ n) (size : Sized A B C e n)
    (small : B.card + C.card ≤ 4) (p : ℕ) (mem : p ∈ A) :
    e p < bound (height P) n := by
  obtain ⟨prime, le⟩ := h.first p mem
  letI : Fact p.Prime := ⟨prime⟩
  have b (i) (hi : i ∈ B) := size i (Finset.mem_union_left C (Finset.mem_union_right A hi))
  have c (i) (hi : i ∈ C) := size i (Finset.mem_union_right _ hi)
  exact local_bound h mem hn (height_pos (prime.pos.trans_le le))
    (factors le h.second (foreign_left h mem) b)
    (factors le h.third (foreign_right h mem) c) small

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSupport
