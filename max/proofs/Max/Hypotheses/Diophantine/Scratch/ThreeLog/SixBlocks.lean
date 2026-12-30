import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixProducts
import Mathlib.FieldTheory.Finite.Basic

/-! # A block of prime powers at a foreign prime

At odd primes use the even exponent p−1. At two use the square and
depth two. Every powered base then has bit height at most
P (1 + floor(log₂ P)) when all primes are at most P.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBlocks

open SixProducts OneUnit

set_option autoImplicit false
noncomputable section

abbrev Support := Finset ℕ
abbrev Exponents := ℕ → ℕ

def Valid (P : ℕ) (A : Support) : Prop := ∀ a ∈ A, Nat.Prime a ∧ a ≤ P

def value (A : Support) (e : Exponents) := ∏ a ∈ A, a ^ e a

def height (P : ℕ) := P * (P.log2 + 1)

def scale (p : ℕ) := if p = 2 then 2 else p - 1

def depth (p : ℕ) := if p = 2 then 2 else 1

variable {P p x n : ℕ} {A B : Support} {e : Exponents}

theorem pos (h : Valid P A) (e : Exponents) : 0 < value A e :=
  Finset.prod_pos fun a ha => Nat.pow_pos (h a ha).1.pos

theorem divides (mem : p ∈ A) (e : Exponents) : p ^ e p ∣ value A e :=
  Finset.dvd_prod_of_mem _ mem

theorem coprime (h : Valid P A) (k : Valid P B) (dis : Disjoint A B) (e : Exponents) :
    Nat.Coprime (value A e) (value B e) := by
  rw [value, value, Nat.coprime_prod_left_iff]
  intro a ha
  rw [Nat.coprime_prod_right_iff]
  intro b hb
  exact ((Nat.coprime_primes (h a ha).1 (k b hb).1).mpr
    (fun eq => Finset.disjoint_left.mp dis ha (eq.symm ▸ hb))).pow _ _

theorem foreign (hp : p.Prime) (h : Valid P A) (off : p ∉ A) (e : Exponents) :
    p.Coprime (value A e) := by
  rw [value, Nat.coprime_prod_right_iff]
  intro a ha
  exact ((Nat.coprime_primes hp (h a ha).1).mpr (fun eq => off (eq.symm ▸ ha))).pow_right _

theorem height_pos (hp : 0 < P) : 0 < height P := Nat.mul_pos hp (Nat.succ_pos _)

theorem scale_pos (hp : p.Prime) : 0 < scale p := by
  have := hp.two_le
  unfold scale
  split <;> omega

theorem scale_le (hp : p.Prime) : scale p ≤ p := by
  have := hp.two_le
  unfold scale
  split <;> omega

theorem even (hp : p.Prime) : Even (scale p) := by
  unfold scale
  split
  · decide
  rename_i ne
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two ne
  exact ⟨k, by omega⟩

theorem deep (p : ℕ) : 0 < depth p ∧ (p = 2 → 2 ≤ depth p) ∧ depth p ≤ 3 := by
  unfold depth
  split <;> omega

theorem size (hp : p.Prime) (le : p ≤ P) (hx : x ≤ P) :
    x ^ scale p ≤ 2 ^ height P := by
  rw [height, mul_comm, pow_mul]
  exact (Nat.pow_le_pow_left (hx.trans Nat.lt_log2_self.le) _).trans
    (Nat.pow_le_pow_right (by positivity) ((scale_le hp).trans le))

theorem height_cast {u T : ℕ} (h : u ≤ 2 ^ T) : OneClear.height (u : ℚ) ≤ 2 ^ T := by
  rw [OneClear.height, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
  exact max_le h (Nat.pow_pos (by decide))

variable [hp : Fact p.Prime]

theorem principal (h : p.Coprime x) : Principal p (depth p) ((x ^ scale p : ℕ) : ℚ) := by
  rw [← Int.cast_natCast]
  apply OneUnit.integer
  rw [Nat.cast_pow]
  by_cases two : p = 2
  · subst p
    obtain ⟨k, eq⟩ := Nat.coprime_two_left.mp h
    rw [eq]
    exact ⟨(k : ℤ) ^ 2 + k, by norm_num [scale, depth]; ring⟩
  rw [depth, scale, if_neg two, if_neg two, pow_one]
  exact (Int.ModEq.pow_card_sub_one_eq_one hp.out h.symm.isCoprime).symm.dvd

theorem factors (le : p ≤ P) (h : Valid P A) (off : p ∉ A)
    (key : ∀ i ∈ A, e i ≤ 2 ^ n) :
    Factors p (depth p) n (height P) A.card ((value A e ^ scale p : ℕ) : ℚ) := by
  refine ⟨↥A, inferInstance, (Fintype.card_coe A).le,
    fun i => ((i.val ^ scale p : ℕ) : ℚ), fun i => (e i : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Nat.cast_pos.mpr (Nat.pow_pos (h _ i.property).1.pos)
  · intro i
    exact principal ((Nat.coprime_primes hp.out (h _ i.property).1).mpr
      (fun eq => off (eq.symm ▸ i.property)))
  · intro i
    exact height_cast (size hp.out le (h _ i.property).2)
  · intro i
    rw [Int.natAbs_natCast]
    exact key _ i.property
  simp only [zpow_natCast]
  rw [value, ← Finset.prod_pow, Nat.cast_prod]
  rw [← Finset.prod_attach A]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBlocks
