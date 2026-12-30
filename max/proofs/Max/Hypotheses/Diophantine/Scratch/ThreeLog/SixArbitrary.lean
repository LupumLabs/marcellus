import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCeiling

/-! # Uniform bound for any six distinct primes in three pairs

No ordering of the primes is required. All sign branches and all
natural exponents are included. For the largest prime P the bound
is 2^1548 times (P (1 + floor(log₂ P)))^13, hence at most 2^1548 P^26.
This is a height theorem, without enumeration for arbitrary primes.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixArbitrary

open SixBlocks SixSupport

set_option autoImplicit false
noncomputable section

variable {P : ℕ} {p e : Fin 6 → ℕ}

def top (p : Fin 6 → ℕ) := Finset.univ.sup p

def equation (p e : Fin 6 → ℕ) : Prop :=
  Equation.sign (p 0 ^ e 0 * p 1 ^ e 1) (p 2 ^ e 2 * p 3 ^ e 3) (p 4 ^ e 4 * p 5 ^ e 5)

theorem bound (inj : Function.Injective p) (prime : ∀ i, Nat.Prime (p i))
    (le : ∀ i, p i ≤ P) (h : equation p e) (i : Fin 6) :
    e i < 2 ^ 1548 * height P ^ 13 := by
  classical
  let f := Function.extend p e (fun _ => 0)
  let A : Support := {p 0, p 1}
  let B : Support := {p 2, p 3}
  let C : Support := {p 4, p 5}
  have valid (j k : Fin 6) : Valid P {p j, p k} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [⟨prime _, le _⟩, ⟨prime _, le _⟩]
  have val {j k : Fin 6} (ne : j ≠ k) :
      value {p j, p k} f = p j ^ e j * p k ^ e k := by
    rw [value, Finset.prod_pair (inj.ne ne)]
    simp only [f, inj.extend_apply]
  have prob : Problem P A B C f := by
    refine ⟨valid _ _, valid _ _, valid _ _, ?_, ?_, ?_, ?_⟩
    · simp [A, B, inj.eq_iff]
    · simp [A, C, inj.eq_iff]
    · simp [B, C, inj.eq_iff]
    unfold A B C
    rw [val (by decide), val (by decide), val (by decide)]
    exact h
  have sizes : A.card = 2 ∧ B.card = 2 ∧ C.card = 2 :=
    ⟨Finset.card_pair (inj.ne (by decide)), Finset.card_pair (inj.ne (by decide)),
      Finset.card_pair (inj.ne (by decide))⟩
  have mem : p i ∈ A ∪ B ∪ C := by
    fin_cases i <;> simp [A, B, C]
  have b := SixCeiling.paired prob (by omega) (by omega) (by omega) _ mem
  simpa only [f, inj.extend_apply] using b

theorem all_signs (p e : Fin 6 → ℕ) (inj : Function.Injective p)
    (prime : ∀ i, Nat.Prime (p i))
    (h : p 0 ^ e 0 * p 1 ^ e 1 + p 2 ^ e 2 * p 3 ^ e 3 = p 4 ^ e 4 * p 5 ^ e 5 ∨
      p 0 ^ e 0 * p 1 ^ e 1 + p 4 ^ e 4 * p 5 ^ e 5 = p 2 ^ e 2 * p 3 ^ e 3 ∨
      p 2 ^ e 2 * p 3 ^ e 3 + p 4 ^ e 4 * p 5 ^ e 5 = p 0 ^ e 0 * p 1 ^ e 1) :
    ∀ i, e i < 2 ^ 1548 * (top p * ((top p).log2 + 1)) ^ 13 :=
  bound inj prime (fun _ => Finset.le_sup (Finset.mem_univ _)) h

theorem square (h : 0 < P) : height P ≤ P ^ 2 := by
  rw [height, sq]
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.trans_le (Nat.log2_self_le h.ne'))

theorem polynomial (inj : Function.Injective p) (prime : ∀ i, Nat.Prime (p i))
    (h : equation p e) (i : Fin 6) : e i < 2 ^ 1548 * top p ^ 26 := by
  have le (j) : p j ≤ top p := Finset.le_sup (Finset.mem_univ _)
  have pos := (prime i).pos.trans_le (le i)
  refine (bound inj prime le h i).trans_le (Nat.mul_le_mul_left _ ?_)
  rw [show 26 = 2 * 13 by decide, pow_mul]
  exact Nat.pow_le_pow_left (square pos) _

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixArbitrary
