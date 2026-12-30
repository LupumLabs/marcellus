import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSupport

/-! # Explicit polynomial bound for three blocks of at most two primes each

The direct proof applies whenever any two supports together have at most
four elements. Writing T = P (1 + floor(log₂ P)), every exponent is below
2^1548 T^13. The sets may be empty and the exponents may vanish.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCeiling

open SixBlocks SixSupport SixUniform

set_option autoImplicit false
noncomputable section

variable {P n T m N : ℕ} {A B C : Support} {e : Exponents}

theorem close (step : ∀ n, N + 1 ≤ n → Sized A B C e n →
    ∀ p ∈ A ∪ B ∪ C, e p < 2 ^ (n - 1)) :
    ∀ p ∈ A ∪ B ∪ C, e p < 2 ^ N := by
  intro p mem
  let M := (A ∪ B ∪ C).sup e
  have le : e p ≤ M := Finset.le_sup mem
  by_contra! bad
  have big := bad.trans le
  have ne : M ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) big).ne'
  have low := (Nat.le_log2 ne).mpr big
  have h := step (M.log2 + 1) (by omega) (fun i hi =>
    (Finset.le_sup hi).trans (Nat.lt_log2_self (n := M)).le)
  have v : M < 2 ^ (M.log2 + 1 - 1) := (Finset.sup_lt_iff (Nat.pow_pos (by decide))).mpr h
  rw [Nat.add_sub_cancel] at v
  exact (Nat.log2_self_le ne).not_gt v

/-- Convert an affine bit bound in the logarithm of T to a power of T. -/
theorem polynomial {b k : ℕ} (ht : 0 < T) :
    2 ^ (b + k * (T.log2 + 1)) ≤ 2 ^ (b + k) * T ^ k := by
  rw [show b + k * (T.log2 + 1) = b + k + T.log2 * k by ring, pow_add, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.log2_self_le ht.ne') _)

theorem positive (h : Problem P A B C e) {p : ℕ} (mem : p ∈ A ∪ B ∪ C) : 0 < P := by
  simp only [Finset.mem_union] at mem
  rcases mem with (x | x) | x
  · exact (h.first p x).1.pos.trans_le (h.first p x).2
  · exact (h.second p x).1.pos.trans_le (h.second p x).2
  exact (h.third p x).1.pos.trans_le (h.third p x).2

theorem bits (ht : T ≤ 2 ^ m) {r : ℕ} (h : n ≤ 2 ^ r) :
    bound T n ≤ 2 ^ (730 + 12 * m + 70 * r) := by
  rw [show 730 + 12 * m + 70 * r = 730 + m * 12 + r * 70 by omega]
  exact SixBits.mul (SixBits.mul le_rfl (SixBits.power ht 12)) (SixBits.power h 70)

set_option maxRecDepth 4096 in
theorem threshold (ht : T ≤ 2 ^ m) (hn : 1536 + 13 * m ≤ n) :
    bound T n ≤ 2 ^ (n - 1) := by
  have h : n ≤ 2 ^ (n / 1024 + 10) := le_trans (by omega) (SixSharp.block _)
  exact (bits ht h).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem local_all (h : Problem P A B C e) (ab : A.card + B.card ≤ 4)
    (ac : A.card + C.card ≤ 4) (bc : B.card + C.card ≤ 4)
    (hn : 16 ≤ n) (size : Sized A B C e n) :
    ∀ p ∈ A ∪ B ∪ C, e p < bound (height P) n := by
  intro p mem
  simp only [Finset.mem_union] at mem
  rcases mem with (x | x) | x
  · exact direct h hn size bc p x
  · exact direct (swap h) hn (swap_size size) ac p x
  exact direct (rotate h) hn (rotate_size size) ab p x

set_option exponentiation.threshold 1600 in
theorem paired (h : Problem P A B C e) (ab : A.card + B.card ≤ 4)
    (ac : A.card + C.card ≤ 4) (bc : B.card + C.card ≤ 4) :
    ∀ p ∈ A ∪ B ∪ C, e p < 2 ^ 1548 * height P ^ 13 := by
  intro p mem
  let T := height P
  have hp := height_pos (positive h mem)
  refine lt_of_lt_of_le ?_ (polynomial (b := 1535) (k := 13) hp)
  apply close (A := A) (B := B) (C := C) (e := e) _ p mem
  intro n hn size i hi
  refine (local_all h ab ac bc (by omega) size i hi).trans_le ?_
  exact threshold (Nat.lt_log2_self (n := T)).le (by unfold T; omega)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCeiling
