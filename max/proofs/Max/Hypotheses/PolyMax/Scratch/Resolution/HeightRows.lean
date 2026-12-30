import Max.Hypotheses.PolyMax.Height.Quadratic.Dependence

/-! # Singly exponential row and coefficient costs

With m variables and fixed degree d, quotients of the exponents by d+1
have sum at most m. One slack coordinate gives at most binom(2m,m)
quotient codes, and each remainder vector has at most (d+1)^m choices.
For the determinant we pay the logarithm of the number of rows for the
permutation entropy, linearly in the number of rows.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightRows

open Height Quadratic Dependence.Simplex Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem quotients (a : Row ι d) :
    ∑ j, a.val j / (d + 1) ≤ Fintype.card ι := by
  apply Nat.le_of_lt_succ
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (d + 1))
  rw [sum_mul]
  refine (sum_le_sum (fun j _ => Nat.div_mul_le_self (a.val j) (d + 1))).trans_lt ?_
  exact (mem_rows.mp a.2).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self d) (Nat.succ_pos _))

def pad (a : Row ι d) : Option ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i =>
    i.elim (Fintype.card ι - ∑ j, a.val j / (d + 1)) (fun j => a.val j / (d + 1))

theorem exact_sum (a : Row ι d) :
    pad a ∈ univ.finsuppAntidiag (Fintype.card ι) := by
  rw [mem_finsuppAntidiag, Fintype.sum_option]
  exact ⟨Nat.sub_add_cancel (quotients a), subset_univ _⟩

def code (a : Row ι d) :
    ((univ : Finset (Option ι)).finsuppAntidiag (Fintype.card ι)) × Dependence.Box ι (d + 1) :=
  (⟨pad a, exact_sum a⟩, fun j => ⟨_, Nat.mod_lt (a.val j) (Nat.succ_pos d)⟩)

theorem injective (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) :
    Function.Injective (code (ι := ι) (d := d)) := by
  intro a b eq
  apply Subtype.ext
  ext j
  have quo : a.val j / (d + 1) = b.val j / (d + 1) :=
    DFunLike.congr_fun (congrArg (fun z => z.1.val) eq) (some j)
  have rem : a.val j % (d + 1) = b.val j % (d + 1) :=
    congrArg (fun z => (z.2 j).val) eq
  exact (Nat.mod_add_div (a.val j) (d + 1)).symm.trans
    ((congrArg₂ (· + ·) rem (congrArg ((d + 1) * ·) quo)).trans (Nat.mod_add_div ..))

theorem count (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) :
    Fintype.card (Row ι d) ≤ (4 * (d + 1)) ^ Fintype.card ι := by
  have le := Fintype.card_le_of_injective _ (injective ι d)
  simp only [Fintype.card_prod, Fintype.card_coe, card_finsuppAntidiag_nat_eq_choose,
    card_univ, Fintype.card_option, Dependence.card_box] at le
  rw [Fintype.card_coe]
  refine le.trans ?_
  rw [mul_pow]
  refine Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow ..).trans_eq ?_)
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  congr 1
  omega

theorem determinant {σ : Type} {A : Matrix ι ι (Poly σ)} {b k : ℕ}
    (size : Fintype.card ι ≤ 2 ^ k) (bound : ∀ i j, weight (A i j) ≤ 2 ^ (b + 2)) :
    weight A.det ≤ 2 ^ ((b + 2 + k) * 2 ^ k) := by
  let m := Fintype.card ι
  rw [Matrix.det_apply]
  have term (p : Equiv.Perm ι) :
      weight (Equiv.Perm.sign p • ∏ j, A (p j) j) ≤ (2 ^ (b + 2)) ^ m := by
    have h : weight (∏ j, A (p j) j) ≤ (2 ^ (b + 2)) ^ m :=
      (weight_prod_le ..).trans (by
          simpa [m] using prod_le_prod' (s := univ) (fun i _ => bound (p i) i))
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e <;> simpa [e] using h
  refine (weight_sum_le ..).trans ((sum_le_sum fun p _ => term p).trans ?_)
  rw [sum_const, card_univ, Fintype.card_perm, smul_eq_mul]
  have fac : m.factorial ≤ (2 ^ k) ^ m :=
    (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left size _)
  refine (Nat.mul_le_mul_right _ fac).trans ?_
  rw [← mul_pow, ← pow_add, add_comm k, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ size)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightRows
