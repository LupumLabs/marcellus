import Max.Arithmetic.DyadicBoundaryRows
import Max.Arithmetic.DyadicBoundary

/-!. Expose the four remaining coefficient orders in each
perturbation degree. Small orders use a subset of the same six rows. -/

namespace Max.Arithmetic.DyadicBoundary

open DyadicBlock DyadicFrontier Matrix

set_option autoImplicit false

variable {n : ℕ} {I : Type*}

abbrev Core (n : ℕ) := Fin n ⊕ Fin (n - 2) ⊕ Fin (n - 4)
abbrev Tail (n : ℕ) := Fin 2 ⊕ Fin (min n 4)
abbrev Rows (n : ℕ) := Core n ⊕ Tail n
abbrev Orders (n : ℕ) := Core n ⊕ Fin 12

/-- The first 4 - n quadratic rows are absent for n = 2 and 3. -/
def row : Tail n → Fin 6
  | .inl i => ⟨i.val, by omega⟩
  | .inr i => ⟨2 + (4 - n) + i.val, by omega⟩

def pivot : Core n → ℤ
  | .inl _ => 1
  | .inr (.inl _) => 256
  | .inr (.inr _) => 131072

def coefficients (n : ℕ) : Matrix (Rows n) (Orders n) ℤ :=
  fromBlocks (diagonal pivot) 0 0 ((matrix n).submatrix row id)

/-- Unused columns for n < 4 are zero. Give them fresh orders
to retain the two-sided Newton equivalence without negative indices. -/
def edge (n : ℕ) (j : Fin 12) : ℕ × ℕ :=
  if j.val < 4 then (n + j.val, 0)
  else if j.val < 8 then (n + j.val - 6, 1)
  else (if n + j.val < 12 then n + j.val else n + j.val - 12, 2)

def order (n : ℕ) : Orders n → ℕ × ℕ
  | .inl (.inl i) => (i.val, 0)
  | .inl (.inr (.inl i)) => (i.val, 1)
  | .inl (.inr (.inr i)) => (i.val, 2)
  | .inr i => edge n i

theorem order_injective (hn : 2 ≤ n) : Function.Injective (order n) := by
  have ne (i : Core n) (j : Fin 12) : order n (.inl i) ≠ order n (.inr j) := by
    rcases i with i | i | i <;> simp only [order, edge] <;>
      split_ifs <;> simp <;> omega
  rintro (i | i) (j | j) h
  · rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [order, Fin.ext_iff] at h ⊢ <;> exact h
  · exact (ne _ _ h).elim
  · exact (ne _ _ h.symm).elim
  · simp only [order, edge] at h
    apply congrArg Sum.inr
    apply Fin.ext
    split_ifs at h <;> simp at h <;> omega

def clean (n : ℕ) (x z : I → ℕ) : Rows n → I → ℤ
  | .inl (.inl i) => base x i
  | .inl (.inr (.inl i)) => first x z i
  | .inl (.inr (.inr i)) => second x z i
  | .inr (.inl i) => linear n x z (n - 2 + i.val)
  | .inr (.inr i) => square n x z (n - 4 + i.val)

private lemma early (x : I → ℕ) (i : ℕ) (hi : i + 2 < n) :
    shift (high n (base x)) i = 0 := by
  simp [shift, high, show i < n by omega, show i+1 < n by omega, hi]

private lemma early_square (x z : I → ℕ) (i : ℕ) (hi : i + 4 < n) :
    square n x z i = second x z i := by
  rw [square, early x i (by omega), shift]
  simp [high, show i < n by omega, show i+1 < n by omega, show i+2 < n by omega,
    shift, show i+3 < n by omega, hi, Nat.add_assoc]

theorem clean_iff (S : Submodule ℤ (I → ℤ)) (hn : 2 ≤ n) (x z : I → ℕ) :
    (∀ i : Index n,
      (fun j => binom (x j) i.1.val * graph (x j) (z j) ^ i.2.val) ∈ S) ↔
    (∀ i : Rows n, clean n x z i ∈ S) := by
  rw [clean_rows]
  have e (i) (hi : i < n - 2) : linear n x z i = first x z i := by
    rw [linear, early _ _ (by omega), add_zero]
  constructor
  · rintro ⟨h, l, q⟩ ((i | i | i) | i | i)
    · exact h _ i.isLt
    · rw [clean, ← e _ i.isLt]
      exact l _ (by omega)
    · rw [clean, ← early_square x z i.val (by omega : i.val+4 < n)]
      exact q _ (by omega)
    · exact l _ (by omega)
    · exact q _ (by omega)
  · intro h
    refine ⟨fun i hi => h (.inl (.inl ⟨i,hi⟩)), ?_, ?_⟩
    · intro i hi
      by_cases hl : i < n - 2
      · rw [e i hl]; exact h (.inl (.inr (.inl ⟨i,hl⟩)))
      have t := h (.inr (.inl ⟨i - (n-2), by omega⟩))
      rw [clean, Nat.add_sub_of_le (by omega : n-2 ≤ i)] at t
      exact t
    · intro i hi
      by_cases hq : i < n - 4
      · rw [early_square _ _ i (by omega : i + 4 < n)]
        exact h (.inl (.inr (.inr ⟨i,hq⟩)))
      have t := h (.inr (.inr ⟨i - (n-4), by omega⟩))
      rw [clean, Nat.add_sub_of_le (by omega : n-4 ≤ i)] at t
      exact t

def evalEdge (n x z : ℕ) (r : Fin 6) : ℤ :=
  ∑ j : Fin 12, binom x (edge n j).1 * binom z (edge n j).2 * matrix n r j

private lemma eval_linear (x z : I → ℕ) (j : I) (i : ℕ) (r : Fin 6)
    (hr : r.val < 2) (hi : i + 2 = n + r.val) :
    evalEdge n (x j) (z j) r = linear n x z i j := by
  fin_cases r <;> first | exact absurd hr (by decide) | skip
  all_goals
    simp at hi
    subst n
    simp [evalEdge, Fin.sum_univ_succ, matrix, edge, linear, shift, high, base, first,
      binom, Nat.add_assoc]
    ring

private lemma eval_square (x z : I → ℕ) (j : I) (i : ℕ) (r : Fin 6)
    (hr : 2 ≤ r.val) (hi : i + 6 = n + r.val) :
    evalEdge n (x j) (z j) r = square n x z i j := by
  fin_cases r <;> first | exact absurd hr (by decide) | skip
  all_goals
    simp at hi
    subst n
    simp [evalEdge, Fin.sum_univ_succ, matrix, edge, square, linear, shift, high, base, first,
      second, binom, Nat.add_assoc]
    ring

theorem newton_clean (hn : 2 ≤ n) (x z : I → ℕ) (j : I) (r : Rows n) :
    newton (order n) (coefficients n) (x j) (z j) r = clean n x z r j := by
  simp only [newton, Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.col, Matrix.transpose_apply, coefficients]
  cases r with
  | inl r =>
    simp only [fromBlocks_apply₁₂, fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, diagonal_apply, mul_ite]
    rcases r with r | r | r <;>
      simp [order, pivot, clean, base, first, second, binom] <;> ring
  | inr r =>
    simp only [fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    change evalEdge n (x j) (z j) (row r) = _
    cases r with
    | inl i =>
      rw [clean]
      apply eval_linear
      · exact i.isLt
      · simp only [row]; omega
    | inr i =>
      rw [clean]
      apply eval_square <;> simp only [row] <;> omega

end Max.Arithmetic.DyadicBoundary
