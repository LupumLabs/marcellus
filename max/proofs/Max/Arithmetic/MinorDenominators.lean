import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Small witnesses for denominator growth

In coordinates of an old lattice basis, replacing k columns changes the
determinant by a k-row minor of the incoming columns in the corresponding order.
The first violation of a b-digit allowance occurs by order b+1.
-/

namespace Max.Arithmetic.MinorDenominators

open Matrix

set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime] {ι κ : Type*}

/-- Zero passes every nonnegative budget since its rational valuation defaults to zero. -/
def Bounded (p b : ℕ) (A : Matrix ι κ ℚ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → ι) (c : Fin k → κ), -(b : ℤ) ≤ padicValRat p (A.submatrix r c).det

theorem sum_bound {a : ℤ} (ha : a ≤ 0) {f : ι → ℚ} (h : ∀ i, a ≤ padicValRat p (f i))
    (s : Finset ι) : a ≤ padicValRat p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    by_cases z : f i + ∑ j ∈ s, f j = 0
    · simpa [z] using ha
    exact (le_min (h i) ih).trans (padicValRat.min_le_padicValRat_add z)

omit hp in
private theorem sign (m : ℕ) (q : ℚ) :
    padicValRat p ((-1)^m * q) = padicValRat p q := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, neg_one_mul, padicValRat.neg, ih]

/-- Each row can cost at most b digits. -/
theorem det_bound {k b : ℕ} (A : Matrix (Fin k) (Fin k) ℚ)
    (h : ∀ i j, -(b : ℤ) ≤ padicValRat p (A i j)) :
    -(k : ℤ) * b ≤ padicValRat p A.det := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [det_succ_row _ 0]
    apply sum_bound (mul_nonpos_of_nonpos_of_nonneg (by simp) (by simp))
    intro j
    rw [mul_assoc, sign]
    have next := ih (A.submatrix (0 : Fin (k+1)).succAbove j.succAbove) (fun i l => h _ _)
    by_cases z : A 0 j = 0
    · rw [z, zero_mul, padicValRat.zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by simp) (by simp)
    by_cases d : (A.submatrix (0 : Fin (k+1)).succAbove j.succAbove).det = 0
    · rw [d, mul_zero, padicValRat.zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by simp) (by simp)
    rw [padicValRat.mul z d, Nat.cast_succ]
    linarith [h 0 j]

/-- If a first violation has order k+1, all its cofactors satisfy the budget.
The determinant of its adjugate then forces k ≤ b by discreteness. -/
theorem cutoff {b : ℕ} (A : Matrix ι κ ℚ) :
    Bounded p b A ↔ ∀ k ≤ b+1, ∀ (r : Fin k → ι) (c : Fin k → κ),
      -(b : ℤ) ≤ padicValRat p (A.submatrix r c).det := by
  refine ⟨fun h k _ => h k, fun small k => ?_⟩
  induction k with
  | zero => exact small 0 (by omega)
  | succ k ih =>
    by_cases le : k+1 ≤ b+1
    · exact small _ le
    intro r c
    have h := det_bound (p := p) (b := b) (A.submatrix r c).adjugate (fun i j => by
      rw [adjugate_fin_succ_eq_det_submatrix, sign, submatrix_submatrix]
      exact ih _ _)
    rw [det_adjugate, Fintype.card_fin, Nat.succ_sub_one, padicValRat.pow, Nat.cast_succ] at h
    by_contra! bad
    have drop := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt bad)
      (Int.natCast_nonneg k)
    have lt : (b : ℤ) < k := by omega
    linarith

theorem zero_budget (A : Matrix ι κ ℚ) :
    Bounded p 0 A ↔ ∀ i j, 0 ≤ padicValRat p (A i j) := by
  rw [cutoff]
  constructor
  · intro h i j
    simpa [det_fin_one] using h 1 (by decide) (fun _ => i) (fun _ => j)
  · intro h k hk r c
    interval_cases k
    · simp
    · simpa [det_fin_one] using h (r 0) (c 0)

theorem one_budget (A : Matrix ι κ ℚ) :
    Bounded p 1 A ↔ (∀ i j, -1 ≤ padicValRat p (A i j)) ∧
      ∀ i j x y, -1 ≤ padicValRat p (A i x * A j y - A i y * A j x) := by
  rw [cutoff]
  constructor
  · intro h
    exact ⟨fun i j => by simpa [det_fin_one] using h 1 (by decide) (fun _ => i) (fun _ => j),
      fun i j x y => by simpa [det_fin_two] using h 2 (by decide) ![i,j] ![x,y]⟩
  · rintro ⟨single, pair⟩ k hk r c
    interval_cases k
    · simp
    · simpa [det_fin_one] using single (r 0) (c 0)
    · simpa [det_fin_two] using pair (r 0) (r 1) (c 0) (c 1)

/-- The cutoff is sharp for every budget. -/
theorem sharp (p b : ℕ) [prime : Fact p.Prime] :
    ∃ A : Matrix (Fin (b+1)) (Fin (b+1)) ℚ,
      (∀ k ≤ b, ∀ (r c : Fin k → Fin (b+1)),
        -(b : ℤ) ≤ padicValRat p (A.submatrix r c).det) ∧ ¬ Bounded p b A := by
  let A : Matrix (Fin (b+1)) (Fin (b+1)) ℚ := (p : ℚ)⁻¹ • (1 : Matrix _ _ ℚ)
  refine ⟨A, ?_, fun h => ?_⟩
  · intro k hk r c
    have h : ∀ i j, -1 ≤ padicValRat p (A i j) := by
      intro i j
      by_cases e : i = j <;> simp [A, one_apply, e, padicValRat.inv,
        padicValRat.self prime.out.one_lt]
    have low := det_bound (p := p) (b := 1) (A.submatrix r c) (by simpa using
      (show ∀ i j, -1 ≤ padicValRat p (A (r i) (c j)) from fun i j => h _ _))
    omega
  have bad : -(b : ℤ) ≤ padicValRat p A.det := h (b+1) id id
  unfold A at bad
  rw [det_smul, det_one, mul_one, Fintype.card_fin,
    padicValRat.pow, padicValRat.inv, padicValRat.self prime.out.one_lt] at bad
  omega

/-- Each candidate column is old (integral in the chosen basis) or one of the
incoming columns. No independence or nonzero assumption is needed. -/
def Admissible (p : ℕ) (A : Matrix ι κ ℚ) {ν : Type*} (M : Matrix ι ν ℚ) : Prop :=
  ∀ j, (∀ i, 0 ≤ padicValRat p (M i j)) ∨ ∃ x, ∀ i, M i j = A i x

/-- Laplace expansion discards an old column without spending any budget. -/
theorem Bounded.admissible {b : ℕ} {A : Matrix ι κ ℚ} (h : Bounded p b A)
    {ν : Type*} {M : Matrix ι ν ℚ} (ok : Admissible p A M) : Bounded p b M := by
  intro k
  induction k with
  | zero => intro r c; simp
  | succ k ih =>
    intro r c
    by_cases old : ∃ j, ∀ i, 0 ≤ padicValRat p (M i (c j))
    · obtain ⟨j, hj⟩ := old
      rw [det_succ_column _ j]
      apply sum_bound (by simp)
      intro i
      rw [mul_assoc, sign, submatrix_submatrix, submatrix_apply]
      by_cases z : M (r i) (c j) * (M.submatrix (r ∘ i.succAbove) (c ∘ j.succAbove)).det = 0
      · rw [z]; simp
      rw [padicValRat.mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)]
      exact le_add_of_nonneg_of_le (hj _) (ih _ _)
    push Not at old
    have new (j) : ∃ x, ∀ i, M i (c j) = A i x := by
      obtain ⟨i, hi⟩ := old j
      exact (ok (c j)).resolve_left fun h' => hi.not_ge (h' i)
    choose d hd using new
    have eq : M.submatrix r c = A.submatrix r d := Matrix.ext fun i j => hd j _
    rw [eq]
    exact h _ _ _

/-- Replace distinct slots r by the indicated columns of A in order. -/
noncomputable def exchange (B : Matrix ι ι ℚ) (A : Matrix ι κ ℚ) {k : ℕ}
    (r : Fin k ↪ ι) (c : Fin k → κ) : Matrix ι ι ℚ := by
  classical
  exact Matrix.of fun i j =>
    if h : j ∈ Set.range r then A i (c h.choose) else B i j

theorem exchange_in (B : Matrix ι ι ℚ) (A : Matrix ι κ ℚ) {k : ℕ}
    (r : Fin k ↪ ι) (c : Fin k → κ) (i : ι) (j : Fin k) :
    exchange B A r c i (r j) = A i (c j) := by
  have h : r j ∈ Set.range r := ⟨j, rfl⟩
  simp only [exchange, of_apply, dif_pos h, r.injective h.choose_spec]

theorem exchange_out (B : Matrix ι ι ℚ) (A : Matrix ι κ ℚ) {k : ℕ}
    (r : Fin k ↪ ι) (c : Fin k → κ) (i j : ι) (hj : j ∉ Set.range r) :
    exchange B A r c i j = B i j := by
  simp only [exchange, of_apply, dif_neg hj]

variable [Fintype ι] [DecidableEq ι]

theorem exchange_one (A : Matrix ι κ ℚ) {k : ℕ} (r : Fin k ↪ ι) (c : Fin k → κ) :
    (exchange 1 A r c).det = (A.submatrix r c).det := by
  classical
  let J := {j : ι // j ∉ Set.range r}
  let e : Fin k ⊕ J ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective r r.injective) (Equiv.refl J)).trans
      (Equiv.sumCompl (· ∈ Set.range r))
  have blocks : (exchange 1 A r c).submatrix e e =
      fromBlocks (A.submatrix r c) 0 (A.submatrix (Subtype.val : J → ι) c) 1 := by
    ext (i | i) (j | j)
    · exact exchange_in _ _ _ _ (r i) j
    · change exchange 1 A r c (r i) j.val = 0
      rw [exchange_out _ _ _ _ _ _ j.property, one_apply, if_neg]
      exact fun h => j.property ⟨i, h⟩
    · exact exchange_in _ _ _ _ i.val j
    · change exchange 1 A r c i.val j.val = (1 : Matrix J J ℚ) i j
      rw [exchange_out _ _ _ _ _ _ j.property]
      simp only [one_apply, Subtype.val_inj]
  rw [← det_submatrix_equiv_self e, blocks, det_fromBlocks_zero₁₂, det_one, mul_one]

/-- For an arbitrary nonsingular reference B, this is the exact signed ratio,
with the incoming columns written in B-coordinates. -/
theorem exchange_ratio (B : Matrix ι ι ℚ) (hB : B.det ≠ 0) (A : Matrix ι κ ℚ)
    {k : ℕ} (r : Fin k ↪ ι) (c : Fin k → κ) :
    (exchange B (B * A) r c).det / B.det = (A.submatrix r c).det := by
  have eq : exchange B (B * A) r c = B * exchange 1 A r c := by
    ext i j
    by_cases hj : j ∈ Set.range r
    · obtain ⟨j, rfl⟩ := hj
      simp only [exchange_in, Matrix.mul_apply]
    · rw [exchange_out _ _ _ _ _ _ hj]
      conv => lhs; rw [← Matrix.mul_one B]
      simp only [Matrix.mul_apply, exchange_out _ _ _ _ _ _ hj]
  rw [eq, det_mul, exchange_one, mul_div_cancel_left₀ _ hB]

/-- All full determinants using old and incoming columns meet the budget
iff every exchange of at most b+1 incoming columns does. -/
theorem exchange_cutoff {b : ℕ} (B : Matrix ι ι ℚ) (hB : B.det ≠ 0) (A : Matrix ι κ ℚ) :
    (∀ M : Matrix ι ι ℚ, Admissible p A M →
      -(b : ℤ) ≤ padicValRat p ((B * M).det / B.det)) ↔
    ∀ k ≤ b+1, ∀ (r : Fin k ↪ ι) (c : Fin k → κ),
      -(b : ℤ) ≤ padicValRat p ((exchange B (B * A) r c).det / B.det) := by
  simp only [det_mul, mul_div_cancel_left₀ _ hB, exchange_ratio B hB]
  constructor
  · intro h k _ r c
    rw [← exchange_one]
    apply h
    intro j
    by_cases hj : j ∈ Set.range r
    · obtain ⟨j, rfl⟩ := hj
      exact Or.inr ⟨c j, fun i => exchange_in _ _ _ _ _ _⟩
    · left
      intro i
      rw [exchange_out _ _ _ _ _ _ hj, one_apply]
      split <;> simp
  intro small M ok
  have h : Bounded p b A := by
    rw [cutoff]
    intro k hk r c
    by_cases hr : Function.Injective r
    · exact small k hk ⟨r, hr⟩ c
    obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp hr
    rw [det_zero_of_row_eq ne (by ext; simp [e])]
    simp
  let e := (Fintype.equivFin ι).symm
  simpa only [det_submatrix_equiv_self] using h.admissible ok _ e e

end Max.Arithmetic.MinorDenominators
