import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact finite-chain calibration and return defects

The calibrated coarse kernel and the observed stationary return are both computed
from the registered transition matrix, stationary law, and block map.
-/

namespace Max.FiniteReturnLumping

open Finset
open scoped BigOperators

/-- A finite rational Markov chain with strictly positive stationary law and nonempty
visible blocks. Detailed balance is a separate condition on a registered model. -/
structure Model (S B : Type*) [Fintype S] where
  P : S → S → ℚ
  pi : S → ℚ
  block : S → B
  block_surjective : Function.Surjective block
  P_nonneg : ∀ i j, 0 ≤ P i j
  P_sum : ∀ i, ∑ j, P i j = 1
  pi_pos : ∀ i, 0 < pi i
  pi_sum : ∑ i, pi i = 1
  stationary : ∀ j, ∑ i, pi i * P i j = pi j

namespace Model

variable {S B : Type*} [Fintype S] (M : Model S B)

def DetailedBalance : Prop := ∀ i j, M.pi i * M.P i j = M.pi j * M.P j i

instance : Decidable M.DetailedBalance :=
  inferInstanceAs (Decidable (∀ i j, M.pi i * M.P i j = M.pi j * M.P j i))

section Calibration

variable [DecidableEq B]

/-- Next-visible-block distribution at an individual hidden state. -/
def q (i : S) (A : B) : ℚ := ∑ j : S with M.block j = A, M.P i j

/-- Stationary block mass. -/
def m (A : B) : ℚ := ∑ i : S with M.block i = A, M.pi i

/-- Observed stationary incoming flow from a block to one hidden state. -/
def incoming (A : B) (j : S) : ℚ := ∑ i : S with M.block i = A, M.pi i * M.P i j

/-- Total stationary transition flow between two blocks. -/
def flow (A C : B) : ℚ := ∑ i : S with M.block i = A, M.pi i * M.q i C

/-- The coarse transition kernel calibrated at stationarity. -/
def K (A C : B) : ℚ := M.flow A C / M.m A

/-- Difference between an individual hidden row and its calibrated visible row. -/
def e (i : S) (A : B) : ℚ := M.q i A - M.K (M.block i) A

def Lumpable : Prop := ∀ i A, M.q i A = M.K (M.block i) A

theorem q_nonneg (i : S) (A : B) : 0 ≤ M.q i A :=
  sum_nonneg fun j _ => M.P_nonneg i j

theorem m_pos (A : B) : 0 < M.m A := by
  obtain ⟨i, hi⟩ := M.block_surjective A
  exact sum_pos' (fun j _ => (M.pi_pos j).le) ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩, M.pi_pos i⟩

theorem flow_nonneg (A C : B) : 0 ≤ M.flow A C :=
  sum_nonneg fun i _ => mul_nonneg (M.pi_pos i).le (M.q_nonneg i C)

theorem K_nonneg (A C : B) : 0 ≤ M.K A C := div_nonneg (M.flow_nonneg A C) (M.m_pos A).le

theorem m_mul_K (A C : B) : M.m A * M.K A C = M.flow A C :=
  mul_div_cancel₀ _ (M.m_pos A).ne'

theorem flow_eq_sum_incoming (A C : B) :
    M.flow A C = ∑ j : S with M.block j = C, M.incoming A j := by
  simp only [flow, q, incoming, mul_sum]
  exact sum_comm

theorem incoming_eq (h : M.DetailedBalance) (A : B) (i : S) :
    M.incoming A i = M.pi i * M.q i A := by
  rw [incoming, q, mul_sum]
  exact sum_congr rfl fun j _ => h j i

theorem K_detailedBalance (h : M.DetailedBalance) (A C : B) :
    M.m A * M.K A C = M.m C * M.K C A := by
  rw [m_mul_K, m_mul_K, M.flow_eq_sum_incoming A C]
  exact sum_congr rfl fun i _ => M.incoming_eq h A i

/-- Positive hidden stationary mass prevents the calibration from losing any row support. -/
theorem K_eq_zero_iff (A C : B) :
    M.K A C = 0 ↔ ∀ i, M.block i = A → M.q i C = 0 := by
  constructor
  · intro h i hi
    have hflow : M.flow A C = 0 := by rw [← M.m_mul_K, h, mul_zero]
    have hle : M.pi i * M.q i C ≤ M.flow A C :=
      single_le_sum (fun j _ => mul_nonneg (M.pi_pos j).le (M.q_nonneg j C))
        (mem_filter.mpr ⟨mem_univ i, hi⟩)
    rw [hflow] at hle
    have hz := le_antisymm hle (mul_nonneg (M.pi_pos i).le (M.q_nonneg i C))
    exact (mul_eq_zero.mp hz).resolve_left (M.pi_pos i).ne'
  · intro h
    have hflow : M.flow A C = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [h i (mem_filter.mp hi).2, mul_zero]
    simp [K, hflow]

theorem q_eq_zero_of_K_eq_zero {i : S} {C : B} (h : M.K (M.block i) C = 0) :
    M.q i C = 0 := (M.K_eq_zero_iff _ _).mp h i rfl

theorem sum_weighted_e (A C : B) : ∑ i : S with M.block i = A, M.pi i * M.e i C = 0 := by
  calc
    _ = ∑ i : S with M.block i = A, (M.pi i * M.q i C - M.pi i * M.K A C) := by
      apply sum_congr rfl
      intro i hi
      rw [e, (mem_filter.mp hi).2, mul_sub]
    _ = M.flow A C - M.m A * M.K A C := by rw [sum_sub_distrib, ← sum_mul, flow, m]
    _ = 0 := by rw [M.m_mul_K, sub_self]

variable [Fintype B]

theorem q_sum (i : S) : ∑ A, M.q i A = 1 :=
  (sum_fiberwise univ M.block (M.P i)).trans (M.P_sum i)

theorem m_sum : ∑ A, M.m A = 1 :=
  (sum_fiberwise univ M.block M.pi).trans M.pi_sum

theorem K_sum (A : B) : ∑ C, M.K A C = 1 := by
  apply (mul_right_inj' (M.m_pos A).ne').mp
  simp_rw [mul_sum, M.m_mul_K, mul_one, flow]
  rw [sum_comm]
  simp_rw [← mul_sum, M.q_sum, mul_one, m]

theorem K_stationary (C : B) : ∑ A, M.m A * M.K A C = M.m C := by
  simp_rw [M.m_mul_K, M.flow_eq_sum_incoming]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  change (∑ A, ∑ i : S with M.block i = A, M.pi i * M.P i j) = M.pi j
  rw [sum_fiberwise, M.stationary]

theorem sum_e (i : S) : ∑ A, M.e i A = 0 := by
  simp only [e, sum_sub_distrib, M.q_sum, M.K_sum, sub_self]

end Calibration

section Returns

variable [DecidableEq B]

/-- Stationary mass of the visible word `(A, B₁, C)`, enumerating fine histories. -/
def fineTriple (A B₁ C : B) : ℚ :=
  ∑ i : S with M.block i = A, ∑ j : S with M.block j = B₁, ∑ k : S with M.block k = C,
    M.pi i * M.P i j * M.P j k

/-- Stationary triple mass for the calibrated coarse chain. -/
def coarseTriple (A B₁ C : B) : ℚ := M.m A * M.K A B₁ * M.K B₁ C

theorem fineTriple_eq_incoming (A B₁ C : B) :
    M.fineTriple A B₁ C = ∑ j : S with M.block j = B₁, M.incoming A j * M.q j C := by
  unfold fineTriple incoming q
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]

/-- A block Gram entry of the hidden-row deviations. -/
def gram (B₁ A C : B) : ℚ := ∑ i : S with M.block i = B₁, M.pi i * M.e i A * M.e i C

/-- Detailed balance converts stationary incoming flow to the corresponding outgoing row.
Calibration cancels both linear deviation terms on each middle block. -/
theorem fineTriple_sub_coarseTriple_eq_gram (h : M.DetailedBalance) (A B₁ C : B) :
    M.fineTriple A B₁ C - M.coarseTriple A B₁ C = M.gram B₁ A C := by
  rw [M.fineTriple_eq_incoming, coarseTriple, M.K_detailedBalance h A B₁]
  simp_rw [M.incoming_eq h]
  have hexpand : (∑ i : S with M.block i = B₁, M.pi i * M.q i A * M.q i C) =
      ∑ i : S with M.block i = B₁,
        (M.pi i * M.K B₁ A * M.K B₁ C + (M.pi i * M.e i A) * M.K B₁ C +
          (M.pi i * M.e i C) * M.K B₁ A + M.pi i * M.e i A * M.e i C) := by
    apply sum_congr rfl
    intro i hi
    rw [e, e, (mem_filter.mp hi).2]
    ring
  rw [hexpand]
  simp only [sum_add_distrib, ← sum_mul, M.sum_weighted_e, zero_mul, add_zero, gram, m]
  ring

variable [Fintype B]

/-- Observed two-transition same-block return probability. The first factor is measured
from incoming fine transitions at stationarity. -/
def fineReturn : ℚ := ∑ i, ∑ A, M.incoming A i * M.q i A

def coarseReturn : ℚ := ∑ A, ∑ B₁, M.coarseTriple A B₁ A

/-- The signed fine-minus-coarse gap is available even without detailed balance. -/
def returnGap : ℚ := M.fineReturn - M.coarseReturn

def rowDefect : ℚ := ∑ i, M.pi i * ∑ A, (M.e i A)^2

theorem fineReturn_eq_sum_diagonal : M.fineReturn = ∑ A, ∑ B₁, M.fineTriple A B₁ A := by
  simp_rw [fineReturn, M.fineTriple_eq_incoming, sum_fiberwise]
  exact sum_comm

theorem sum_gram_diag_eq_rowDefect : ∑ A, ∑ B₁, M.gram B₁ A A = M.rowDefect := by
  simp_rw [gram, sum_fiberwise]
  rw [sum_comm]
  simp_rw [rowDefect, mul_sum, pow_two, mul_assoc]

/-- The observed stationary return gap equals the squared row defect under detailed balance. -/
theorem returnGap_eq_rowDefect (h : M.DetailedBalance) : M.returnGap = M.rowDefect := by
  rw [returnGap, M.fineReturn_eq_sum_diagonal, coarseReturn, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, M.fineTriple_sub_coarseTriple_eq_gram h]
  exact M.sum_gram_diag_eq_rowDefect

theorem rowDefect_nonneg : 0 ≤ M.rowDefect :=
  sum_nonneg fun i _ => mul_nonneg (M.pi_pos i).le (sum_nonneg fun A _ => sq_nonneg (M.e i A))

theorem returnGap_nonneg (h : M.DetailedBalance) : 0 ≤ M.returnGap := by
  rw [M.returnGap_eq_rowDefect h]
  exact M.rowDefect_nonneg

theorem rowDefect_eq_zero_iff_lumpable : M.rowDefect = 0 ↔ M.Lumpable := by
  constructor
  · intro hz i A
    by_contra h
    have hp : 0 < M.pi i * (M.e i A)^2 := mul_pos (M.pi_pos i) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    have hrow : (M.e i A)^2 ≤ ∑ C, (M.e i C)^2 :=
      single_le_sum (fun C _ => sq_nonneg (M.e i C)) (mem_univ A)
    have htotal : M.pi i * (∑ C, (M.e i C)^2) ≤ M.rowDefect :=
      single_le_sum (fun j _ => mul_nonneg (M.pi_pos j).le
        (sum_nonneg fun C _ => sq_nonneg (M.e j C))) (mem_univ i)
    exact (hp.trans_le ((mul_le_mul_of_nonneg_left hrow (M.pi_pos i).le).trans htotal)).ne' hz
  · intro h
    unfold Lumpable at h
    simp [rowDefect, e, h]

/-- Exact zero for a verified reversible return certifies equality of every visible row. -/
theorem returnGap_eq_zero_iff_lumpable (h : M.DetailedBalance) : M.returnGap = 0 ↔ M.Lumpable := by
  rw [M.returnGap_eq_rowDefect h, M.rowDefect_eq_zero_iff_lumpable]

/-- Total variation of the two-transition stationary visible word distributions. -/
def tripleTV : ℚ := (∑ A, ∑ B₁, ∑ C, |M.fineTriple A B₁ C - M.coarseTriple A B₁ C|) / 2

theorem tripleTV_eq_gram (h : M.DetailedBalance) :
    M.tripleTV = (∑ A, ∑ B₁, ∑ C, |M.gram B₁ A C|) / 2 := by
  simp only [tripleTV, M.fineTriple_sub_coarseTriple_eq_gram h]

end Returns

section Binary

variable (M₂ : Model S (Fin 2))

/-- On two blocks each deviation row is `(u, -u)`, so the signed Gram table gives
exactly the return gap as its total variation. -/
theorem tripleTV_eq_returnGap_binary (h : M₂.DetailedBalance) : M₂.tripleTV = M₂.returnGap := by
  have he (i : S) : M₂.e i 1 = -M₂.e i 0 := by
    have hs := M₂.sum_e i
    rw [Fin.sum_univ_two] at hs
    linarith
  have h01 (A : Fin 2) : M₂.gram A 0 1 = -M₂.gram A 0 0 := by
    simp only [gram, he, mul_neg, sum_neg_distrib]
  have h10 (A : Fin 2) : M₂.gram A 1 0 = -M₂.gram A 0 0 := by
    simp only [gram, he, mul_neg, neg_mul, sum_neg_distrib]
  have h11 (A : Fin 2) : M₂.gram A 1 1 = M₂.gram A 0 0 := by
    simp only [gram, he, mul_neg, neg_mul, neg_neg]
  have hd (A : Fin 2) : 0 ≤ M₂.gram A 0 0 := by
    apply sum_nonneg
    intro i _
    rw [mul_assoc, ← pow_two]
    exact mul_nonneg (M₂.pi_pos i).le (sq_nonneg _)
  have hdiag := M₂.sum_gram_diag_eq_rowDefect
  rw [M₂.tripleTV_eq_gram h, M₂.returnGap_eq_rowDefect h]
  simp only [Fin.sum_univ_two, h01, h10, h11, abs_neg, abs_of_nonneg (hd 0), abs_of_nonneg (hd 1)]
  simp only [Fin.sum_univ_two, h11] at hdiag
  linarith

end Binary

section Validation

variable [Fintype B] [DecidableEq B]

/-- Validate a finite rational input and retain the exact checked data. -/
def ofData? (P : S → S → ℚ) (pi : S → ℚ) (block : S → B) : Option (Model S B) :=
  if h : (∀ A, ∃ i, block i = A) ∧ (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧
      (∀ i, 0 < pi i) ∧ (∑ i, pi i = 1) ∧ (∀ j, ∑ i, pi i * P i j = pi j) then
    some {
      P := P
      pi := pi
      block := block
      block_surjective := h.1
      P_nonneg := h.2.1
      P_sum := h.2.2.1
      pi_pos := h.2.2.2.1
      pi_sum := h.2.2.2.2.1
      stationary := h.2.2.2.2.2
    }
  else none

theorem ofData?_inputs {P : S → S → ℚ} {pi : S → ℚ} {block : S → B} {N : Model S B}
    (h : ofData? P pi block = some N) : N.P = P ∧ N.pi = pi ∧ N.block = block := by
  unfold ofData? at h
  split at h
  · cases Option.some.inj h
    exact ⟨rfl, rfl, rfl⟩
  · contradiction

@[simp] theorem ofData?_self : ofData? M.P M.pi M.block = some M := by
  unfold ofData?
  split
  · rfl
  · rename_i h
    exact (h ⟨M.block_surjective, M.P_nonneg, M.P_sum, M.pi_pos, M.pi_sum, M.stationary⟩).elim

end Validation

end Model

end Max.FiniteReturnLumping
