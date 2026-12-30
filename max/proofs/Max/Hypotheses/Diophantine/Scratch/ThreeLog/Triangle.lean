import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Filtration
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Intervals

/-! # The dimension of polynomials on the rational plane

Index monomials by total degree and first exponent. Doubling the triangular number
keeps the later dimension comparison free of truncated division.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Triangle

open MvPolynomial Module Filtration

set_option autoImplicit false
noncomputable section

abbrev Point := ℚ × ℚ

abbrev Low (n : ℕ) := restrictTotalDegree (Fin 2) ℚ n

def indices (n : ℕ) : Set (Fin 2 →₀ ℕ) := {s | (s.sum fun _ k => k) ≤ n}

theorem degree_pair (s : Fin 2 →₀ ℕ) : (s.sum fun _ k => k) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

def pair (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b]

theorem pair_fst (a b : ℕ) : pair a b 0 = a := by simp [pair]

theorem pair_snd (a b : ℕ) : pair a b 1 = b := by simp [pair]

/-- For a given total degree i, the first exponent can be any number from 0 to i. -/
def enumerate (n : ℕ) : indices n ≃ Σ i : Fin (n + 1), Fin (i.val + 1) where
  toFun s :=
    ⟨⟨s.1 0 + s.1 1, Nat.lt_succ_of_le ((degree_pair s.1) ▸ s.2)⟩,
      ⟨s.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun i := ⟨pair i.2 (i.1.val - i.2.val), by
    change (_ : Fin 2 →₀ ℕ).sum (fun _ k => k) ≤ n
    rw [degree_pair, pair_fst, pair_snd]
    omega⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [pair_fst, pair_snd]
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    simp [pair_fst, pair_snd, Nat.add_sub_of_le (Nat.le_of_lt_succ hj)]
    exact (Fin.heq_ext_iff (by simp [pair_fst, pair_snd, Nat.add_sub_of_le
      (Nat.le_of_lt_succ hj)])).mpr rfl

theorem dimension (n : ℕ) :
    2 * finrank ℚ (Low n) = (n + 1) * (n + 2) := by
  have h : finrank ℚ (Low n) = Nat.card (indices n) :=
    finrank_eq_nat_card_basis (basisRestrictSupport ℚ (indices n))
  rw [h, Nat.card_congr (enumerate n), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1), Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, Finset.card_range, mul_one]
  have e := Finset.sum_range_id_mul_two (n + 1)
  rw [Nat.add_sub_cancel] at e
  nlinarith

theorem count (n d e : ℕ) :
    finrank ℚ (Low (n + d + e)) + finrank ℚ (Low n) =
      finrank ℚ (Low (n + d)) + finrank ℚ (Low (n + e)) + d * e := by
  nlinarith only [dimension n, dimension (n + d), dimension (n + e), dimension (n + d + e)]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Triangle
