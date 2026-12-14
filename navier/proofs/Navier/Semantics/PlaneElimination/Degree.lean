import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Degree of a resultant in the eliminated-from variable

A bivariate polynomial is `p : R[X][Y]`: outer variable `Y`, coefficients in `R[X]`.
`TotalDegLE p d` says every nonzero coefficient `p.coeff k` has `natDegree + k ≤ d`.

`natDegree_det_add_le`: a square matrix over `R[X]` whose nonzero entries satisfy
`deg (M i j) + r i ≤ c j` has, when its determinant is nonzero, `deg det + ∑ r ≤ ∑ c`.
With `r i = i` on the Sylvester matrix this gives `natDegree_resultant_add_le`:
`deg Res_Y (p, q) + m n ≤ m e + n d` for formal `Y`-degrees `m`, `n` and total degrees
`d`, `e`, hence `natDegree_resultant_le`: `deg Res_Y (p, q) ≤ d e` when `m ≤ d`, `n ≤ e`.
-/

open Polynomial Finset
open scoped Polynomial.Bivariate

namespace Navier.Semantics.PlaneElimination

variable {R : Type*} [CommRing R]

/-- Weighted degree of a determinant. If every nonzero entry has
`deg (M i j) + r i ≤ c j` and the determinant is nonzero, then `deg det + ∑ r ≤ ∑ c`. -/
theorem natDegree_det_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R[X])
    (r c : ι → ℕ) (h : ∀ i j, M i j ≠ 0 → (M i j).natDegree + r i ≤ c j) (hdet : M.det ≠ 0) :
    M.det.natDegree + ∑ i, r i ≤ ∑ j, c j := by
  have key : ∀ σ : Equiv.Perm ι, (∏ i, M (σ i) i) ≠ 0 →
      (∏ i, M (σ i) i).natDegree + ∑ i, r i ≤ ∑ j, c j := by
    intro σ hσ
    have hne : ∀ i, M (σ i) i ≠ 0 := fun i hi => hσ (Finset.prod_eq_zero (mem_univ i) hi)
    calc (∏ i, M (σ i) i).natDegree + ∑ i, r i
        ≤ ∑ i, (M (σ i) i).natDegree + ∑ i, r (σ i) :=
          Nat.add_le_add (natDegree_prod_le _ _) (Equiv.sum_comp σ r).ge
      _ = ∑ i, ((M (σ i) i).natDegree + r (σ i)) := Finset.sum_add_distrib.symm
      _ ≤ ∑ j, c j := Finset.sum_le_sum fun i _ => h _ _ (hne i)
  rw [Matrix.det_apply] at hdet ⊢
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hσ' : (∏ i, M (σ i) i) ≠ 0 := fun h0 => hσ (by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e, h0])
  have hle : ∑ i, r i ≤ ∑ j, c j := le_trans (Nat.le_add_left _ _) (key σ hσ')
  have hdeg : (∑ τ : Equiv.Perm ι, Equiv.Perm.sign τ • ∏ i, M (τ i) i).natDegree ≤
      ∑ j, c j - ∑ i, r i := by
    refine natDegree_sum_le_of_forall_le _ _ fun τ _ => ?_
    have hs : (Equiv.Perm.sign τ • ∏ i, M (τ i) i).natDegree = (∏ i, M (τ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with e | e <;> simp [e]
    rw [hs]
    by_cases hτ : (∏ i, M (τ i) i) = 0
    · simp [hτ]
    · have := key τ hτ
      omega
  omega

/-- Total degree at most `d`: every nonzero coefficient `p.coeff k` has `natDegree + k ≤ d`.
Not the truncated `natDegree ≤ d - k`, which would accept `Y` at `d = 0`. -/
def TotalDegLE (p : R[X][Y]) (d : ℕ) : Prop :=
  ∀ k, p.coeff k ≠ 0 → (p.coeff k).natDegree + k ≤ d

theorem TotalDegLE.natDegree_le {p : R[X][Y]} {d : ℕ} (hp : TotalDegLE p d) (h0 : p ≠ 0) :
    p.natDegree ≤ d :=
  le_trans (Nat.le_add_left _ _) (hp _ (by simpa using h0))

theorem sum_fin_val (k : ℕ) : ∑ i : Fin k, (i : ℕ) = ∑ i ∈ range k, i :=
  Fin.sum_univ_eq_sum_range (fun i => i) k

theorem sum_range_add_id (m n : ℕ) :
    ∑ i ∈ range (m + n), i = ∑ i ∈ range m, i + ∑ i ∈ range n, i + m * n := by
  rw [Finset.sum_range_add, Finset.sum_add_distrib, Finset.sum_const, card_range, smul_eq_mul]
  ring

/-- **Sylvester homogeneity.** For formal `Y`-degrees `m`, `n` and total degrees `d`, `e`, a
nonzero resultant has `deg + m n ≤ m e + n d`. -/
theorem natDegree_resultant_add_le {p q : R[X][Y]} {d e : ℕ} (hp : TotalDegLE p d)
    (hq : TotalDegLE q e) (m n : ℕ) (hres : resultant p q m n ≠ 0) :
    (resultant p q m n).natDegree + m * n ≤ m * e + n * d := by
  have h := natDegree_det_add_le (sylvester p q m n) (fun i => (i : ℕ))
    (fun j => j.addCases (fun j₁ => e + (j₁ : ℕ)) (fun j₁ => d + (j₁ : ℕ))) ?_ hres
  · have hc : ∑ j : Fin (m + n), (j.addCases (fun j₁ => e + (j₁ : ℕ)) (fun j₁ => d + (j₁ : ℕ)) : ℕ)
        = m * e + ∑ i ∈ range m, i + (n * d + ∑ i ∈ range n, i) := by
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib, Finset.sum_const,
        card_univ, Fintype.card_fin, smul_eq_mul, sum_fin_val]
    rw [hc, sum_fin_val, sum_range_add_id] at h
    change (resultant p q m n).natDegree + _ ≤ _ at h
    omega
  · intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
      split_ifs with hi
      · intro hne
        have := hq _ hne
        omega
      · exact fun h0 => absurd rfl h0
    | right j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
      split_ifs with hi
      · intro hne
        have := hp _ hne
        omega
      · exact fun h0 => absurd rfl h0

/-- The resultant in `Y` of polynomials of total degrees at most `d` and `e`, taken at formal
`Y`-degrees `m ≤ d` and `n ≤ e`, has `X`-degree at most `d e`. -/
theorem natDegree_resultant_le {p q : R[X][Y]} {d e : ℕ} (hp : TotalDegLE p d)
    (hq : TotalDegLE q e) {m n : ℕ} (hm : m ≤ d) (hn : n ≤ e) :
    (resultant p q m n).natDegree ≤ d * e := by
  by_cases hres : resultant p q m n = 0
  · simp [hres]
  have h := natDegree_resultant_add_le hp hq m n hres
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  nlinarith [Nat.zero_le (a * b)]

end Navier.Semantics.PlaneElimination

/-- info: 'Navier.Semantics.PlaneElimination.natDegree_det_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.natDegree_det_add_le

/-- info: 'Navier.Semantics.PlaneElimination.natDegree_resultant_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.PlaneElimination.natDegree_resultant_le
