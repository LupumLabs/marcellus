import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusJet
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Spatial polynomial dimensions

A fourth exponent absorbs the unused degree. The resulting exact
rank formula controls both one partial derivative and the common
ideal of two relatively prime equations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDimension

open HeightApolloniusJet MvPolynomial Module Finset

set_option autoImplicit false
noncomputable section

abbrev Low (n : ℕ) := restrictTotalDegree (Fin 3) ℝ n

def indices (n : ℕ) : Set (Fin 3 →₀ ℕ) := {s | (s.sum fun _ k => k) ≤ n}

def level (n : ℕ) := (univ : Finset (Fin 4)).finsuppAntidiag n

theorem small {s : Fin 3 →₀ ℕ} {n : ℕ} : s ∈ indices n ↔ s 0 + s 1 + s 2 ≤ n := by
  change (s.sum fun _ k => k) ≤ n ↔ _
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_three]

theorem full {s : Fin 4 →₀ ℕ} {n : ℕ} :
    s ∈ level n ↔ s 0 + s 1 + s 2 + s 3 = n := by
  simp [level,Fin.sum_univ_four]

def slack (n : ℕ) : indices n ≃ level n where
  toFun s := ⟨Finsupp.equivFunOnFinite.symm
    ![s.val 0,s.val 1,s.val 2,n-(s.val 0+s.val 1+s.val 2)],by
      have le := small.mp s.property
      simp [full]
      omega⟩
  invFun s := ⟨Finsupp.equivFunOnFinite.symm ![s.val 0,s.val 1,s.val 2],by
    have eq := full.mp s.property
    simp [small]
    omega⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv s := by
    have eq := full.mp s.property
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
    omega

theorem dimension (n : ℕ) : 6 * finrank ℝ (Low n) = (n+1)*(n+2)*(n+3) := by
  have size : finrank ℝ (Low n) = Nat.card (indices n) :=
    finrank_eq_nat_card_basis (basisRestrictSupport ℝ (indices n))
  rw [size,Nat.card_congr (slack n),Nat.card_eq_fintype_card,Fintype.card_coe,
    level,card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_fin,
    show 4+n-1 = n+3 by omega,Nat.choose_symm_add]
  have h := Nat.ascFactorial_eq_factorial_mul_choose n 3
  norm_num [Nat.ascFactorial,Nat.factorial] at h
  linarith only [h]

theorem mixed (n d e : ℕ) :
    finrank ℝ (Low (n+d+e)) + finrank ℝ (Low n) ≤
      finrank ℝ (Low (n+d)) + finrank ℝ (Low (n+e)) + d*e*(n+d+e+2) := by
  linarith only [dimension n,dimension (n+d),dimension (n+e),dimension (n+d+e),
    Nat.zero_le (d*e*(d+e))]

theorem drop (n : ℕ) :
    finrank ℝ (Low (2*n)) + n*(2*n+1+2) < finrank ℝ (Low (2*n+1)) := by
  linarith only [dimension (2*n),dimension (2*n+1),Nat.zero_le n]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDimension
