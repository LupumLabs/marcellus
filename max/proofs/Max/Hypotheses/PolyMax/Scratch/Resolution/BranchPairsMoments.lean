import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A signed packet for each polynomial coefficient

At integer nodes 0,…,m the j-th coefficients of the Lagrange
polynomials reproduce the j-th power and annihilate all the other
powers through degree m. The top packet is live at every label.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsMoments

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {m : ℕ}

abbrev Idx (m : ℕ) := Fin (m+1)

def node (i : Idx m) : ℝ := i.val

def weight (j : ℕ) (i : Idx m) : ℝ :=
  (Lagrange.basis univ node i).coeff j

theorem inj (m : ℕ) : Function.Injective (node (m := m)) := by
  intro i j eq
  apply Fin.ext
  unfold node at eq
  exact_mod_cast eq

theorem top (i : Idx m) : weight m i ≠ 0 := by
  have d : (Lagrange.basis univ node i).natDegree = m := by
    simpa [Idx] using Lagrange.natDegree_basis (inj m).injOn (mem_univ i)
  have h := leadingCoeff_ne_zero.mpr (Lagrange.basis_ne_zero (inj m).injOn (mem_univ i))
  simpa only [leadingCoeff,d,weight] using h

theorem powers (j : ℕ) {k : ℕ} (hk : k ≤ m) :
    ∑ i : Idx m, weight j i * node i ^ k = if j = k then 1 else 0 := by
  have deg : (X^k : ℝ[X]).degree < ↑(univ : Finset (Idx m)).card := by
    rw [degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hk
  have eq := congrArg (fun f : ℝ[X] => f.coeff j) (Lagrange.eq_interpolate (inj m).injOn deg)
  simp only [coeff_X_pow,Lagrange.interpolate_apply,Polynomial.finsetSum_coeff,
    coeff_C_mul,eval_pow,eval_X] at eq
  simpa only [weight,mul_comm] using eq.symm

theorem zero (mp : 0 < m) : ∑ i : Idx m, weight m i = 0 := by
  simpa [mp.ne'] using powers m (show 0 ≤ m from Nat.zero_le _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsMoments
