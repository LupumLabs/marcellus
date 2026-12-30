import Max.Hypotheses.PolyMax.Projective.Level.Transport
import Mathlib.LinearAlgebra.Lagrange

/-! # Weights and values at distinct nodes

Weights that kill the first powers cannot be supported on as few nodes.
A monic polynomial of degree below the number of nodes is determined by
its node values up to a common factor.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {Q R : ℝ[X]}

/-- Weights that kill the first d powers and are supported on at most d
distinct nodes vanish. -/
theorem vanish {t u : Fin n → ℝ} (inj : Function.Injective t)
    (rows : ∀ m < d, ∑ j, u j * t j ^ m = 0) {S : Finset (Fin n)} (card : S.card ≤ d)
    (off : ∀ j ∉ S, u j = 0) : u = 0 := by
  funext i
  by_cases hi : i ∈ S
  swap
  · exact off i hi
  have deg : (Lagrange.nodal (S.erase i) t).natDegree < d := by
    rw [Lagrange.natDegree_nodal,card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  have test : ∑ j, u j * (Lagrange.nodal (S.erase i) t).eval (t j) = 0 := by
    rw [sum_eval t u _ deg]
    exact sum_eq_zero fun m hm => by rw [rows m (mem_range.mp hm),mul_zero]
  have single : ∑ j, u j * (Lagrange.nodal (S.erase i) t).eval (t j) =
      u i * (Lagrange.nodal (S.erase i) t).eval (t i) := by
    refine sum_eq_single i (fun j _ ne => ?_) fun h => absurd (mem_univ i) h
    by_cases hj : j ∈ S
    · rw [Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨ne,hj⟩),mul_zero]
    · rw [off j hj,zero_mul]
  have ne : (Lagrange.nodal (S.erase i) t).eval (t i) ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun l hl => inj.ne (ne_of_mem_erase hl).symm
  rw [single] at test
  exact (mul_eq_zero.mp test).resolve_right ne

/-- Monic polynomials of the same degree, less than the number of distinct
nodes, are equal when their node values are proportional. -/
theorem eq_of_proportional {t : Fin n → ℝ} (inj : Function.Injective t)
    (mQ : Q.Monic) (mR : R.Monic) (same : Q.natDegree = R.natDegree) (small : R.natDegree < n)
    {κ : ℝ} (val : ∀ j, Q.eval (t j) = κ * R.eval (t j)) : Q = R := by
  have bound : (R.natDegree : WithBot ℕ) < (n : WithBot ℕ) := by exact_mod_cast small
  have zero : Q - C κ * R = 0 := by
    refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := univ) (v := t)
      inj.injOn ?_ fun j _ => ?_
    · rw [card_univ,Fintype.card_fin]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt degree_le_natDegree (same ▸ bound)
      · refine lt_of_le_of_lt ((degree_mul_le _ _).trans ?_) bound
        exact (add_le_add degree_C_le degree_le_natDegree).trans (zero_add _).le
    · rw [eval_sub,eval_mul,eval_C,val j,sub_self]
  have eq := sub_eq_zero.mp zero
  have lQ : Q.coeff R.natDegree = 1 := by
    rw [← same]
    exact mQ.coeff_natDegree
  have lead := congrArg (fun P => P.coeff R.natDegree) eq
  simp only [coeff_C_mul,lQ,mR.coeff_natDegree,mul_one] at lead
  rw [eq,← lead,C_1,one_mul]

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
