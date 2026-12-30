import Max.Hypotheses.PolyMax.Projective.Generic.Recover
import Mathlib.LinearAlgebra.Lagrange

/-! # Barycentric interpolation for prescribed simple row zeros

The coefficients are a product over the prescribed zeros divided by the
nodal derivative. Lagrange interpolation gives one vanishing row per
factor. The pivot calculation rules out extra rows and repeated roots.
-/

namespace Max.Hypotheses.PolyMax.Projective.Endpoint

open Finset Generic
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {d w : Fin (n+1) → ℝ} {S : Finset ℂ}

def divisor (d : Fin (n+1) → ℝ) (j : Fin (n+1)) : ℝ :=
  ∏ k ∈ univ.erase j, (d j - d k)

theorem divisor_ne (hd : Function.Injective d) (j : Fin (n+1)) :
    divisor d j ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hk => sub_ne_zero.mpr fun h => (mem_erase.mp hk).1 (hd h).symm

open Polynomial in
private theorem interpolate (hd : Function.Injective d) {T : Finset ℂ} (size : T.card < n) :
    ∑ j, (∏ z ∈ T, form (d j) z) / (divisor d j : ℂ) = 0 := by
  let P : ℂ[X] := ∏ z ∈ T, (1 + C z * X)
  have deg : P.natDegree < n := by
    apply lt_of_le_of_lt _ size
    refine le_trans (natDegree_prod_le T _) ?_
    refine le_trans (sum_le_sum (g := fun _ => 1) ?_) (by simp)
    intro z _
    exact le_trans (natDegree_add_le _ _)
      (max_le (by simp) ((natDegree_C_mul_le _ X).trans (by simp)))
  have small : P.degree < ((univ : Finset (Fin (n+1))).card : WithBot ℕ) := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast (show P.natDegree < n+1 by omega)
  have inj : Function.Injective (fun j => (d j : ℂ)) :=
    fun _ _ h => hd (Complex.ofReal_injective h)
  have eq := Lagrange.coeff_eq_sum (s := univ) inj.injOn small
  rw [card_univ,Fintype.card_fin,Nat.add_sub_cancel,coeff_eq_zero_of_natDegree_lt deg] at eq
  simpa only [P,eval_prod,eval_add,eval_one,eval_mul,eval_C,eval_X,form,divisor,
    Complex.ofReal_prod,Complex.ofReal_sub,mul_comm] using eq.symm

/-- When the supplied list has size n, every listed root is simple and
there are no others anywhere in the affine chart. -/
theorem exact_roots (hd : Function.Injective d) (size : S.card = n)
    (off : ∀ z ∈ S, ∀ j, form (d j) z ≠ 0) (nw : w 0 ≠ 0)
    {a : ℝ} (formula : ∀ j, (w j : ℂ) = a * (∏ z ∈ S, form (d j) z) / divisor d j) :
    (∀ z, z ∈ S ↔ Root d w z) ∧ (∀ z ∈ S, cross d w z z ≠ 0) := by
  have roots (z) (hz : z ∈ S) : Root d w z := by
    refine ⟨off z hz,?_⟩
    have eq := interpolate hd (T := S.erase z)
      (by rw [card_erase_of_mem hz,← size]; have := card_pos.mpr ⟨z,hz⟩; omega)
    unfold row
    calc
      _ = (a:ℂ) * (∑ j, (∏ u ∈ S.erase z, form (d j) u) / divisor d j) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [formula,← prod_erase_mul S _ hz]
        field_simp [off z hz j,divisor_ne hd j]
      _ = 0 := by rw [eq,mul_zero]
  have impossible (v : ℂ) (hv : Root d w v) (rep : v ∈ S → cross d w v v = 0) : False := by
    have eq := recover_eq (B := univ) (t := w) hd roots hv rep
      (by rw [card_univ,Fintype.card_fin,size]) (fun _ _ => rfl)
    exact nw (by simpa [recover] using (congrFun eq 0).symm)
  refine ⟨fun z => ⟨roots z, fun h => ?_⟩, fun z hz h => impossible z (roots z hz) (fun _ => h)⟩
  by_contra bad
  exact impossible z h (fun hz => (bad hz).elim)

end
end Max.Hypotheses.PolyMax.Projective.Endpoint
