import Max.Hypotheses.PolyMax.Scratch.Diagonal.Roots
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! # Robust rank certificates and local covers

On regular roots the exact off-diagonal entries vanish. A separated
approximation suffices if each row's total absolute error is smaller
than the magnitude of the exact diagonal entry. Even pointwise error
control at the inverse proposed rank is enough, by testing k+1 rows.
Only pairs in one cluster need to satisfy the estimate when summing a
cover. Multipliers may vanish anywhere away from the diagonal on roots.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Approximate

open Finset Electrostatics Secant Separation Roots

set_option autoImplicit false
noncomputable section

variable {I J : Type*} {k : ℕ} {A : J → J → ℝ}

theorem rows [Fintype J] [DecidableEq J] (h : Fits k A) {d : J → ℝ}
    (err : ∀ i, ∑ j, |A i j - Matrix.diagonal d i j| < |d i|) :
    Fintype.card J ≤ k := by
  have live : (Matrix.of A).det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    simp only [Matrix.of_apply,Real.norm_eq_abs]
    have e := err i
    rw [← add_sum_erase _ _ (mem_univ i),Matrix.diagonal_apply_eq] at e
    have eq : ∑ j ∈ univ.erase i, |A i j - Matrix.diagonal d i j| =
        ∑ j ∈ univ.erase i, |A i j| := by
      refine sum_congr rfl fun j hj => ?_
      rw [Matrix.diagonal_apply_ne _ (mem_erase.mp hj).1.symm,sub_zero]
    rw [eq,abs_sub_comm] at e
    linarith [abs_sub_abs_le_abs_sub (d i) (A i i)]
  have rank := Matrix.rank_of_isUnit (Matrix.of A)
    (by rwa [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero])
  rw [← rank]
  exact matrix h id id

/-- Uniform pointwise test independent of the unknown sample size. -/
theorem entries [Fintype J] [DecidableEq J] (h : Fits k A) {d : J → ℝ}
    (err : ∀ i j, (k+1 : ℝ) * |A i j - Matrix.diagonal d i j| < |d i|) :
    Fintype.card J ≤ k := by
  by_contra! lt
  let e : Fin (k+1) ↪ J := (Fin.castLEEmb lt).trans (Fintype.equivFin J).symm.toEmbedding
  have bad : Fintype.card (Fin (k+1)) ≤ k := by
    apply rows (precomp h e e) (d := d ∘ e)
    intro i
    have strict := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin (k+1)))
      (fun j _ => err (e i) (e j))
    rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at strict
    simp only [Matrix.diagonal_apply,EmbeddingLike.apply_eq_iff_eq,
      Nat.cast_add,Nat.cast_one] at strict
    simp only [Matrix.diagonal_apply,Function.comp_apply]
    exact lt_of_mul_lt_mul_left strict (by positivity)
  simp at bad

variable [Fintype I] [Fintype J] {p : I → Space} {q : I → ℝ} {x : J → Space}

/-- Pairwise determinant approximation on a sample. Each regular
diagonal entry may have its own scale. -/
def Within (p : I → Space) (q : I → ℝ) (x : J → Space) (k : ℕ) : Prop :=
  ∃ W A : J → J → ℝ, Fits k A ∧
    ∀ i j, (k+1 : ℝ) * |A i j - W i j * (B p q (x i) (x j)).det| <
      |W i i * (fderiv ℝ (field p q) (x i)).det|

theorem count (inj : Function.Injective x) (roots : ∀ j, Equilibrium p q (x j))
    (h : Within p q x k) : Fintype.card J ≤ k := by
  classical
  obtain ⟨W,A,fit,err⟩ := h
  apply entries fit (d := fun i => W i i * (fderiv ℝ (field p q) (x i)).det)
  rw [← Roots.diagonal inj roots W]
  exact err

theorem restrict (inj : Function.Injective x) (roots : ∀ j, Nondegenerate p q (x j))
    {W : J → J → ℝ} (live : ∀ j, W j j ≠ 0)
    (fit : Fits k (fun i j => W i j * (B p q (x i) (x j)).det)) :
    Fintype.card J ≤ k := by
  rw [← Roots.rank inj roots live]
  exact matrix fit id id

theorem clusters {C : Type*} [Fintype C] (c : J → C) (b : C → ℕ)
    (inj : Function.Injective x) (roots : ∀ j, Equilibrium p q (x j))
    (h : ∀ t, Within p q (fun j : {j // c j = t} => x j.val) (b t)) :
    Fintype.card J ≤ ∑ t, b t := by
  classical
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv c),Fintype.card_sigma]
  exact sum_le_sum fun t _ => count (inj.comp Subtype.val_injective)
    (fun j => roots j.val) (h t)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Approximate
