import Max.Hypotheses.PolyMax.Projective.Moments.Bound

/-! # Choosing coefficients in a prescribed sign pattern -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial Endpoint
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α : ℝ} {Q : ℝ[X]}

private theorem annihilator (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) :
    ∃ v : Fin (n+1) → ℝ, (∀ j, 0 < c j * v j) ∧ ∀ k < 2*budget c, ∑ j, v j * t j^k = 0 := by
  let g := fun j => ∏ i ∈ gaps c, test (offsets t) i j
  let P : ℝ[X] := ∏ i ∈ gaps c, (1 + (X - C (t 0)) * C (middle (offsets t) i))
  have ev (j) : P.eval (t j) = g j := by
    simp only [P,g,test,offsets,eval_prod,eval_add,eval_one,eval_mul,eval_sub,eval_X,eval_C]
  have g0 : g 0 = 1 := by simp [g,test]
  have alt := alternating (offsets_strict ht) (offsets_zero t) nz
  let B := c 0 * divisor t 0
  refine ⟨fun j => B * g j / divisor t j, signed_scale ht nz g0 alt,?_⟩
  intro k hk
  have sz : (gaps c).card + 2*budget c ≤ n := by
    have count := card_filter_add_card_filter_not (s := Finset.univ) fun i : Fin n =>
      c i.castSucc * c i.succ < 0
    rw [card_univ,Fintype.card_fin] at count
    unfold gaps budget
    omega
  have deg : (P * X^k).natDegree < n := by
    have small : P.natDegree ≤ (gaps c).card := by
      refine (natDegree_prod_le _ _).trans ?_
      refine le_trans (sum_le_sum (g := fun _ => 1) ?_) (by simp)
      intro i _
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_mul_C_le _ _).trans (by simp)
    refine (natDegree_mul_le).trans_lt ?_
    rw [natDegree_X_pow]
    omega
  have low : (P * X^k).degree < ((Finset.univ : Finset (Fin (n+1))).card : WithBot ℕ) := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast (show (P * X^k).natDegree < n+1 by omega)
  have eq := Lagrange.coeff_eq_sum (s := Finset.univ) ht.injective.injOn low
  rw [card_univ,Fintype.card_fin,Nat.add_sub_cancel,coeff_eq_zero_of_natDegree_lt deg] at eq
  simp only [eval_mul,eval_pow,eval_X,ev] at eq
  rw [show (0 : ℝ) = B * 0 by simp,eq,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold divisor
  ring

/-- With fixed nodes and signs, every positive monic polynomial within
the sign-change budget occurs for some magnitudes. -/
theorem prescribe (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : a ≤ budget c)
    (monic : Q.Monic) (size : Q.natDegree = 2*a) (pos : ∀ v, 0 < Q.eval v) (α : ℝ) :
    ∃ c', (∀ j, 0 < c j * c' j) ∧ Q ∈ solutions t c' α a := by
  obtain ⟨v,same,van⟩ := annihilator ht nz
  refine ⟨fun j => v j * Q.eval (t j)^α,fun j => ?_,monic,size,pos,?_⟩
  · rw [← mul_assoc]
    exact mul_pos (same j) (Real.rpow_pos_of_pos (pos _) _)
  intro k hk
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (van k (by omega))
  rw [mul_right_comm,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (pos _) _).ne']

theorem same_budget {v : Fin (n+1) → ℝ} (same : ∀ j, 0 < c j * v j) :
    budget c = budget v := by
  have eq (i : Fin n) : c i.castSucc * c i.succ < 0 ↔ v i.castSucc * v i.succ < 0 := by
    have h := mul_pos (same i.castSucc) (same i.succ)
    rw [mul_mul_mul_comm] at h
    rcases mul_pos_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact iff_of_false h₁.not_gt h₂.not_gt
    exact iff_of_true h₁ h₂
  simp only [budget,eq]

theorem required (ht : StrictMono t) (nz : ∀ j, c j ≠ 0)
    (sol : Q ∈ solutions t c α a) : a ≤ budget c := by
  obtain ⟨monic,size,pos,mom⟩ := sol
  let v := fun j => c j / (Q.eval (t j))^α * Q.eval (t j)
  have same (j) : 0 < c j * v j := by
    unfold v
    rw [← mul_assoc,← mul_div_assoc]
    exact mul_pos (div_pos (mul_self_pos.mpr (nz _)) (Real.rpow_pos_of_pos (pos _) _)) (pos _)
  have hv : Q ∈ solutions t v 1 a := by
    refine ⟨monic,size,pos,fun k hk => ?_⟩
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (mom k hk)
    simp only [v,Real.rpow_one]
    rw [mul_right_comm,mul_div_cancel_right₀ _ (pos _).ne',div_mul_eq_mul_div]
  have le := bound ht (fun j => right_ne_zero_of_mul (same j).ne') le_rfl a
  rw [← same_budget same] at le
  by_contra! lt
  rw [Nat.choose_eq_zero_of_lt lt,Nat.cast_zero,nonpos_iff_eq_zero,Set.encard_eq_zero] at le
  exact Set.notMem_empty Q (le ▸ hv)

theorem realizable_iff (ht : StrictMono t) (nz : ∀ j, c j ≠ 0)
    (monic : Q.Monic) (size : Q.natDegree = 2*a) (pos : ∀ v, 0 < Q.eval v) (α : ℝ) :
    (∃ c', (∀ j, 0 < c j * c' j) ∧ Q ∈ solutions t c' α a) ↔ a ≤ budget c := by
  refine ⟨?_,fun h => prescribe ht nz h monic size pos α⟩
  rintro ⟨v,same,sol⟩
  rw [same_budget same]
  exact required ht (fun j => right_ne_zero_of_mul (same j).ne') sol

end
end Max.Hypotheses.PolyMax.Projective.Moments
