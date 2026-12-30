import Max.Hypotheses.PolyMax.Sheet.Monic.Jacobian
import Max.Hypotheses.PolyMax.Sheet.Monic.Proper
import Max.Hypotheses.PolyMax.Sheet.Monic.Transfer
import Max.Hypotheses.PolyMax.Sheet.Orientation
import Max.Hypotheses.PolyMax.Sheet.Reference

/-! # Signed discrepancy after adjoining the reference distances

The test block can change with the detector. Each time we transport
the same simple real sample, preserving the signs of its Jacobians.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Monic

open Bidegree (jacobian)
open Orthant (strict strict_mul)

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
    {E : Finset (Fin n)} {t : ℝ}

private theorem sign_eq {a b : ℝ} {s : Signs n}
    (parity : b = ∏ k : Relative.Ratio j, polarity (s k.val)) (pos : 0 < a * b) :
    b = strict a := by
  have sq : b ^ 2 = 1 := by
    rw [parity,← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    cases s i.val <;> norm_num [polarity]
  rcases sq_eq_one_iff.mp sq with rfl | rfl
  · exact (if_pos (show 0 < a by simpa using pos)).symm
  exact (if_neg (show ¬ 0 < a by linarith)).symm

theorem discrepancy {J : Type} [Fintype J] {z : J → Relative.Point j} {χ : J → ℝ}
    (ht : 0 < t) (hj : j ∉ E) (big : n ≤ L * E.card)
    (inj : Function.Injective z)
    (all : ∀ u, Relative.system p q j t u = 0 ↔ u ∈ Set.range z)
    (reg : ∀ i, Function.Bijective (fderiv ℝ (Relative.system p q j t) (z i)))
    (graph : ∀ i, ∃ s x, s j = true ∧ z i = Relative.lift p j t s x ∧
      χ i = ∏ k : Relative.Ratio j, polarity (s k.val)) :
    Reference.Discrepancy j E (fun i => encode p j E t (z i)) χ
      ((K L * 2^n * n^2 * (n.sqrt+1) : ℕ) : ℝ) := by
  intro P degP nzP
  obtain ⟨H,degH,hH⟩ := transport p E t (Orientation.degree p q j t)
  let y i := encode p j E t (z i)
  let A i := H (y i) * (jacobian (system p q j E t) (y i)).det
  have root (i) := (all _).mpr (Set.mem_range_self i)
  have cmp (i) := comparison ht E (root i) (reg i)
  have pos (i) : 0 < A i * χ i := by
    unfold A y
    rw [mul_right_comm,(cmp i).2,hH,mul_right_comm _ (χ i),mul_assoc,mul_assoc]
    refine mul_pos (pow_pos (product_pos (distances ht (root i))) _) ?_
    obtain ⟨s,x,_,e,c⟩ := graph i
    have simple := reg i
    rw [e] at simple
    rw [← mul_assoc,e,c]
    exact Orientation.signed ht simple
  have nz (i) : A i ≠ 0 := left_ne_zero_of_mul (pos i).ne'
  have size : Fintype.card (Ref j E) ≤ n := by
    simpa using Fintype.card_le_of_injective (fun i : Ref j E => i.val.val)
      (Subtype.val_injective.comp Subtype.val_injective)
  have deg : H * P ∈ block j E (100*n+100,27) := by
    refine Bidegree.mono ?_ (Bidegree.mul degH degP)
    refine ⟨?_,le_rfl⟩
    simp only [Prod.fst_add]
    omega
  have disc := signed_bound hj big (system_degrees p q j E t) (bounded p q j E ht)
    deg (injective ht inj root) (roots ht all) (fun i => (cmp i).1)
    (fun i => mul_ne_zero (left_ne_zero_of_mul (nz i)) (nzP i))
  convert disc using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨s,_,_,_,c⟩ := graph i
  rw [sign_eq c (pos i),← strict_mul (nz i) (nzP i),Pi.mul_apply,mul_right_comm _ (P _)]
  rfl

end
end Max.Hypotheses.PolyMax.Sheet.Monic
