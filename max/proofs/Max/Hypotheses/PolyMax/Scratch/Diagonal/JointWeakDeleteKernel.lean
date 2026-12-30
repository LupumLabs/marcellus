import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteJet

/-! # Nonzero total charge supplies the three missing field directions

First prescribe all three differences by varying the senders. Then
translate every unit force vector by the same vector. This preserves
the differences and restores the requested total-field derivative.
No extra source beyond these four labels is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteKernel

open Electrostatics JointWeakDeleteTriple JointWeakDeleteJet
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {j : Fin n} {i : Fin 3 ↪ Fin n} {e : Fin 3 → ℝ}

theorem directions (miss : ∀ h, i h ≠ j) (ne : e ≠ 0) (d : Fin 3 → ℝ) :
    ∃ u : Fin n → Space, ∀ h, ⟪u j - u (i h),WithLp.toLp 2 e⟫ = d h := by
  let E : Space := WithLp.toLp 2 e
  have nz : E ≠ 0 := fun eq => ne (congrArg WithLp.ofLp eq)
  have pos := norm_pos_iff.mpr nz
  let c := fun a => -(d a / ‖E‖^2) • E
  refine ⟨Function.extend i c 0,fun a => ?_⟩
  have no : ¬ ∃ h, i h = j := not_exists.mpr miss
  rw [i.injective.extend_apply,Function.extend_apply' _ _ j no,Pi.zero_apply,zero_sub]
  change ⟪-(-(d a / ‖E‖^2) • E),E⟫ = d a
  rw [neg_smul,neg_neg,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact div_mul_cancel₀ _ (by positivity)

theorem full (net : (∑ k, q k) ≠ 0) (miss : ∀ h, i h ≠ j) (ne : e ≠ 0) :
    Function.Surjective (velocity q j i e) := by
  rintro ⟨b,d⟩
  obtain ⟨u,fit⟩ := directions miss ne d
  let v := (∑ k, q k)⁻¹ • (b - ∑ k, q k • u k)
  refine ⟨fun k => u k + v,Prod.ext ?_ ?_⟩
  · change ∑ k, q k • (u k + v) = b
    simp only [smul_add,Finset.sum_add_distrib,← Finset.sum_smul]
    unfold v
    rw [smul_inv_smul₀ net,add_sub_cancel]
  funext k
  change ⟪u j + v - (u (i k) + v),WithLp.toLp 2 e⟫ = d k
  rw [add_sub_add_right_eq_sub,fit]

theorem rank (off : ∀ k, x ≠ p k) (net : (∑ k, q k) ≠ 0)
    (miss : ∀ h, i h ≠ j) (ne : e ≠ 0) :
    Function.Surjective (fderiv ℝ (test j i) ((p,q),x,e)) := by
  intro b
  obtain ⟨u,rfl⟩ := full net miss ne b
  exact effect q j i e off u

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteKernel
