import Max.Hypotheses.PolyMax.Bidegree.Arrangement.Geometry
import Max.Hypotheses.PolyMax.Bidegree.Smooth
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Degrees and derivatives of the full product equations -/

namespace Max.Hypotheses.PolyMax.Bidegree.Arrangement

open Finset

set_option autoImplicit false
noncomputable section

open scoped Pointwise

variable {α β ι : Type} [Fintype α] [Fintype β] {D : ι → Degree}
  {t : Label D → ℝ}

/-- Use all factors, independently of the choice giving any one root. -/
def system (t : Label D → ℝ) (z : Point α β) (i : ι) : ℝ :=
  ∏ a, face t i a z

omit [Fintype α] [Fintype β] in
private theorem degree {γ : Type} (V : Submodule ℝ (Form α β)) (u : γ → Form α β)
    (hu : ∀ i, u i ∈ V) (s : Finset γ) : ∏ i ∈ s, u i ∈ V ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,card_empty,pow_zero]
    exact Submodule.one_le.mp le_rfl
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact Submodule.mul_mem_mul (hu i) ih

theorem mem (t : Label D → ℝ) (i : ι) :
    (fun z : Point α β => system t z i) ∈ level α β (D i) := by
  rw [show (fun z : Point α β => system t z i) = ∏ a, face t i a from
    funext fun z => (Finset.prod_apply z _ _).symm,Fintype.prod_sum_type,level]
  apply Submodule.mul_mem_mul
  · convert degree (linear left) (fun a : Fin (D i).1 => face t i (.inl a) : _ → Form α β)
      (fun _ => affine_mem _ _) univ using 2
    simp
  · convert degree (linear right) (fun a : Fin (D i).2 => face t i (.inr a) : _ → Form α β)
      (fun _ => affine_mem _ _) univ using 2
    simp

theorem hit {z : Point α β} {w : Choice D} (hz : ∀ i, face t i (w i) z = 0) :
    system t z = 0 := by
  funext i
  exact prod_eq_zero (mem_univ (w i)) (hz i)

private theorem diff (t : Label D → ℝ) (i : ι) (s : Finset (Slot D i)) :
    Differentiable ℝ (∏ a ∈ s, face t i a : Form α β) := by
  refine prod_induction (face t i) (fun f : Form α β => Differentiable ℝ f)
    (fun _ _ h k => h.mul k) (differentiable_const _) ?_
  intro a _
  unfold face
  split
  · exact (smooth ((xrow _).mem)).differentiable one_ne_zero
  · exact (smooth ((yrow _).mem)).differentiable one_ne_zero

variable [Fintype ι]

/-- In the tangent kernel only the differential of the unique vanishing
factor in each row survives. -/
theorem tangent {z u : Point α β} (hu : fderiv ℝ (system t) z u = 0)
    (i : ι) (a : Slot D i) (ha : face t i a z = 0)
    (only : ∀ b, b ≠ a → face t i b z ≠ 0) :
    fderiv ℝ (face t i a) z u = 0 := by
  let g : Form α β := ∏ b ∈ univ.erase a, face t i b
  have nz : g z ≠ 0 := by
    rw [show g z = _ from Finset.prod_apply _ _ _]
    exact prod_ne_zero_iff.mpr fun b hb => only b (mem_erase.mp hb).1
  have field : DifferentiableAt ℝ (system t) z := by
    exact differentiableAt_pi.mpr fun j => (smooth (mem t j)).differentiable one_ne_zero z
  let π : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hz := π.hasFDerivAt.comp z field.hasFDerivAt
  have eq : π ∘ (system t : Point α β → ι → ℝ) = face t i a * g := by
    funext x
    change (∏ b, face t i b x) = _
    rw [← mul_prod_erase univ _ (mem_univ a),Pi.mul_apply,show g x = _ from prod_apply _ _ _]
  rw [eq] at hz
  have fa : DifferentiableAt ℝ (face t i a) z := by
    have h := diff (α := α) (β := β) t i {a}
    rw [prod_singleton] at h
    exact h z
  have fg : DifferentiableAt ℝ g z := diff t i _ z
  have e := hz.unique (fa.hasFDerivAt.mul fg.hasFDerivAt)
  have du := congrArg (fun F : Point α β →L[ℝ] ℝ => F u) e
  simp only [ContinuousLinearMap.comp_apply,hu,map_zero,ha,zero_smul,zero_add,
    smul_apply,smul_eq_mul] at du
  exact (mul_eq_zero.mp du.symm).resolve_left nz

end
end Max.Hypotheses.PolyMax.Bidegree.Arrangement
