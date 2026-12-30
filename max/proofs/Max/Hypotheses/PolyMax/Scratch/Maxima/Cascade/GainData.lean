import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Frame
import Max.Hypotheses.PolyMax.Challenge.Maximum

/-! # Varying a field derivative while keeping a prescribed equilibrium

Use the force contributions vᵢ themselves as vector parameters, and
write the signed inverse-cube weight as aᵢ‖vᵢ‖². The equilibrium test
is linear and the spatial Jacobian is polynomial in these parameters.
Only the reconstruction of physical data requires nonzero entries.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainData

open Electrostatics Challenge Filter Topology Limit
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {a : Fin n → ℝ} {v : Fin n → Space}

def wt (a : Fin n → ℝ) (v : Fin n → Space) (i : Fin n) := a i * ⟪v i,v i⟫

def sites (x : Space) (a : Fin n → ℝ) (v : Fin n → Space) (i : Fin n) :=
  x - (wt a v i)⁻¹ • v i

def load (x : Space) (a : Fin n → ℝ) (v : Fin n → Space) (i : Fin n) :=
  wt a v i * dist x (sites x a v i)^3

def action (a : Fin n → ℝ) (v : Fin n → Space) (z : Space) :=
  ∑ i, (wt a v i • z - (3 * a i * ⟪v i,z⟫) • v i)

theorem off (h : ∀ i, wt a v i ≠ 0) (x : Space) (i : Fin n) : x ≠ sites x a v i := by
  have nz : v i ≠ 0 := by
    intro e
    exact h i (by simp [wt,e])
  rw [← sub_ne_zero,sites,sub_sub_cancel]
  exact smul_ne_zero (inv_ne_zero (h i)) nz

theorem root (h : ∀ i, wt a v i ≠ 0) (zero : ∑ i, v i = 0) (x : Space) :
    Equilibrium (sites x a v) (load x a v) x := by
  refine ⟨off h x,?_⟩
  apply Eq.trans _ zero
  apply Finset.sum_congr rfl
  intro i _
  have d := pow_ne_zero 3 (dist_ne_zero.mpr (off h x i))
  rw [weight,load,mul_div_cancel_right₀ _ d,sites,sub_sub_cancel,smul_inv_smul₀ (h i)]

theorem jac (h : ∀ i, wt a v i ≠ 0) (x : Space) :
    ⇑(linear (sites x a v) (load x a v) x) = action a v := by
  funext z
  rw [linear,fderiv_field (off h x),jacobian_apply,action]
  apply Finset.sum_congr rfl
  intro i _
  have d := dist_ne_zero.mpr (off h x i)
  have sub : x - sites x a v i = (wt a v i)⁻¹ • v i := sub_sub_cancel _ _
  have eq : dist x (sites x a v i)^2 * wt a v i = (a i)⁻¹ := by
    have u := left_ne_zero_of_mul (h i)
    rw [dist_eq_norm,sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
      ← real_inner_self_eq_norm_sq]
    have e : ⟪v i,v i⟫ ≠ 0 := right_ne_zero_of_mul (h i)
    unfold wt
    field_simp
  rw [load,mul_div_cancel_right₀ _ (pow_ne_zero _ d),sub,real_inner_smul_left,smul_smul]
  congr 2
  have nz := h i
  have u := left_ne_zero_of_mul (h i)
  field_simp
  field_simp at eq
  grind

theorem represent (off : ∀ i, x ≠ p i) (live : ∀ i, q i ≠ 0) (zero : field p q x = 0) :
    ∃ a v, (∀ i, wt a v i ≠ 0) ∧ (∑ i, v i = 0) ∧ sites x a v = p ∧ load x a v = q := by
  let v (i : Fin n) := weight p q x i • (x-p i)
  let a (i : Fin n) := weight p q x i / ⟪v i,v i⟫
  have u (i) : weight p q x i ≠ 0 :=
    div_ne_zero (live i) (pow_ne_zero _ (dist_ne_zero.mpr (off i)))
  have b (i) : wt a v i = weight p q x i := by
    have ne : v i ≠ 0 := smul_ne_zero (u i) (sub_ne_zero.mpr (off i))
    exact div_mul_cancel₀ _ (mt inner_self_eq_zero.mp ne)
  have pos : sites x a v = p := by
    funext i
    rw [sites,b,show v i = weight p q x i • (x-p i) from rfl,inv_smul_smul₀ (u i),sub_sub_cancel]
  refine ⟨a,v,fun i => (b i).trans_ne (u i),zero,pos,?_⟩
  funext i
  rw [load,b,pos,weight,div_mul_cancel₀ _ (pow_ne_zero _ (dist_ne_zero.mpr (off i)))]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.GainData
