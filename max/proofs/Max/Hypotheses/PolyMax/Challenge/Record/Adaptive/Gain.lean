import Max.Hypotheses.PolyMax.Challenge.Record.Adaptive.Projection
import Max.Hypotheses.PolyMax.Challenge.Record.Threshold
import Max.Hypotheses.PolyMax.Conditioned.Adaptive.Count

/-! # A strict sufficient test for one-bit adaptive conditioning -/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Finset Conditioned
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    {i j : Fin n}

/-- Total inverse-cube mass outside two labels. -/
def remMass (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i j : Fin n) :=
  ∑ k ∈ (univ.erase i).erase j, mass p q x k

private theorem split_sum_pair {E : Type*} [AddCommMonoid E] (ne : i ≠ j) (f : Fin n → E) :
    ∑ k, f k = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
  rw [add_assoc,add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
    add_sum_erase _ _ (mem_univ _)]

theorem slope_decomposition (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (ne : i ≠ j) :
    slope p q x = mass p q x i + mass p q x j + remMass p q x i j := by
  simpa only [Conditioned.slope,remMass,mass,dist_eq_norm] using split_sum_pair ne (mass p q x)

/-- An opposite pair supplies the difference of its masses, with no
angular loss. The remaining terms cost twice their total mass. -/
theorem pair_gain (off : ∀ k, x ≠ p k) (pos : 0 < q i) (neg : q j < 0) (w : Space) :
    (|mass p q x i - mass p q x j| - 2 * remMass p q x i j) * ‖w‖ ≤
      ‖fderiv ℝ (field p q) x w‖ := by
  have ne : i ≠ j := fun eq => (eq ▸ pos : 0 < q j).not_ge neg.le
  let f (k : Fin n) := weight p q x k • radialAction (axis p x k) w
  have unit (k) : ‖axis p x k‖ = 1 := by
    have h := norm_pos_iff.mpr (sub_ne_zero.mpr (off k))
    rw [axis,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h.ne']
  have eq : fderiv ℝ (field p q) x w = ∑ k, f k := by
    rw [fderiv_field off,jacobian_apply]
    refine sum_congr rfl fun k _ => ?_
    have h := dist_ne_zero.mpr (off k)
    dsimp only [f,weight,radialAction,projectOn,axis]
    rw [real_inner_smul_left,smul_sub _ w,smul_smul,smul_smul,smul_smul,← dist_eq_norm]
    congr 2
    field_simp
  have bound : |mass p q x i - mass p q x j| * ‖w‖ ≤ ‖f i + f j‖ := by
    have a : weight p q x i = mass p q x i := by rw [weight,mass,dist_eq_norm,abs_of_pos pos]
    have b : weight p q x j = -mass p q x j := by
      rw [weight,mass,dist_eq_norm,abs_of_neg neg,neg_div,neg_neg]
    dsimp only [f]
    rw [a,b,neg_smul,← sub_eq_add_neg]
    exact opposite_gain (unit i) (unit j) (by unfold mass; positivity) (by unfold mass; positivity) w
  have tail : ‖∑ k ∈ (univ.erase i).erase j, f k‖ ≤ 2 * remMass p q x i j * ‖w‖ := by
    rw [remMass,mul_sum,sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    dsimp only [f]
    rw [norm_smul,weight,Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity :
      0 ≤ dist x (p k)^3),mass,dist_eq_norm,mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (radialAction_le (unit k) w) (by positivity)
  rw [eq,split_sum_pair ne f,sub_mul]
  refine (sub_le_sub bound tail).trans ?_
  simpa using norm_sub_norm_le (f i + f j) (-(∑ k ∈ (univ.erase i).erase j, f k))

/-- Open sufficient condition with an explicit center and annulus ratio. -/
def Ahead (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i j : Fin n) : Prop :=
  0 < q i ∧ q j < 0 ∧ ∃ (l : Fin n) (a : ℝ), 0 < a ∧
    (∀ k, dist (p l) (p k) < a * dist x (p l) ∨ dist x (p l) < a * dist (p l) (p k)) ∧
    a * (mass p q x i + mass p q x j + remMass p q x i j) + 4 * remMass p q x i j <
      2 * |mass p q x i - mass p q x j|

theorem Ahead.adaptive (h : Ahead p q x i j) (hp : Function.Injective p)
    (root : Equilibrium p q x) : Adaptive p q 1 x := by
  obtain ⟨pos,neg,l,a,ha,split,margin⟩ := h
  have ne : i ≠ j := fun eq => (eq ▸ pos : 0 < q j).not_ge neg.le
  have other : ∃ k, p l ≠ p k := by
    by_cases h : l = i
    · exact ⟨j,h.symm ▸ hp.ne ne⟩
    exact ⟨i,hp.ne h⟩
  refine Adaptive.of_split root other ha.le (fun k => (split k).imp le_of_lt le_of_lt) ?_
  intro w
  rw [pow_one,slope_decomposition p q x ne]
  exact (le_trans (by linarith only [mul_le_mul_of_nonneg_right margin.le (norm_nonneg w)])
    (pair_gain root.1 pos neg w))

end
end Max.Hypotheses.PolyMax.Challenge.Record
