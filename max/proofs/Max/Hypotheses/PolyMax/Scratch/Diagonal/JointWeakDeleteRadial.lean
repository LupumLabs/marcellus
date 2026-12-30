import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePencil

/-! # Pin one observation while changing its derivative

Move a chosen label on its own ray from the observation and multiply
its strength by the square of the radius ratio. The force stays fixed,
the label's Jacobian is multiplied by the reciprocal radius ratio.
Only that one observation is pinned.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRadial

open Electrostatics Conditioned.WeakSite Topology Filter Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x z : Space} {u : ℝ}

theorem fixed (b : ℝ) (pos : 0 < u) (nz : z ≠ 0) :
    source (u^2*b) (u • z) = source b z := by
  rw [source,source,norm_smul,Real.norm_eq_abs,abs_of_pos pos,smul_smul]
  congr 1
  have hn := norm_ne_zero_iff.mpr nz
  field_simp

theorem factor (b : ℝ) (pos : 0 < u) (nz : z ≠ 0) :
    derivative (u^2*b) (u • z) = u⁻¹ • derivative b z := by
  ext v : 1
  rw [_root_.smul_apply,derivative_apply,derivative_apply,norm_smul,
    Real.norm_eq_abs,abs_of_pos pos,real_inner_smul_left,smul_sub,
    smul_smul,smul_smul,smul_smul]
  have hn := norm_ne_zero_iff.mpr nz
  congr 2 <;> field_simp

def tune (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x : Space) (u : ℝ) : Path.P n :=
  (Function.update p i (x - u • (x - p i)), Function.update q i (u^2*q i))

theorem safe (off : ∀ k, x ≠ p k) (i : Fin n) (q : Fin n → ℝ) (pos : 0 < u) :
    ∀ k, x ≠ (tune p q i x u).1 k := by
  intro k
  by_cases ki : k = i
  · subst k
    simp only [tune,Function.update_self]
    rw [← sub_ne_zero,sub_sub_cancel]
    exact smul_ne_zero pos.ne' (sub_ne_zero.mpr (off i))
  simpa only [tune,Function.update_of_ne ki] using off k

theorem field_eq (off : ∀ k, x ≠ p k) (i : Fin n) (q : Fin n → ℝ) (pos : 0 < u) :
    field (tune p q i x u).1 (tune p q i x u).2 x = field p q x := by
  simp only [field,weight,dist_eq_norm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases ki : k = i
  · subst k
    simp only [tune,Function.update_self,sub_sub_cancel]
    exact fixed (q i) pos (sub_ne_zero.mpr (off i))
  simp only [tune,Function.update_of_ne ki]

theorem expansion (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    jacobian p q x = ∑ k, derivative (q k) (x-p k) := by
  simp only [jacobian,weight,dist_eq_norm,derivative]

theorem shift (off : ∀ k, x ≠ p k) (i : Fin n) (q : Fin n → ℝ) (pos : 0 < u) :
    fderiv ℝ (field (tune p q i x u).1 (tune p q i x u).2) x =
      fderiv ℝ (field p q) x + (u⁻¹-1) • derivative (q i) (x-p i) := by
  rw [fderiv_field (safe off i q pos),fderiv_field off,expansion,expansion,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k => derivative (q k) (x-p k)) (Finset.mem_univ i)]
  have rest :
      (∑ k ∈ Finset.univ.erase i,
        derivative ((tune p q i x u).2 k) (x-(tune p q i x u).1 k)) =
      ∑ k ∈ Finset.univ.erase i, derivative (q k) (x-p k) :=
    Finset.sum_congr rfl fun k hk => by
      simp only [tune,Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [rest]
  simp only [tune,Function.update_self,sub_sub_cancel,factor (q i) pos
    (sub_ne_zero.mpr (off i))]
  ext v : 1
  simp only [_root_.add_apply,_root_.smul_apply,sub_smul,one_smul]
  abel

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRadial
