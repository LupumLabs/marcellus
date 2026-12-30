import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayAdjugate

/-! # Cofactor projection at a singular trace-free symmetric derivative

The cofactor sends every vector to its kernel projection multiplied by
minus the operator norm squared. This includes the zero derivative and
either orientation of any unit kernel vector.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayKernel

open RayVolume RayAdjugate
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {J : RayAdjugate.End} {e u : Space}

theorem parallel (unit : ‖e‖ = 1) (h : ∀ w, triple u e w = 0) :
    u = ⟪u,e⟫ • e := by
  have a := h (basis 0)
  have b := h (basis 1)
  have c := h (basis 2)
  simp [basis,triple] at a b c
  have eq (i j : Fin 3) : u i * e j = u j * e i := by
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  ext i
  change u i = ⟪u,e⟫ * e i
  have v : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq,unit,one_pow]
  calc
    _ = ⟪e,e⟫ * u i := by rw [v,one_mul]
    _ = _ := by
      simp only [PiLp.inner_apply,Real.inner_apply,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by linear_combination e j * eq i j

theorem project (sym : ∀ v w, ⟪J v,w⟫ = ⟪v,J w⟫) (zero : tr J = 0)
    (unit : ‖e‖ = 1) (kill : J e = 0) (u : Space) :
    action J u = (-(energy J) * ⟪u,e⟫) • e := by
  have h (w) : triple (action J u) e w = 0 := by
    rw [← transfer zero,kill]
    simp [triple]
  have inner : ⟪action J u,e⟫ = -(energy J) * ⟪u,e⟫ := by
    rw [action,inner_sub_left,sym,kill,inner_zero_right,real_inner_smul_left]
    ring
  exact (parallel unit h).trans (by rw [inner])

theorem law (sym : ∀ v w, ⟪J v,w⟫ = ⟪v,J w⟫) (zero : tr J = 0)
    (unit : ‖e‖ = 1) (kill : J e = 0) (u : Space) :
    ‖J u‖^2 = energy J * (‖u‖^2 - ⟪u,e⟫^2) := by
  have h := congrArg (fun z => ⟪u,z⟫) (project sym zero unit kill u)
  simp only [action,inner_sub_right,← sym u (J u),real_inner_self_eq_norm_sq,
    real_inner_smul_right] at h
  linarith only [h]

theorem norm_eq (sym : ∀ v w, ⟪J v,w⟫ = ⟪v,J w⟫) (zero : tr J = 0)
    (unit : ‖e‖ = 1) (kill : J e = 0) : energy J = ‖J‖^2 := by
  by_cases z : J = 0
  · simp [z,energy,tr]
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp z
  have pos : 0 < ‖J v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have eq := law sym zero unit kill (J v)
  rw [sym,kill,inner_zero_right,zero_pow (by decide),sub_zero] at eq
  have nn : 0 ≤ energy J := nonneg_of_mul_nonneg_left (eq ▸ sq_nonneg ‖J (J v)‖) pos
  apply le_antisymm
  · apply le_of_mul_le_mul_right _ pos
    rw [← eq,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm _) 2
  have le : ‖J‖ ≤ Real.sqrt (energy J) := by
    apply J.opNorm_le_bound (Real.sqrt_nonneg _)
    intro w
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt nn,law sym zero unit kill]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) nn
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (Real.sq_sqrt nn)

theorem action_eq (sym : ∀ v w, ⟪J v,w⟫ = ⟪v,J w⟫) (zero : tr J = 0)
    (unit : ‖e‖ = 1) (kill : J e = 0) (u : Space) :
    action J u = (-(‖J‖^2) * ⟪u,e⟫) • e := by
  rw [project sym zero unit kill,norm_eq sym zero unit kill]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayKernel
