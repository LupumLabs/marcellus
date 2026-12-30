import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeSource
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreePlane

/-! # Scale the force balance by the largest of three distances

The same estimate at the original gap controls the weighted
component in the normal direction. The normal may be taken
perpendicular to any designated two source rays.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBalance

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

variable (h : Model ι p q Q x δ)
include h

theorem balance (hv : ‖v‖ = 1) :
    |∑ i, coeff ι p q Q x i * (⟪ray p x (ι i),v⟫ * dist x (p (ι i)))| ≤ δ*gap p x := by
  have eq (j) : ⟪ray p x j,v⟫ * dist x (p j) = ⟪x-p j,v⟫ := by
    have hd := dist_pos.mpr (h.root.1 j)
    rw [ray,NormedSpace.normalize,real_inner_smul_left,← dist_eq_norm]
    field_simp
  simp_rw [eq]
  rw [h.evaluate (fun j => ⟪x-p j,v⟫),show action p Q x (slope p q x)
      (fun j => ⟪x-p j,v⟫) = ⟪field p Q x,v⟫ / slope p q x by
    simp only [action,field,sum_inner,real_inner_smul_left,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  rw [abs_div,abs_of_pos h.sp,div_le_iff₀ h.sp,mul_assoc]
  exact (dot' hv _).trans h.force

theorem scaled {D : ℝ} (far : gap p x ≤ D) (hv : ‖v‖ = 1) :
    |∑ i, coeff ι p q Q x i * (⟪ray p x (ι i),v⟫ * (dist x (p (ι i))/D))| ≤ δ := by
  simp only [← mul_div_assoc,← Finset.sum_div]
  have pd := (gap_pos h.root.1).trans_le far
  rw [abs_div,abs_of_pos pd,div_le_iff₀ pd]
  exact (balance h hv).trans (mul_le_mul_of_nonneg_left far h.nonneg)

omit h [NeZero n] in
theorem normal (ι : Fin 3 ↪ Fin n) (p : Fin n → Space) (x : Space) (k : Fin 3) :
    ∃ N : Space, ‖N‖ = 1 ∧ ∀ i, i ≠ k → ⟪ray p x (ι i),N⟫ = 0 := by
  let u (j : Fin 3) := ray p x (ι j)
  fin_cases k
  · obtain ⟨v,hv,a,b⟩ := JointThreePlane.perp (u 1) (u 2)
    exact ⟨v,hv,fun i hi => by fin_cases i; exact (hi rfl).elim; exact a; exact b⟩
  · obtain ⟨v,hv,a,b⟩ := JointThreePlane.perp (u 0) (u 2)
    exact ⟨v,hv,fun i hi => by fin_cases i; exact a; exact (hi rfl).elim; exact b⟩
  obtain ⟨v,hv,a,b⟩ := JointThreePlane.perp (u 0) (u 1)
  exact ⟨v,hv,fun i hi => by fin_cases i; exact a; exact b; exact (hi rfl).elim⟩

theorem transverse {k : Fin 3} (hN : ‖N‖ = 1)
    (z : ∀ i, i ≠ k → ⟪ray p x (ι i),N⟫ = 0) :
    |coeff ι p q Q x k| * |⟪ray p x (ι k),N⟫| ≤ δ := by
  have le := balance h hN
  rw [Fintype.sum_eq_single k (fun i hi => by rw [z i hi,zero_mul,mul_zero]),
    abs_mul,abs_mul,abs_of_nonneg dist_nonneg,← mul_assoc] at le
  exact le_of_mul_le_mul_right (le.trans (mul_le_mul_of_nonneg_left
    (nearest p x (ι k)) h.nonneg)) (dist_pos.mpr (h.root.1 _))

omit h [NeZero n] in
theorem best (hr : 0 ≤ R) (high : 1 ≤ R * |total ι p q Q x|) :
    ∃ k : Fin 3, 1 ≤ 3*R*|coeff ι p q Q x k| := by
  obtain ⟨k,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |coeff ι p q Q x i|)
    Finset.univ_nonempty
  have h' : |total ι p q Q x| ≤ 3*|coeff ι p q Q x k| :=
    (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_card_nsmul _ _ _ hi).trans_eq (by simp [nsmul_eq_mul]))
  exact ⟨k,high.trans ((mul_le_mul_of_nonneg_left h' hr).trans_eq (by ring))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBalance
