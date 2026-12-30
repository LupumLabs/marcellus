import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeDefects

/-! # Project the physical data on one common plane

Choose the omitted normal equation using the largest of
three normalized weights. This step uses the signed slope
margin. There is no site cross product in the denominator.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeProjection

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open JointThreeNormal JointThreeBend
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

variable (h : Model ι p q Q x δ)
include h

theorem choose (hr : 0 ≤ R) (high : 1 ≤ R * |total ι p q Q x|)
    (he : ‖e‖ = 1) (weak : ‖J p q x e‖ ≤ δ*slope p q x) :
    ∃ f : Space, ‖f‖ = 1 ∧ ⟪e,f⟫ = 0 ∧ ∀ i,
      let u := ray p x (ι i)
      |⟪u,e⟫^2+⟪u,f⟫^2-1| ≤ 19*R*δ ∧
        ∀ a : Space, ⟪e,a⟫ = 0 → |⟪u,a⟫ - ⟪f,a⟫*⟪u,f⟫| ≤ 19*R*δ*‖a‖ := by
  obtain ⟨k,large⟩ := best hr high
  obtain ⟨N,hN,z⟩ := normal ι p x k
  have low := weak_normal h hN z hr high he weak
  have small (i) : |⟪ray p x (ι i),N⟫| ≤ 3*R*δ := by
    by_cases hi : i = k
    · subst i
      apply (le_mul_of_one_le_left (abs_nonneg _) large).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (transverse h hN z) (by positivity)
    rw [z i hi,abs_zero]
    exact mul_nonneg (by positivity) h.nonneg
  obtain ⟨f,hf,ef,test⟩ := JointThreePlane.plane he hN
  refine ⟨f,hf,ef,fun i => ?_⟩
  obtain ⟨u,v⟩ := test _ (unit h.root.1 (ι i))
  have fee : |⟪ray p x (ι i),N⟫| + 2*|⟪e,N⟫| ≤ 19*R*δ := by
    linarith only [small i,low]
  exact ⟨u.trans fee,fun a ha => (v a ha).trans
    (mul_le_mul_of_nonneg_right fee (norm_nonneg _))⟩

theorem lengths :
    ∃ (W : Fin 3 → ℝ) (ρ : ℝ), 1 ≤ ∑ i, W i^2 ∧ (∀ i, |W i| ≤ 1) ∧ |ρ| ≤ 1 ∧
      (∀ i, short p x (ι i)*W i = ρ) ∧ ∀ v : Space, ‖v‖ = 1 →
        |∑ i, coeff ι p q Q x i * (⟪ray p x (ι i),v⟫ * W i)| ≤ δ := by
  let d (i) := dist x (p (ι i))
  obtain ⟨k,_,top⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have pos (i) : 0 < d i := dist_pos.mpr (h.root.1 _)
  let W (i) := d i / d k
  refine ⟨W,short p x (ι k),?_,?_,radius h.root.1 _,?_,fun _ hv =>
    scaled h (nearest p x (ι k)) hv⟩
  · have le := Finset.single_le_sum (f := fun i => W i^2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ k)
    rwa [show W k = 1 from div_self (pos k).ne',one_pow] at le
  · intro i
    rw [show W i = _ from rfl,abs_of_pos (div_pos (pos i) (pos k)),div_le_one (pos k)]
    exact top i (Finset.mem_univ i)
  intro i
  change gap p x / d i * (d i / d k) = gap p x / d k
  rw [← mul_div_assoc,div_mul_cancel₀ _ (pos i).ne']

omit h in
theorem local_site (off : ∀ i, x ≠ p i) (near : ∃ i, dist x (p (ι i)) ≤ R*gap p x) :
    1 ≤ R^2 * ∑ i, short p x (ι i)^2 := by
  obtain ⟨i,hi⟩ := near
  have le : 1 ≤ R*short p x (ι i) := by
    rw [short,← mul_div_assoc,one_le_div (dist_pos.mpr (off _))]
    exact hi
  apply le_trans ((one_le_pow₀ le).trans_eq (mul_pow _ _ 2))
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun j _ => sq_nonneg (short p x (ι j))) (Finset.mem_univ i)) (sq_nonneg _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeProjection
