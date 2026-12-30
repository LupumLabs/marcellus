import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreePopulation
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalVolume

/-! # The visible cofactor detects the signed slope

If a unit normal is perpendicular to the actual transfer,
only the other two Cramer columns remain. This estimate
does not require the spatial derivative to be invertible.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeCofactor

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open JointThreeNormal JointThreeBend
open JointThreeProjection JointThreeError JointThreeGap
open JointMixedRegularTest (tol)
open SignSpread.EventModel JointMixedSliceMap JointOrderSpread JointSignalVolume
open JointWeakDeleteMerge (merge)
open JointOrderScale (Visible)
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}
  {k l : Axis} {i j : Fin n} {m : ℕ}

omit [NeZero n] in
private theorem two {A : Mat} (ne : l ≠ k)
    (hi : ∀ a b, |A a b| ≤ 4*s) (hv : ‖v‖ ≤ 1) (hN : ‖N‖ = 1) :
    |read (replace k A v) l N| ≤ 24*s := by
  let f (u : Axis) := if u = l ∨ u = k then (1:ℝ) else 4*s
  rw [read_eq]
  refine (JointOrderPivot.columns f ?_).trans_eq ?_
  · intro a b
    simp only [replace,Matrix.updateCol_apply,f]
    split_ifs <;> grind [coord_le]
  dsimp only [f]
  fin_cases k <;> fin_cases l <;> try exact (ne rfl).elim
  all_goals norm_num [Axis,Fin.ext_iff]; ring

omit [NeZero n] in
theorem column (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (a b : Axis) :
    J p q x (axis b) a = JointMixedLinear.J p q x a b := by
  refine Eq.trans ?_ (SignSpread.EventPhysical.entries off q a b)
  simp [J,axis,SignSpread.EventPhysical.coeff,SignSpread.EventPhysical.basis,
    LinearMap.toMatrix_apply]

omit [NeZero n] in
theorem determinant (off : ∀ i, x ≠ p i) (sp : 0 < slope p q x)
    (hv : ‖v‖ ≤ 1) (hN : ‖N‖ = 1) (zero : ⟪N,v⟫ = 0)
    (nn : 0 ≤ R) (bound : ∀ w : Space, ‖w‖ = 1 →
      |⟪N,J p q x w⟫| ≤ R*slope p q x) (k : Axis) :
    |read (JointMixedLinear.J p q x) k v| ≤ 72*R*slope p q x^2 := by
  let u (b : Axis) := if b = k then v else J p q x (axis b)
  have eq : cols u = replace k (JointMixedLinear.J p q x) v := by
    ext a b
    simp only [cols,Matrix.of_apply,u,replace,Matrix.updateCol_apply]
    split
    · rfl
    exact column off q a b
  have h := congrArg (fun z => ⟪N,z⟫) (cramer u N)
  simp only [real_inner_smul_right,inner_sum,real_inner_self_eq_norm_sq,hN,one_pow,mul_one] at h
  rw [read_eq,← eq,h]
  have one (a) : |read (cols u) a N * ⟪N,u a⟫| ≤
      24*slope p q x*(R*slope p q x) := by
    by_cases ha : a = k
    · rw [show u a = v by simp [u,ha],zero,mul_zero,abs_zero]
      positivity
    rw [abs_mul,eq,show u a = J p q x (axis a) by simp [u,ha]]
    exact mul_le_mul (two ha (JointMixedLinear.size off q) hv hN)
      (bound _ (by simp [axis])) (abs_nonneg _) (by positivity)
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun a _ => one a).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring))

theorem readout (h : Model ι p q Q x δ) {a : Fin 3} (hN : ‖N‖ = 1)
    (z : ∀ b, b ≠ a → ⟪ray p x (ι b),N⟫ = 0) (hv : ‖v‖ ≤ 1) (zero : ⟪N,v⟫ = 0)
    (seen : tol m*slope p q x^2 ≤ |read (JointMixedLinear.J p q x) k v|) :
    tol m ≤ 72*(|total ι p q Q x|+7*δ) := by
  have nn := h.nonneg
  apply le_of_mul_le_mul_right _ (pow_pos h.sp 2)
  refine seen.trans (determinant h.root.1 h.sp hv hN zero (by positivity) ?_ k)
  intro w hw
  have le := response h hN z w
  rw [hw,mul_one,abs_sub_comm] at le
  have s := (abs_sub_abs_le_abs_sub _ _).trans le
  rw [abs_div,abs_of_pos h.sp,abs_mul] at s
  rw [← div_le_iff₀ h.sp]
  linarith only [s,mul_le_of_le_one_right (abs_nonneg (total ι p q Q x)) (cosine hN hw)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeCofactor
