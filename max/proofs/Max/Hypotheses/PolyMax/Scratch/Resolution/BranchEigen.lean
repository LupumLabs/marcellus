import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPhysical

/-! # A single tested eigenvector suffices regardless of its eigenvalue

If the eigenvector is weak the fold estimate applies. Otherwise the
transverse gain combines with the axial eigenvalue to give gain on all
of space. In either case the entire component contains at most two roots.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchEigen

open Electrostatics Conditioned Component SplitScale BranchCone BranchPhysical Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n M L W j : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}

/-- A unit eigenvector of the physical field derivative at the test point. -/
def Axis (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) : Prop :=
  ‖e‖ = 1 ∧ ∃ r : ℝ, fderiv ℝ (field p q) x e = r • e

variable [NeZero n]

/-- An equilibrium with either a first-order gain estimate or one tested weak direction. -/
def Protected (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (L W : ℕ) : Prop :=
  Equilibrium p q x ∧ (Gain p q x (L+2*W+34) ∨
    ∃ e, Weak p q x e (L+2*W+31) ∧ Test p q x e L W)

private theorem orthogonal {u v : Space} (h : ⟪u,v⟫ = 0) :
    ‖u‖ ≤ ‖u+v‖ ∧ ‖v‖ ≤ ‖u+v‖ := by
  have eq := norm_add_sq_real u v
  rw [h,mul_zero,add_zero] at eq
  constructor <;> nlinarith [norm_nonneg (u+v),sq_nonneg ‖u‖,sq_nonneg ‖v‖]

omit [NeZero n] in
theorem gain (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (axis : Axis p q x e)
    (t : Transverse p q x e L) (le : L ≤ M) (strong : ¬ Weak p q x e M) :
    Gain p q x (M+3) := by
  obtain ⟨un,r,eig⟩ := axis
  have high : slope p q x ≤ 4*(2:ℝ)^M * ‖fderiv ℝ (field p q) x e‖ :=
    le_of_not_gt (fun low => strong ⟨un,low⟩)
  intro v
  let D := fderiv ℝ (field p q) x
  let u := perp e v
  let a := ⟪e,v⟫
  have eq : u + a • e = v := sub_add_cancel _ _
  have orth : ⟪D u,D (a • e)⟫ = 0 := by
    rw [map_smul,real_inner_smul_right]
    unfold D
    rw [eig,real_inner_smul_right,symmetric_fderiv_field off q,eig,real_inner_smul_right,
      real_inner_comm e u,show ⟪e,u⟫ = 0 from projection un v]
    ring
  have le2 := orthogonal orth
  rw [← map_add,eq] at le2
  have axisle : slope p q x * ‖a • e‖ ≤ 4*(2:ℝ)^M * ‖D v‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left le2.2 (by positivity))
    rw [map_smul,norm_smul,norm_smul,un,mul_one]
    exact (mul_le_mul_of_nonneg_right high (norm_nonneg a)).trans_eq (by unfold D; ring)
  have tray : slope p q x * ‖u‖ ≤ (2:ℝ)^M * ‖D v‖ :=
    (t u (projection un v)).trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) le)
      le2.1 (norm_nonneg _) (by positivity))
  have tri := norm_add_le u (a • e)
  rw [eq] at tri
  apply (mul_le_mul_of_nonneg_left tri (slope_pos live off).le).trans
  rw [pow_add]
  unfold D at axisle tray
  linarith only [axisle,tray,show 0 ≤ (2:ℝ)^M * ‖fderiv ℝ (field p q) x v‖ by positivity]

theorem tested (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (axis : Axis p q x e) (test : Test p q x e L W) : Protected p q x L W := by
  refine ⟨root,?_⟩
  by_cases h : Weak p q x e (L+2*W+31)
  · exact Or.inr ⟨e,h,test⟩
  exact Or.inl (gain (M := L+2*W+31) live root.1 axis test.1 (by omega) h)


theorem count (live : ∃ i, q i ≠ 0) (h : Protected p q x L W) (fine : 2*L+4*W+86 ≤ 2^j) :
    (cluster p q x j).encard ≤ 2 := by
  obtain ⟨root,g | ⟨e,w,t⟩⟩ := h
  · have res : SlopeResolved p q (L+2*W+34) x := ⟨root,g⟩
    have f : tau j ≤ ((2:ℝ)^(2*(L+2*W+34)+17))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have sub : cluster p q x j ⊆ {x} := by
      rintro y ⟨hy,ry⟩
      exact Barrier.isolated res live (Component.positive _) f hy ry
    exact (encard_le_encard sub).trans (by rw [encard_singleton]; norm_num)
  exact component live root w t fine

/-- There is no lower bound on the eigenvalue in this statement. -/
theorem eigen (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (axis : Axis p q x e) (test : Test p q x e L W) (fine : 2*L+4*W+86 ≤ 2^j) :
    (cluster p q x j).encard ≤ 2 :=
  count live (tested live root axis test) fine

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchEigen
