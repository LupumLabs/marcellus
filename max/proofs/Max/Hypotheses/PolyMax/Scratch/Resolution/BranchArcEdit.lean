import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcRate

/-! # Three independent ways to break an equilibrium arc

Only the first site moves. Its two spatial velocities are the
tangent and the bend with the appropriate radial components removed.
Their Gram determinant is positive by exactly the scale inequality
already needed for the arc. The last coordinate changes its strength.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcEdit

open Electrostatics BranchArcFrame BranchArcTerms BranchArcRate BranchCircleInverse
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x e v : Space}
  {a b : ℝ}

def change (p : Fin n → Space) (x e v : Space) (a b : ℝ) (u : Space) : Data n :=
  (fun i => if i = 0 then u 0 • (e-a • (x-p 0)) + u 1 • (v-b • (x-p 0)) else 0,
   fun i => if i = 0 then u 2 else 0)

def edit (p : Fin n → Space) (x e v : Space) (a b : ℝ) : Space →L[ℝ] Data n :=
  LinearMap.toContinuousLinearMap {
    toFun := change p x e v a b
    map_add' := by
      intro k w
      ext i
      · simp only [change,Prod.fst_add,Pi.add_apply,PiLp.add_apply]
        split
        · simp [add_smul,add_add_add_comm]
        simp
      by_cases h : i = 0 <;> simp [change,h]
    map_smul' := by
      intro t k
      apply Prod.ext
      · funext i
        simp [change,smul_add,smul_smul]
      funext i
      simp [change]
  }

omit [NeZero n] in
theorem gram (h : Frame p x e v a b) (i : Fin n) :
    let A := e-a • (x-p i)
    let B := v-b • (x-p i)
    ⟪A,A⟫ = 1 ∧ ⟪A,B⟫ = a/2 ∧ ⟪B,B⟫ = b+‖v‖^2 := by
  dsimp
  have he := h.tangent i
  have hv := h.bend i
  rw [real_inner_comm,dist_eq_norm] at he hv
  generalize x-p i = X at *
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq,h.unit,h.ortho]
  rw [real_inner_comm X e,real_inner_comm X v]
  refine ⟨?_,?_,?_⟩
  · linear_combination -a * he
  · linear_combination -b/2 * he - a/2 * hv
  linear_combination -b * hv

theorem test (u y : Space) :
    shift p q x y (edit p x e v a b u) =
      weight p q x 0 * ⟪y,u 0 • (e-a • (x-p 0)) + u 1 • (v-b • (x-p 0))⟫ := by
  unfold shift
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp [edit,change]
  intro i _ ne
  simp [edit,change,ne]

theorem detect (h : Frame p x e v a b) (live : q 0 ≠ 0) {u : Space} (nz : u ≠ 0) :
    ¬ Silent p q x e v a b (edit p x e v a b u) := by
  rintro ⟨val,tg,nm⟩
  let E := e-a • (x-p 0)
  let V := v-b • (x-p 0)
  let Y := u 0 • E + u 1 • V
  have off : offset p q x (edit p x e v a b u) = weight p q x 0 * ⟪x-p 0,Y⟫ := by
    unfold offset
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp [edit,change,Y,E,V]
    intro i _ ne
    simp [edit,change,ne]
  have speed : charge p x (edit p x e v a b u) = u 2 / dist x (p 0) := by
    unfold charge
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp [edit,change]
    intro i _ ne
    simp [edit,change,ne]
  have dist := dist_ne_zero.mpr (BranchArcFrame.off h 0)
  have wt : weight p q x 0 ≠ 0 := div_ne_zero live (pow_ne_zero 3 dist)
  rw [test,off] at tg nm
  have ev : ⟪E,Y⟫ = 0 := by
    apply mul_left_cancel₀ wt
    rw [mul_zero,show E = e-a • (x-p 0) by rfl,inner_sub_left,real_inner_smul_left]
    change weight p q x 0 * ⟪e,Y⟫ = _ at tg
    linear_combination tg
  have vv : ⟪V,Y⟫ = 0 := by
    apply mul_left_cancel₀ wt
    rw [mul_zero,show V = v-b • (x-p 0) by rfl,inner_sub_left,real_inner_smul_left]
    change weight p q x 0 * ⟪v,Y⟫ = _ at nm
    linear_combination nm
  obtain ⟨ee,ef,ff⟩ : ⟪E,E⟫ = 1 ∧ ⟪E,V⟫ = a/2 ∧ ⟪V,V⟫ = b+‖v‖^2 := gram h 0
  simp only [Y,inner_add_right,real_inner_smul_right,real_inner_comm E V,ee,ff] at ev vv
  rw [ef] at ev vv
  have u1 : u 1 = 0 := by
    apply (mul_eq_zero.mp (show (4*(b+‖v‖^2)-a^2)*u 1 = 0 by
      linear_combination 4 * vv - 2*a * ev)).resolve_left (sub_pos.mpr h.positive).ne'
  have u0 : u 0 = 0 := by simpa [u1] using ev
  rw [speed,off] at val
  have u2 : u 2 = 0 := by simpa [Y,u0,u1,dist] using val
  apply nz
  ext i
  fin_cases i <;> simp [u0,u1,u2]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcEdit
