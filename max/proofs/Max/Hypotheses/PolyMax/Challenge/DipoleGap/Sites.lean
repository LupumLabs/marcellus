import Max.Hypotheses.PolyMax.Challenge.Gaps.Balance
import Max.Hypotheses.PolyMax.Challenge.Transverse.Cover

/-! # Three pairs of opposite unit charges

The inner pair lies on the first axis. The square of outer sites is
raised by one unit to give full affine span. Reflection in the testing
plane negates every charge.
-/

namespace Max.Hypotheses.PolyMax.Challenge.DipoleGap

open Electrostatics Record Gaps Set AffineSubspace

set_option autoImplicit false
noncomputable section

def poles (R : ℝ) : Fin 6 → Space :=
  ![!₂[1,0,0], !₂[-1,0,0], !₂[R,R,1], !₂[-R,R,1], !₂[R,-R,1], !₂[-R,-R,1]]

def signs : Fin 6 → ℝ := ![1,-1,-1,1,1,-1]

def pair : Finset (Fin 6) := {0,1}

variable {R : ℝ} {x : Space} {i j : Fin 6}

theorem signs_abs (i : Fin 6) : |signs i| = 1 := by
  fin_cases i <;> norm_num [signs]

theorem signs_sum : ∑ i, signs i = 0 := by
  rw [Fin.sum_univ_six]
  change (1:ℝ) + -1 + -1 + 1 + 1 + -1 = 0
  norm_num

theorem integral (R : ℕ) : ∃ a : Fin 6 → Fin 3 → ℤ, latticeSite ∘ a = poles R := by
  refine ⟨![![1,0,0], ![-1,0,0], ![R,R,1], ![-(R:ℤ),R,1],
    ![R,-(R:ℤ),1], ![-(R:ℤ),-(R:ℤ),1]],?_⟩
  ext i k
  fin_cases i <;> fin_cases k <;> norm_num [latticeSite,poles]

theorem injective (pos : 0 < R) : Function.Injective (poles R) := by
  intro i j e
  have h := congrArg (fun v : Space => v 0) e
  have u := congrArg (fun v : Space => v 1) e
  fin_cases i <;> fin_cases j <;> simp [poles] at h u ⊢ <;> linarith

theorem span (pos : 0 < R) : affineSpan ℝ (range (poles R)) = ⊤ := by
  let A := affineSpan ℝ (range (poles R))
  have mem (i) : poles R i ∈ A := mem_affineSpan ℝ (mem_range_self i)
  have dir (i j : Fin 6) : poles R i - poles R j ∈ A.direction := vsub_mem_direction (mem i) (mem j)
  refine eq_top_iff.mpr fun x _ => ?_
  let a := (x 0 - 1 - x 2*(R-1)) / 2
  let b := (x 1 - x 2*R) / (2*R)
  have eq : a • (poles R 0-poles R 1) + b • (poles R 2-poles R 4) +
      x 2 • (poles R 2-poles R 0) + poles R 0 = x := by
    ext k
    fin_cases k <;> norm_num [poles,a,b,Matrix.cons_val_two,Matrix.cons_val_four] <;> field_simp <;> first | rfl | ring
  exact eq ▸ (show _ + poles R 0 ∈ A from vadd_mem_of_mem_direction
    (A.direction.add_mem (A.direction.add_mem (A.direction.smul_mem a (dir 0 1))
      (A.direction.smul_mem b (dir 2 4))) (A.direction.smul_mem (x 2) (dir 2 0))) (mem 0))

theorem off (pos : 0 < R) (plane : x 0 = 0) (i : Fin 6) : x ≠ poles R i := by
  rintro rfl
  fin_cases i <;> norm_num [poles,pos.ne'] at plane

theorem pair_iff : i ∈ pair ↔ i = 0 ∨ i = 1 := by simp [pair]

theorem outer_x (pos : 0 < R) (hi : i ∉ pair) : |poles R i 0| = R := by
  fin_cases i <;> norm_num [poles,pair,abs_of_pos pos] at *

theorem outer_y (pos : 0 < R) (hi : i ∉ pair) : |poles R i 1| = R := by
  fin_cases i <;> norm_num [poles,pair,abs_of_pos pos] at *

theorem plane_far (pos : 0 < R) (plane : x 0 = 0) (hi : i ∉ pair) :
    R ≤ ‖x-poles R i‖ := by
  simpa [Real.norm_eq_abs,plane,outer_x pos hi] using (x-poles R i).norm_apply_le 0

theorem pair_far (pos : 0 < R) (hj : j ∈ pair) (hi : i ∉ pair) :
    R ≤ ‖poles R j-poles R i‖ := by
  have zero : poles R j 1 = 0 := by rcases pair_iff.mp hj with rfl|rfl <;> rfl
  simpa [Real.norm_eq_abs,zero,outer_y pos hi] using (poles R j-poles R i).norm_apply_le 1

theorem short (R : ℝ) : ‖poles R 0-poles R 1‖ = 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
  norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,poles,Matrix.cons_val_two]

theorem pair_close (R : ℝ) (hj : j ∈ pair) (hi : i ∈ pair) : ‖poles R j-poles R i‖ ≤ 2 := by
  rcases pair_iff.mp hj with rfl|rfl <;> rcases pair_iff.mp hi with rfl|rfl
  · simp
  · exact (short R).le
  · rw [norm_sub_rev]; exact (short R).le
  · simp

end
end Max.Hypotheses.PolyMax.Challenge.DipoleGap
