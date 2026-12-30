import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Model
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Site

/-! # The reduced equations on a nonexceptional branch -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace
noncomputable section

namespace Site

variable {e v w X Y : Space} (s : Site e v w X Y)

private theorem norm_form {j : ℝ} {Z : Space}
    (ne : e ≠ 0) (eq : h e v w X Y • Z =
      ‖e‖^2 • v - (‖e‖^2 * r X Y) • w - j • e) :
    (pin e v-r X Y*both e v w) - (r X Y*both e v w-r X Y*r X Y*pin e w)
      - 2*(⟪e,v⟫-r X Y*⟪e,w⟫)*j+j^2 = h e v w X Y ^ 2 * ‖Z‖^2 / ‖e‖^2 := by
  have n := congrArg (fun p => ‖p‖^2) eq
  simp only [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inner_sub_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm e v,real_inner_comm e w] at n
  unfold pin both
  rw [eq_div_iff (by positivity)]
  linear_combination -n

include s

theorem input (nh : h e v w X Y ≠ 0) :
    Input ⟪e,v⟫ (r X Y * ⟪e,w⟫) (pin e v-r X Y*both e v w)
      (r X Y*both e v w-r X Y*r X Y*pin e w) ((ratio X Y)^2)
      (u e v X) (k e w X Y) := by
  have nz := s.ne
  have nx := s.nx
  have ny := s.ny
  have left := norm_form nz s.left
  have right := norm_form nz s.right
  refine ⟨nh,?_,?_,?_,?_⟩
  · rw [left]
    positivity
  · rw [left,right,ratio]
    field_simp
  · have d := congrArg (fun Z => ⟪Z,v⟫) s.left
    simp only [real_inner_smul_left,inner_sub_left,real_inner_comm v w,
      real_inner_self_eq_norm_sq] at d
    rw [left]
    change 3*h e v w X Y * _ = _
    unfold pin both
    rw [show ‖e‖^2*‖v‖^2 - r X Y*(‖e‖^2*⟪v,w⟫)-⟪e,v⟫*k e w X Y =
      h e v w X Y * ⟪X,v⟫ by linear_combination -d]
    unfold u
    field_simp
  · have d := congrArg (fun Z => ⟪Z,w⟫) s.right
    simp only [real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq] at d
    rw [right]
    change 3*h e v w X Y * _ = _
    unfold pin both
    rw [show r X Y*(‖e‖^2*⟪v,w⟫)-r X Y*r X Y*(‖e‖^2*‖w‖^2)-r X Y*⟪e,w⟫*u e v X =
      r X Y * (h e v w X Y * ⟪Y,w⟫) by linear_combination -r X Y * d]
    unfold k u
    field_simp

theorem line (nh : h e v w X Y ≠ 0) :
    let R := eliminant (pin e v) (pin e w) (both e v w) ⟪e,v⟫ ⟪e,w⟫ (ratio X Y)
    R.L * k e w X Y + R.N = 0 ∧ R.E = 0 := by
  have eq := (s.input nh).reduce
  simp only [eliminant,chart,show ratio X Y * ratio X Y = ratio X Y ^ 2 from (sq _).symm]
  exact System.zero eq.1 eq.2

theorem pair (nh : h e v w X Y ≠ 0) :
    Pair (pin e v) (pin e w) (both e v w) ⟪e,v⟫ ⟪e,w⟫ (ratio X Y) (k e w X Y) := by
  have nh' : h (-e) w v Y X ≠ 0 := by
    rw [s.flip_h]
    exact div_ne_zero (neg_ne_zero.mpr nh) s.rp.ne'
  refine ⟨s.pos.ne',(s.line nh).2,?_,(s.line nh).1⟩
  simpa only [pin,both,norm_neg,inner_neg_left,real_inner_comm v w,ratio,inv_div] using
    (s.flip.line nh').2

end Site

end
end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
