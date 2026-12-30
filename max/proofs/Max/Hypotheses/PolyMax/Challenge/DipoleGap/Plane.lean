import Max.Hypotheses.PolyMax.Challenge.DipoleGap.Sites

/-! # Scalar reduction on the reflection plane -/

namespace Max.Hypotheses.PolyMax.Challenge.DipoleGap

open Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {R : ℝ} {x : Space}

private theorem reflected (plane : x 0 = 0) (a b c : ℝ) :
    ‖x-(!₂[-a,b,c] : Space)‖ = ‖x-(!₂[a,b,c] : Space)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,plane,Matrix.cons_val_two]

theorem same_radius (R : ℝ) (plane : x 0 = 0) :
    ‖x-poles R 1‖ = ‖x-poles R 0‖ := reflected plane 1 0 0

def score (R : ℝ) (x : Space) : ℝ :=
  R * (1/‖x-poles R 2‖^3 - 1/‖x-poles R 4‖^3) - 1/‖x-poles R 0‖^3

theorem score_continuous (pos : 0 < R) (plane : x 0 = 0) : ContinuousAt (score R) x := by
  have each (i : Fin 6) : ContinuousAt (fun y : Space => 1/‖y-poles R i‖^3) x :=
    continuousAt_const.div ((continuousAt_id.sub continuousAt_const).norm.pow 3)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (off pos plane i))))
  exact (continuousAt_const.mul ((each 2).sub (each 4))).sub (each 0)

private theorem cancels (u v w : ℝ) (eq : R*(v-w)-u = 0) :
    u • poles R 0 + (-u) • poles R 1 + (-v) • poles R 2 + v • poles R 3 +
      w • poles R 4 + (-w) • poles R 5 = 0 := by
  change u • (!₂[1,0,0] : Space) + (-u) • (!₂[-1,0,0] : Space) +
      (-v) • (!₂[R,R,1] : Space) + v • (!₂[-R,R,1] : Space) +
      w • (!₂[R,-R,1] : Space) + (-w) • (!₂[-R,-R,1] : Space) = 0
  ext i
  fin_cases i <;> simp
  linarith

theorem exceptional (pos : 0 < R) (plane : x 0 = 0) (zero : score R x = 0) :
    Exceptional (poles R) signs x := by
  have d3 : ‖x-poles R 3‖ = ‖x-poles R 2‖ := reflected plane R R 1
  have d5 : ‖x-poles R 5‖ = ‖x-poles R 4‖ := reflected plane R (-R) 1
  let u := 1/‖x-poles R 0‖^3
  let v := 1/‖x-poles R 2‖^3
  let w := 1/‖x-poles R 4‖^3
  have coeff : weight (poles R) signs x = ![u,-u,-v,v,w,-w] := by
    funext i
    rw [weight,dist_eq_norm]
    fin_cases i
    · rfl
    · change -1/‖x-poles R 1‖^3 = -u
      rw [same_radius R plane]; exact neg_div _ _
    · exact neg_div _ _
    · change 1/‖x-poles R 3‖^3 = v
      rw [d3]
    · rfl
    · change -1/‖x-poles R 5‖^3 = -w
      rw [d5]; exact neg_div _ _
  rw [exceptional_iff,coeff]
  refine ⟨off pos plane,?_,?_⟩
  · rw [Fin.sum_univ_six]
    change u + -u + -v + v + w + -w = 0
    ring
  · rw [Fin.sum_univ_six]
    exact cancels u v w zero

end
end Max.Hypotheses.PolyMax.Challenge.DipoleGap
