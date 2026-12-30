import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleData
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentField

/-! # A matching transport at linear cost

Each triple uses two edges of length δ with nearer distance two.
The residual consists entirely of the two nearest sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTriplePlan

open Conditioned RayTripleData RaySignedPlan RaySignedPair RayMomentField

set_option autoImplicit false
noncomputable section

variable {δ : ℝ}

def T : Plan 8 4 := ⟨![2,4,5,7], ![3,3,6,6], fun _ => 1⟩

def u (δ : ℝ) : Fin 8 → ℝ := ![δ^4,δ^4,0,0,0,0,0,0]

theorem charges (δ : ℝ) : add (u δ) T = q δ := by
  funext i
  simp only [add,Fin.sum_univ_four]
  fin_cases i <;>
    norm_num [u,q,T,Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff]

theorem rest (δ : ℝ) : slope (p δ) (u δ) 0 = 2 * δ^4 := by
  rw [Conditioned.slope]
  simp [RayTripleData.distance,Fin.sum_univ_succ,r,u,abs_of_nonneg (show 0 ≤ δ^4 by positivity)]
  ring

theorem span (x : ℝ) : dist (v x) (v 0) = |x| := by
  rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (v x - v 0)),EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  norm_num [v,sq_abs,Matrix.cons_val_two,Real.sqrt_sq_eq_abs]

theorem length (dp : 0 < δ) (j : Fin 4) : dist (p δ (T.left j)) (p δ (T.right j)) = δ := by
  fin_cases j
  · change dist (v (-δ)) (v 0) = δ
    rw [span,abs_neg,abs_of_pos dp]
  · change dist (v δ) (v 0) = δ
    rw [span,abs_of_pos dp]
  · change dist (-v (-δ)) (-v 0) = δ
    rw [dist_neg_neg,span,abs_neg,abs_of_pos dp]
  · change dist (-v δ) (-v 0) = δ
    rw [dist_neg_neg,span,abs_of_pos dp]

theorem scale (δ : ℝ) (j : Fin 4) :
    radius 0 (p δ (T.left j)) (p δ (T.right j)) = 2 := by
  rw [RaySignedPair.radius,RayTripleData.distance,RayTripleData.distance]
  fin_cases j <;> exact min_eq_right (positive δ)

theorem price (dp : 0 < δ) : edges (p δ) T 0 3 = δ/4 := by
  simp only [edges,length dp,scale,Fin.sum_univ_four]
  norm_num [T]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTriplePlan
