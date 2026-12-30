import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleData

/-! # Distinct active sites and a resolved unit of charge

The triple labels do not collide at any positive spacing. The
outer member at label two has strength one and distance at least
δ from every other site for the small spacings considered here.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleApart

open RayTripleData

set_option autoImplicit false
noncomputable section

variable {δ : ℝ}

set_option maxHeartbeats 800000 in
theorem distinct (dp : 0 < δ) : Function.Injective (p δ) := by
  intro i j e
  have key := congrArg (fun y : Space => (y 0,y 1,y 2)) e
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (norm_num [p,v,a,Matrix.cons_val_two] at key <;> linarith!)

theorem distance (dp : 0 < δ) (small : δ ≤ 1/8) (i : Fin 8) (ne : i ≠ 2) :
    δ ≤ dist (p δ 2) (p δ i) := by
  have coord (j : Fin 3) : δ ≤ |p δ 2 j - p δ i j| → δ ≤ dist (p δ 2) (p δ i) := by
    rw [← Real.dist_eq]
    exact fun h => h.trans (PiLp.dist_apply_le _ _ j)
  fin_cases i
  · apply coord 0
    change δ ≤ |(2:ℝ)-0|
    rw [sub_zero,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  · apply coord 0
    change δ ≤ |(2:ℝ)- -0|
    norm_num
    linarith
  · exact (ne rfl).elim
  · apply coord 1
    change δ ≤ |-δ-0|
    rw [sub_zero,abs_neg,abs_of_pos dp]
  · apply coord 1
    change δ ≤ |-δ-δ|
    rw [abs_of_neg (by linarith : -δ-δ < 0)]
    linarith
  all_goals
    apply coord 0
    change δ ≤ |(2:ℝ)- -2|
    norm_num
    linarith

theorem total (dp : 0 < δ) : (∑ i, q δ i) ≠ 0 := by
  rw [RayTripleData.total]
  positivity

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTripleApart
