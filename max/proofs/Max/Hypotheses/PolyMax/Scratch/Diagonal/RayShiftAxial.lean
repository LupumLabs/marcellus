import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAxial
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftSigned

/-! # Silent unshifted grid position at an actual regular root

At spacing 1+7/3 the rates are both 2/5. With grid variable zero
the two physical nodes therefore agree, and so do the two anchor
nodes. Every positive-order moment vanishes exactly, including all
three anchor readings in the pivot menu. A separating shift is
still available by the common-grid theorem.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftAxial

open JointAxial Electrostatics RayRationalFrame RayShiftFrame RayShiftNodes
open RayShiftAnchor RayShiftMoment RayShiftPivot
set_option autoImplicit false
noncomputable section

def r : ℝ := 7/3
def f : Chart 2 := (0,0,false)

theorem pos : 0 < r := by norm_num [r]

theorem time : height (p r) f 0 = 1 := by
  norm_num [height,RayDial.sign,f,p,e]

theorem legal : Fits (p r) f 0 := by
  have h : dist 0 (p r f.1) = 1 := left r
  refine ⟨by rw [time]; norm_num,?_,by rw [time,h],by rw [time,h]; norm_num,?_⟩
  · intro i
    rw [h]
    fin_cases i
    · exact (left r).symm.le
    exact (by norm_num [r] : (1:ℝ) ≤ r).trans_eq (right pos).symm
  intro k
  exact (RaySeriesScale.axis _ _ _).trans_eq (h.trans time.symm)

theorem high : H (p r) f 0 0 = 5/2 ∧ H (p r) f 1 0 = 35/6 := by
  have eq : D (p r) f 1 = 1+r := apart pos
  have first : D (p r) f 0 = 0 := dist_self _
  rw [H,H,time,first,eq]
  norm_num [r]

theorem pair (b : Bool) : node (p r) f 0 (0,b) 0 = node (p r) f 0 (1,b) 0 := by
  cases b <;> simp only [node,RayShiftNodes.rate,factor,Bool.false_eq_true,if_true,if_false,
    high.1,high.2,left,right pos,zero_mul,add_zero]
  norm_num [r]

theorem silent (j : Row 2) : moment (p r) (q r) f 0 j 0 = 0 := by
  rw [RayShiftTransport.linear,Fin.sum_univ_two]
  simp only [RayShiftDrift.kernel,RayShiftDrift.row,RayShiftDecay.delta,pair,span,
    high.1,high.2,factor,zero_mul,add_zero]
  norm_num [p,q,r,PiLp.smul_apply]
  ring

theorem empty (i : Label 2) : entry (p r) (q r) f 0 i 0 = 0 := by
  rcases i with k|j
  · rw [entry,← RayShiftAnchor.vanish legal (by constructor <;> norm_num : Small 0) silent]
    exact congrArg (fun y : Space => y k) (root pos).1.2
  exact silent j

theorem regression :
    Nondegenerate (p r) (q r) 0 ∧ Fits (p r) f 0 ∧
    (∀ i, entry (p r) (q r) f (RayShiftGrid.point (n := 2) ⟨0,by decide⟩) i 0 = 0) ∧
    ∃ a, Ready (p r) (q r) a 0 ∧ a.1 = f ∧ RayShiftChoice.Chosen (p r) f 0 (shift a) := by
  refine ⟨root pos,legal,?_,RayShiftPivot.select legal
    (RayShiftPivot.injective ?_ ⟨0,by norm_num [q]⟩)⟩
  · simpa [RayShiftGrid.point] using empty
  have ne := dist_pos.mp ((apart pos).symm ▸ show 0 < 1+r from add_pos zero_lt_one pos)
  intro i j eq
  fin_cases i <;> fin_cases j
  · rfl
  · exact (ne eq).elim
  · exact (ne eq.symm).elim
  · rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftAxial
