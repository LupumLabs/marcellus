import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftEven
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTriple

/-! # Fitted charts along the balanced-triple family

All nearest choices are independent of the spacing, through and
across zero. The anchor distance at the anchor is identically zero.
Every other distance to an anchor stays positive even when two of the
remote labels collide. Thus the shifted frame is twice differentiable
jointly in spacing and shift.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftFamily

open RayRationalFrame RayShiftFrame RayTripleData RayShiftEven
set_option autoImplicit false
noncomputable section

variable {δ γ : ℝ} {f : Chart 8} {z : Pair}

def Fixed (f : Chart 8) := Fits (p 0) f 0

theorem same (h : Fits (p δ) f 0) (γ : ℝ) : p γ f.1 = p δ f.1 := by
  rcases RayTripleAnchor.cone h with a|a <;> rw [a] <;> simp [p]

theorem fitted (h : Fits (p δ) f 0) (γ : ℝ) : Fits (p γ) f 0 := by
  have e := same h γ
  have k : height (p γ) f 0 = height (p δ) f 0 := by rw [height,height,e]
  refine ⟨k.trans_gt h.pos,fun j => ?_,?_,?_,?_⟩
  · rw [e,RayTripleData.distance]
    refine le_trans (b := (1:ℝ)) ?_ (RayTripleData.lower ..)
    rcases RayTripleAnchor.cone h with a|a <;> rw [a] <;> simp [r]
  · rw [k,e]; exact h.lower
  · rw [k,e]; exact h.upper
  · intro j
    rw [e,k]
    exact h.accept j

theorem site (i : Fin 8) : ContDiffAt ℝ 2 (fun z : Pair => p z.2 i) z := by
  rw [contDiffAt_piLp]
  intro k
  fin_cases i <;> fin_cases k <;> norm_num [p,v,a,Matrix.cons_val_two] <;> fun_prop

theorem charge (i : Fin 8) : ContDiffAt ℝ 2 (fun z : Pair => q z.2 i) z := by
  fin_cases i <;> simp [q] <;> fun_prop

theorem away (h : Fixed f) (i : Fin 8) (ne : i ≠ f.1) (δ : ℝ) :
    p δ f.1 ≠ p δ i := by
  by_cases hj : 2 ≤ i.val
  · exact dist_pos.mp ((Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 5)).trans_le
      (sub_nonneg.mp (RayTripleAnchor.near_anchor (δ := δ) (RayTripleAnchor.cone h) hj).1))
  have near : i = 0 ∨ i = 1 := by omega
  intro e
  have t := congrArg (fun w : Space => w 2) e
  rcases RayTripleAnchor.cone h with a0|a0 <;> rcases near with e'|e'
  all_goals first
    | exact ne (e'.trans a0.symm)
    | norm_num [a0,e',p,a,Matrix.cons_val_two] at t

theorem along (h : Fixed f) (i : Fin 8) :
    ContDiffAt ℝ 2 (fun z : Pair => D (p z.2) f i) z := by
  by_cases e : i = f.1
  · simp only [D,e,dist_self]
    exact contDiffAt_const
  exact ContDiffAt.dist ℝ (site f.1) (site i) (away h i e z.2)

theorem high (f : Chart 8) :
    ContDiffAt ℝ 2 (fun z : Pair => height (p z.2) f 0) z :=
  contDiffAt_const.mul ((contDiffAt_piLp 2).mp (contDiffAt_const.sub (site f.1)) _)

theorem width (h : Fixed f) (i : Fin 8) :
    ContDiffAt ℝ 2 (fun z : Pair => H (p z.2) f i 0) z :=
  (along h i).add (contDiffAt_const.mul (high f))

theorem radial (h : Fixed f) (i : Fin 8) :
    ContDiffAt ℝ 2 (fun z : Pair => RayShiftFrame.radial (p z.2) f i 0) z := by
  unfold RayShiftFrame.radial RayShiftRadial.code RayShiftRadial.part
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro k _
  refine (along h i).div (((along h i).add (along h k)).add (high f)) ?_
  exact (add_pos_of_nonneg_of_pos (add_nonneg (d0 ..) (d0 ..)) (fitted h z.2).pos).ne'

theorem coordinate (h : Fixed f) (i : Fin 8) (k : Fin 3) :
    ContDiffAt ℝ 2 (fun z : Pair => axis (p z.2) f i k 0) z :=
  ((contDiffAt_piLp 2).mp ((site i).sub (site f.1)) _).div (width h i)
    (RayShiftFrame.positive (fitted h z.2).pos i).ne'

theorem factor (h : Fixed f) (i : Fin 8) :
    ContDiffAt ℝ 2 (fun z : Pair => RayShiftFrame.factor (p z.2) f z.1 i 0) z := by
  have a : ContDiffAt ℝ 2 (fun z : Pair => z.1) z := by fun_prop
  exact contDiffAt_const.add (a.mul ((radial h i).add (a.mul ((coordinate h i 0).add
    (a.mul ((coordinate h i 1).add (a.mul (coordinate h i 2))))))))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftFamily
