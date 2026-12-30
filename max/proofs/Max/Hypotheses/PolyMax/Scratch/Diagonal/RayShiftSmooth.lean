import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftFamily

/-! # Smoothness of all fitted rows at a triple collision

This is a statement about spacing and shift at the fixed origin.
Spatial regularity of a varying equilibrium is unnecessary.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftSmooth

open RayRationalFrame RayShiftNodes RayTripleData RayShiftEven RayShiftFamily
open RayShiftMoment
set_option autoImplicit false
noncomputable section

variable {f : Chart 8} {z : Pair}

theorem ratio (h : Fixed f) (l : Token 8) :
    ContDiffAt ℝ 2 (fun z : Pair => RayShiftNodes.rate (p z.2) f l 0) z := by
  unfold RayShiftNodes.rate
  split_ifs
  · exact (ContDiffAt.dist ℝ contDiffAt_const (site l.1) (off z.2 l.1)).div
      (width h l.1) (RayShiftFrame.positive (fitted h z.2).pos _).ne'
  exact contDiffAt_const

theorem value (h : Fixed f) (sm : RayShiftFrame.Small z.1) (l : Token 8) :
    ContDiffAt ℝ 2 (fun z : Pair => node (p z.2) f z.1 l 0) z :=
  contDiffAt_const.sub (((ratio h l).div (factor h l.1)
    (fpos (fitted h z.2).pos sm _).ne').pow 2)

theorem row (h : Fixed f) (sm : RayShiftFrame.Small z.1) (k : Fin 3) (l : Token 8) :
    ContDiffAt ℝ 2 (fun z : Pair => coeff (p z.2) (q z.2) f z.1 k l 0) z :=
  contDiffAt_const.mul (((charge l.1).mul
    ((contDiffAt_piLp 2).mp (contDiffAt_const.sub (site l.1)) k)).div
      (((factor h l.1).mul (width h l.1)).pow 3)
      (pow_ne_zero _ (spos (fitted h z.2).pos sm _).ne'))

theorem smooth (h : Fixed f) (sm : RayShiftFrame.Small z.1) (r : RayShiftPivot.Label 8) :
    ContDiffAt ℝ 2 (fun z : Pair => RayShiftPivot.entry (p z.2) (q z.2) f z.1 r 0) z := by
  rcases r with k|r
  · simp only [RayShiftPivot.entry,RayShiftAnchor.anchor]
    apply ContDiffAt.sum
    intro i _
    exact ((charge i).mul ((contDiffAt_piLp 2).mp
      (contDiffAt_const.sub (site i)) k)).div ((width h i).pow 3)
        (pow_ne_zero _ (RayShiftFrame.positive (fitted h z.2).pos i).ne')
  simp only [RayShiftPivot.entry,moment,RaySeriesPower.term]
  apply ContDiffAt.sum
  intro l _
  exact (row h sm r.1 l).mul ((value h sm l).pow _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftSmooth
