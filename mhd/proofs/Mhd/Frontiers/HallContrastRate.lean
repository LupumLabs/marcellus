import Mhd.Frontiers.HallContrastBlocks

/-! Rational bounds on finite-rate transitions at contrasts 13/25 and 113/215.
A tangent to each negative square gives an affine necessary test. -/

namespace Mhd.HallContrast
noncomputable section

def slowRate : ℝ := 21.331067897968829
def fastRate : ℝ := 21.331067897968830

theorem Block.tangent {B : Block} {ε x y : ℝ} (h : (B.penalize ε x y).Weak)
    (he : 0 ≤ ε) (k offset : ℝ) :
    0 ≤ B.eval 1 k - 15/4*ε*(2*offset*(x+k*y)-offset^2) := by
  have hh := h 1 k
  rw [Block.eval_penalize] at hh
  linarith only [hh,mul_nonneg he (sq_nonneg (x+k*y-offset))]

set_option maxHeartbeats 800000 in
theorem slow_excluded : ¬ ∃ p, Weak p (13/25) (slowRate^2)⁻¹ := by
  rintro ⟨p,h⟩
  have he : 0 ≤ (slowRate^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  obtain ⟨hx,hX,hy,hY,hz,hZ,hw,hW⟩ := (h.relax he).bounds
  have a := Block.tangent h.1 he (-0.34299194484978137861263355) 0.75593119338992050062627023
  have b := Block.tangent h.2.1 he (-0.35666914053253129128830386) 0.41762163536131912061560214
  have d := Block.tangent h.2.2.1 he 6.39252532731710479376357635 (-0.75593119338992050062627023)
  have e := Block.tangent h.2.2.2 he 5.89686883537490564865649948 (-0.98605509324607197140757967)
  norm_num [slowRate, ratio, Block.eval] at a b d e
  linarith only [a,b,d,e,hx,hX,hy,hY,hz,hZ,hw,hW]

theorem fast_witness : ∃ p, Strict p (13/25) (fastRate^2)⁻¹ := by
  refine ⟨⟨0.25774768560123284997594618,-0.33669182165725315543249315,
    0.50920710367982187454099041,0.34137955798165990428154640⟩, ?_⟩
  norm_num [Strict, left, right, Block.Strict, Block.penalize, ratio, fastRate]

/-- At the last subcritical contrast with an eight-bit denominator, 225
fails even for real designs. The tangents retain the finite penalty. -/
theorem rate225_excluded : ¬ ∃ p, Weak p (113/215) ((225:ℝ)^2)⁻¹ := by
  rintro ⟨p,h⟩
  have he : 0 ≤ ((225:ℝ)^2)⁻¹ := by norm_num
  obtain ⟨hx,hX,hy,hY,hz,hZ,hw,hW⟩ := (h.relax he).bounds
  have a := Block.tangent h.1 he (-0.3389143642014534) 0.7535989644012697
  have b := Block.tangent h.2.1 he (-0.3574177617372139) 0.4149952690967944
  have d := Block.tangent h.2.2.1 he 6.3734466678301567 (-0.7535989644012697)
  have e := Block.tangent h.2.2.2 he 5.9553931209095655 (-1.0024874082864845)
  norm_num [ratio, Block.eval] at a b d e
  linarith only [a,b,d,e,hx,hX,hy,hY,hz,hZ,hw,hW]

theorem rate226_witness : ∃ p, Strict p (113/215) ((226:ℝ)^2)⁻¹ := by
  refine ⟨⟨0.25761087054017538,-0.33681097938791,0.508124183833291,0.34275846026849⟩,?_⟩
  norm_num [Strict, left, right, Block.Strict, Block.penalize, ratio]

end
end Mhd.HallContrast
