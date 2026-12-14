import Mhd.Frontiers.RankOneKypMomentContinuation

/-! A rational split dual for the named slice.
This uses the split-dual contractions with new weights, independently of the
22-row singleton certificate in the Rust tests. -/

namespace Mhd.RankOneKypMomentRigidity.Moments

open Continuation Quadrature

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Slice

/-- Only Y and Z of the seed point enter the frozen directions. -/
def witness : SplitSeed :=
  ⟨⟨1.95, 0.297, 0.24, 1.645, 0.363, 0.958, 5.045⟩,
    ⟨0, 0.425, 0.61, 0, 0, 0, 0⟩, 17/50, 1⟩

theorem valid : witness.Valid (17/50) 0 := by
  constructor
  · norm_num [witness, SplitSeed.α₁]
  · norm_num [witness, SplitSeed.α₂]
  · constructor <;> norm_num [witness, SplitSeed.lower14, Split.Sym.reserve, Split.V₁]
  · constructor <;> norm_num [witness, SplitSeed.lower23, Split.Sym.reserve, Split.V₂]

private theorem beta_eq : pivot ceiling (51/50) = 229268907503/232560000000 := by
  norm_num [pivot, ceiling, RankOneKypCostSaturation.coefficient]

-- Eliminate K, H, X and B by squares. The remaining form on (1,Y,Z,P)
-- is diagonally dominant after scaling by (254,106,153,66).
set_option maxHeartbeats 1200000 in
private theorem scalar_lower (p : Point ℝ) :
    1/2000 ≤ (pointMass p).residual witness (pivot ceiling (51/50)) (51/50) (17/50) := by
  have h :
      (pointMass p).residual witness (pivot ceiling (51/50)) (51/50) (17/50) =
        (9098059 + 12500000*p.X - 21593715*p.Y + 100000000*p.K)^2 / 2500000000000000 +
        (7405770 + 4250000*p.X - 13092833*p.Y + 26010000*p.H)^2 / 650250000000000 +
        (-2873157027 + 27837500000*p.X - 15119685005*p.Y)^2 / 851827500000000000000 +
        (587559 - 207679*p.Y + 57792475*p.Z - 252020000*p.P + 100000000*p.B)^2 / 2500000000000000 +
        57637468217590991916491/774679944160000000000000000 * (127*p.Y - 53)^2 +
        110406140153980583/166135050000000000000000 * (254*p.Z - 153)^2 +
        1086334778073298631/1353693000000000000000 * (127*p.P - 33)^2 +
        5958981813386600542432637/371828314188365400000000000000 * (106*p.Z - 153*p.Y)^2 +
        884692693/72875000000000 * (53*p.P - 33*p.Y)^2 +
        1882930991/510000000000 * (51*p.P - 22*p.Z)^2 +
        3696439402668522854780486931504293/1398504129622427126240000000000000000 * p.Y^2 +
        45711427309397088559236096001/37489765168756181250000000000000 * p.Z^2 +
        147545381523965863/10659000000000000000 * p.P^2 +
        1882663433380264644570368283597387859/3599192253772800000000000000000000000000 := by
    rw [beta_eq]
    simp only [residual, psi, splitSchur, splitY, splitMixed, g₁, g₂, Split.Sym.pair,
      Split.schur, Split.compressedY, Split.plane, compress, L14, L23, block, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, pointMass, smul_eq_mul, Real.inner_apply, SplitSeed.α₁,
      SplitSeed.α₂, SplitSeed.lower14, SplitSeed.lower23, SplitSeed.x₁, SplitSeed.x₂,
      SplitSeed.y, witness, Split.V₁, Split.V₂, Split.Q₁l, Split.Q₂l, Split.Q₁u, Split.Q₂u]
    ring
  rw [h]
  exact le_add_of_nonneg_of_le (by positivity) (by norm_num)

/-- The same strict margin holds for every normalized Gram realization. -/
theorem lower (s : Moments E) :
    1/2000 ≤ s.residual witness (pivot ceiling (51/50)) (51/50) (17/50) := by
  obtain ⟨x, hm⟩ := exists_points s
  simpa only [avg_const, hm.residual] using avg_mono (fun k => scalar_lower (x k))

end Slice

/-- No remote condition or auxiliary support constraints are needed. -/
theorem Nine.slice_exclusion (s : Moments E) :
    ¬ s.Nine (pivot ceiling (51/50)) (51/50) (17/50) := by
  intro h
  have hu := h.residual_le (by rw [Slice.beta_eq]; norm_num) Slice.valid
  have := (Slice.lower s).trans hu
  norm_num at this

end
end Mhd.RankOneKypMomentRigidity.Moments
