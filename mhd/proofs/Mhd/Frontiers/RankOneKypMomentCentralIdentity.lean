import Mhd.Frontiers.RankOneKypMomentCentralScalar

/-! The algebraic expansion about the benchmark, before any interval estimates. -/

namespace Mhd.RankOneKypMomentRigidity.Continuation.Central

open RankOneKypCollisionBase RankOneKypCostSaturation Survivors Matrix
open scoped RealInnerProductSpace

noncomputable section

def first (w : SplitSeed) : ℝ :=
  let p := w.p
  let t := w.t₀
  let v := w.v
  Split.slope p t v w.d + 2.414*p.g₁ t + 0.724*p.g₂ t +
    (6*v*t*p.Z^2-0.338)*(4*(p.Z-p.P)-1-v*p.Z^2) -
    0.315*(1.4-4*p.B-v*p.Y^2) - 0.65*(2*p.H+v*p.Z*p.Y) -
    0.247*(4*p.P-1-v*(t*p.Z)^2) + 0.453*(1.4-4*(p.Z-p.B)-v*p.Y^2) +
    0.947*(2*p.K+v*t*p.Z*p.Y)

theorem first_zero (c : Root) : first (SplitSeed.anchor c) = 0 := by
  let w := SplitSeed.anchor c
  have hv : w.v*(4*c.W^2/15) = 1 := by
    have := c.W_pos
    simp only [w, SplitSeed.anchor]
    field_simp
  have hs : Split.slope w.p w.t₀ w.v w.d = 0 := by
    have := c.z_pos
    have := c.W_pos
    exact Split.slope_zero (seed_valid c).1 (by simp only [w, SplitSeed.anchor]; field_simp)
      (by simp only [w, SplitSeed.anchor]; field_simp)
  have hz : w.p.ZeroBlocks (4*c.W^2/15) 1 w.t₀ := collision_zero c
  have h₁ : w.p.g₁ w.t₀ = 0 := (collision_products c).1
  have h₂ : w.p.g₂ w.t₀ = 0 := (collision_products c).2
  have eq (x y : ℝ) (hy : 4*c.W^2/15*x = y) : x = w.v*y := by
    rw [← hy, ← mul_assoc, hv, one_mul]
  change first w = _
  simp only [first, hs, h₁, h₂]
  linear_combination (6*w.v*w.t₀*w.p.Z^2-0.338)*(eq _ _ hz.top14) -
    0.315*(eq _ _ hz.bot14) - 0.65*(eq _ _ hz.off14) - 0.247*(eq _ _ hz.top23) +
    0.453*(eq _ _ hz.bot23) + 0.947*(eq _ _ hz.off23)

namespace Params

def weights (u : Params) : SplitSeed :=
  ⟨⟨u.a,u.e,u.b,u.f,u.g,u.j,u.m⟩, ⟨u.X,u.Y,u.Z,u.P,u.B,u.H,u.K⟩, u.t, u.v⟩

def translated (u : Params) (x : Point ℝ) : Point ℝ :=
  ⟨u.X+x.X,u.Y+x.Y,u.Z+x.Z,u.P+x.P,u.B+x.B,u.H+x.H,u.K+x.K⟩

def db (u : Params) : ℝ := u.D*u.Beta*u.r + u.d

def dg (u : Params) : ℝ := u.v*u.D*u.r + u.v*u.Ga*u.d

set_option maxHeartbeats 5300000 in
set_option maxRecDepth 4500 in
theorem expansion (u : Params) (x : Point ℝ) :
    scalar u.weights (u.translated x) (1+u.r) (u.t+u.s) u.db u.dg -
      scalar u.weights (u.translated x) 1 u.t 0 0 +
      u.weights.d.residual u.weights.p u.t u.v x -
      error x / 8 - (0.01*u.r + 0.40*u.s^2 - 3.36*u.d) =
    u.quad x.X x.Y x.Z x.P x.B x.H x.K u.s u.r u.d +
      u.q810*u.r + u.q910*u.d - (12*u.r^2+1000*u.d^2) + u.s*first u.weights := by
  simp only [quad, q00, q01, q05, q06, q07, q11, q12, q13,
    q14, q15, q16, q17, q18, q19, q22, q23,
    q24, q27, q28, q29, q33, q34, q37, q38,
    q39, q44, q47, q48, q55, q57, q58, q66,
    q67, q68, q77, q78, q79, q88, q89, q99,
    q810, q910, cst, Int.cast_ofNat, Int.cast_neg, scalar, weights, translated, db, dg, first,
    Split.slope, Point.g₁, Point.g₂, Dual.residual, Dual.yy, Dual.zz, Dual.yz, Dual.zp,
    error, Real.inner_apply]
  ring

end Params

end
end Mhd.RankOneKypMomentRigidity.Continuation.Central
