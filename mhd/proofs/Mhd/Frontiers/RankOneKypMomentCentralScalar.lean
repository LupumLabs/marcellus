import Mhd.Frontiers.RankOneKypMomentCentralQuadratic

/-! Remove the reciprocals from the split contractions before expanding.
The changes in pivot and reciprocal pivot are kept separate. -/

namespace Mhd.RankOneKypMomentRigidity.Continuation.Central

open RankOneKypCollisionBase RankOneKypCostSaturation Survivors Matrix
open scoped RealInnerProductSpace

noncomputable section

open Moments
def scalar (w : SplitSeed) (x : Point ℝ) (ρ t db dg : ℝ) : ℝ :=
  let v := w.v
  let γ := v-dg
  let Y := w.p.Y
  let Z := w.p.Z
  let U := w.t₀*Z
  let s := t-w.t₀
  let A := 4*(x.Z-x.P)
  let E := 2*x.H
  let R := -4*x.B
  let F := 4*x.P
  let G := 2*x.K
  let J := -4*(x.Z-x.B)
  let ca := A-1-2*v*Z*x.Z+v*Z^2+db*(v*Z)^2
  let cf := F-1-2*v*U*t*x.Z+v*U^2+db*(v*U)^2
  let cr := R+1.4-2*v*Y*x.Y+v*Y^2+db*(v*Y)^2
  let cj := J+1.4-2*v*Y*x.Y+v*Y^2+db*(v*Y)^2
  let ce := E+v*Y*x.Z+v*Z*x.Y-v*Z*Y-db*v^2*Z*Y
  (1+2.414*s)*x.g₁ t+(-w.d.μ+0.724*s)*x.g₂ t -
    ((w.d.a+0.338*s)*(A-1-γ*x.Z^2) + (w.d.b+0.315*s)*(R+1.4-γ*x.Y^2) +
      (-w.d.e+0.65*s)*(E+γ*x.Z*x.Y) +
      (w.d.f+0.247*s)*(F-1-γ*(t*x.Z)^2) + (w.d.j-0.453*s)*(J+1.4-γ*x.Y^2) +
      (-w.d.g-0.947*s)*(G+γ*t*x.Z*x.Y)) -
    (ρ-1)*(4134*A+179200*R+38460*E+2315*F+941641*J-46118*G)/1000000 -
    (ρ-1)*x.Y*(5353*A+2784655*R+60666*E+12776*F+2992334*J+304930*G)/1000000 -
    ((ρ*A-1)*(ρ*R+1.4)-(ρ*E)^2)/4 - ((F-1)*(J+1.4)-G^2) -
    x.Y*(5*(ca+cf)+3*(cr+cj)-2*ce) - 3*ca*cf - cr*cj/4

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2300000 in
theorem scalar_eq (w : SplitSeed) (x : Point ℝ) (ρ t β db dg : ℝ) (hb : β ≠ 0)
    (hd : w.v*β = 1+w.v*db) (hg : β⁻¹ = w.v-dg) :
    (pointMass x).residual w β ρ t = scalar w x ρ t db dg := by
  have sch (a b : ℝ) : (a*β-b)/β = a-b*(w.v-dg) := by
    rw [← hg, sub_div, mul_div_cancel_right₀ _ hb, div_eq_mul_inv]
  have ha (a : ℝ) : (w.v*a)^2*β = w.v*a^2+db*(w.v*a)^2 := by
    linear_combination w.v*a^2 * hd
  have he : w.v*w.p.Z*(-(w.v*w.p.Y))*β =
      -w.v*w.p.Z*w.p.Y-db*w.v^2*w.p.Z*w.p.Y := by
    linear_combination -w.v*w.p.Z*w.p.Y * hd
  simp only [Moments.residual, psi, splitSchur, splitY, splitMixed, g₁, g₂, Split.Sym.pair,
    Split.schur, Split.compressedY, Split.plane, compress, L14, L23, block, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pointMass, smul_eq_mul, Real.inner_apply, SplitSeed.α₁,
    SplitSeed.α₂, SplitSeed.lower14, SplitSeed.lower23, SplitSeed.x₁, SplitSeed.x₂,
    SplitSeed.y, Split.V₁, Split.V₂, Split.Q₁l, Split.Q₂l, Split.Q₁u, Split.Q₂u,
    Split.H₁, Split.H₂, mul_one, sch, neg_sq, ha, he, scalar, Point.g₁, Point.g₂]
  ring

end
end Mhd.RankOneKypMomentRigidity.Continuation.Central
