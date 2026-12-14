import Mhd.Frontiers.RankOneKypMomentSplitAnchor
import Mhd.Frontiers.RankOneKypMomentSplitStationary

/-! Exact transverse expansion at the benchmark point mass. -/

namespace Mhd.RankOneKypMomentRigidity.Split

open RankOneKypCollisionBase Survivors Matrix
open scoped RealInnerProductSpace

noncomputable section

variable {p : Point ℝ} {t v β : ℝ}

/-- Vary the first entry of the last column from x to u. -/
private def moving (x y u β v : ℝ) : Pencil ℝ :=
  block (v*x^2) (-v*x*y) (v*y^2) u (-y) β

private theorem scalar (x y : ℝ) : ⟪x, y⟫ = y*x := by simp

private theorem values (p : Point ℝ) (x u : ℝ) (hi : v*β = 1) :
    let L := moving x p.Y u β v
    schur L β = ⟨v*(x^2-u^2), v*(u-x)*p.Y, 0⟩ ∧
    plane L = 0 ∧
    compressedY (pointMass p) L (v*x) (-(v*p.Y)) =
      ⟨2*v*x*(x-u)*p.Y, v*(u-x)*p.Y^2, 0⟩ ∧
    compress L 0 1 (v*x) = 2*v*x*(x-u) ∧
    compress L 1 1 (-(v*p.Y)) = 0 := by
  have hb := right_ne_zero_of_mul_eq_one hi
  rw [eq_inv_of_mul_eq_one_left hi]
  simp only [moving, schur, plane, compressedY, compress, pointMass, Sym.mk.injEq,
    block, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons,
    smul_eq_mul, scalar]
  refine ⟨⟨?_,?_,?_⟩, ?_, ⟨?_,?_,?_⟩, ?_, ?_⟩ <;> field_simp <;> ring

private theorem pencils (hp : p.ZeroBlocks β 1 t) (hi : v*β = 1) (u : ℝ) :
    (pointMass p).L14 β 1 = moving p.Z p.Y p.Z β v ∧
    (pointMass p).L23 β 1 u = moving (t*p.Z) p.Y (u*p.Z) β v := by
  have h (a b : ℝ) (he : β*a = b) : a = v*b := by rw [← he, ← mul_assoc, hi, one_mul]
  simp only [Moments.L14, Moments.L23, pointMass, moving, smul_eq_mul, mul_one (7/5 : ℝ),
    h _ _ hp.top14, h _ _ hp.bot14, h _ _ hp.off14, h _ _ hp.top23, h _ _ hp.bot23, h _ _ hp.off23]
  constructor <;> congr 1 <;> ring

private theorem products (hg : p.g₁ t = 0 ∧ p.g₂ t = 0) (u : ℝ) :
    (pointMass p).g₁ u = (u-t)*(p.X*(p.Y+p.H) + 2*t*p.Z*p.P) + (u-t)^2*p.Z*p.P ∧
    (pointMass p).g₂ u = (u-t)*(p.Y*(p.X+p.K) + 2*t*p.Z*p.B) + (u-t)^2*p.Z*p.B := by
  simp only [Moments.g₁, Moments.g₂, pointMass, scalar, smul_eq_mul]
  unfold Point.g₁ Point.g₂ at hg
  constructor
  · linarith only [hg.1]
  · linarith only [hg.2]

/-- On the t axis only a cubic remains, with no constant or linear term. -/
private theorem expansion (d : Dual) (hp : p.ZeroBlocks β 1 t) (hi : v*β = 1)
    (hg : p.g₁ t = 0 ∧ p.g₂ t = 0) (hs : slope p t v d = 0) :
    ∃ a b : ℝ, ∀ u : ℝ, (pointMass p).residual ⟨d,p,t,v⟩ β 1 u =
      (u-t)^2 * (a + (u-t)*b) := by
  refine ⟨p.Z*p.P - d.μ*p.Z*p.B + 2.414*(p.X*(p.Y+p.H)+2*t*p.Z*p.P) +
    0.724*(p.Y*(p.X+p.K)+2*t*p.Z*p.B) + v*p.Z^2*(d.f-2*t*H₂.top) + 2*H₂.off*v*p.Z*p.Y,
    2.414*p.Z*p.P+0.724*p.Z*p.B-H₂.top*v*p.Z^2, ?_⟩
  intro u
  obtain ⟨h₁, h₂⟩ := pencils hp hi u
  obtain ⟨g₁, g₂⟩ := products hg u
  obtain ⟨s₁,p₁,y₁,a₁,b₁⟩ := values p p.Z p.Z hi
  obtain ⟨s₂,p₂,y₂,a₂,b₂⟩ := values p (t*p.Z) (u*p.Z) hi
  simp only [Moments.residual, Moments.psi, Moments.splitSchur, Moments.splitY, Moments.splitMixed,
    SplitSeed.x₁, SplitSeed.x₂, SplitSeed.y, SplitSeed.α₁, SplitSeed.α₂, h₁, h₂, g₁, g₂,
    s₁, p₁, y₁, a₁, b₁, s₂, p₂, y₂, a₂, b₂, scalar, SplitSeed.lower14, SplitSeed.lower23,
    Sym.pair, Q₁l, Q₂l, sub_self, mul_zero, zero_mul, zero_add, add_zero, zero_div]
  unfold slope at hs
  linear_combination (u-t) * hs

theorem anchor_expansion (c : Root) :
    ∃ a b : ℝ, ∀ u : ℝ,
      (pointMass (collision c)).residual (SplitSeed.anchor c) (4*c.W^2/15) 1 u =
      (u-c.w/c.z)^2 * (a + (u-c.w/c.z)*b) := by
  have := c.W_pos
  have := c.z_pos
  exact expansion _ (collision_zero c) (by field_simp) (collision_products c)
    (slope_zero (seed_valid c).1 (by field_simp) (by field_simp))

/-- Exact cancellation for the repaired residual, including its affine weights. -/
theorem anchor_stationary (c : Root) :
    HasDerivAt (fun t => (pointMass (collision c)).residual (SplitSeed.anchor c)
      (4*c.W^2/15) 1 t) 0 (c.w/c.z) := by
  obtain ⟨a,b,h⟩ := anchor_expansion c
  simp_rw [h]
  have hd := (hasDerivAt_id' (c.w/c.z)).sub_const (c.w/c.z)
  simpa using! (hd.pow 2).mul ((hd.mul_const b).const_add a)

end
end Mhd.RankOneKypMomentRigidity.Split
