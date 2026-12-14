import Mhd.Frontiers.RankOneKypMomentCentralIdentity
import Mhd.Frontiers.RankOneKypMomentCentralSeed

/-! A single augmented quadratic proves the large patch estimate,
including both price endpoints.

The coordinates in `Params.quad` are the seven displacements in the order
X, Y, Z, P, B, H, K followed by s = t − t★, r = ρ − 1 and d = (C − C★)/240.
The entries qij multiply the corresponding monomials once, including the
off-diagonal entries. The last two coefficients q810 and q910 multiply r
and d alone. Their lower bounds absorb 12r² and 1000d² on the rectangle.

`Params.expansion` verifies the polynomial identity, with the first
variation in s removed by `first_zero`. `Params.quad_nonneg` checks a fixed
rational lower bound for the resulting form by completing ten squares.
These estimates are pointwise on all seven real coordinates, so no
feasibility restriction enters the transfer to moments. -/

namespace Mhd.RankOneKypMomentRigidity.Continuation.Central

open RankOneKypCollisionBase RankOneKypCostSaturation Survivors Matrix
open scoped RealInnerProductSpace

noncomputable section

variable {ρ t C : ℝ}

/-- The pivot changes and reciprocal pivot changes are exact polynomials
in the two excess parameters and the current pivot and reciprocal. -/
private theorem changes (c : Root) (hl : 1 ≤ ρ) (hu : ρ ≤ 503/500)
    (hc : c.point.cost ≤ C) :
    let u := params (SplitSeed.anchor c) ρ t (pivot C ρ) ((C-c.point.cost)/240)
    u.Beta ≠ 0 ∧ u.v*u.Beta = 1+u.v*u.db ∧ u.Beta⁻¹ = u.v-u.dg := by
  intro u
  have hr : ρ < 7/5 := by linarith only [hu]
  have hb : u.Beta ≠ 0 := by
    have hp : 0 < C := by linarith only [hc, c.cost_bounds.1]
    have := coefficient_pos hl hr
    change pivot C ρ ≠ 0
    unfold pivot
    positivity
  have h₀ : u.v*(c.point.cost/240) = 1 := by
    change 15/(4*c.W^2)*(32*c.W^2*1*(7-5*1)/240) = 1
    have := c.W_pos
    field_simp
    ring
  have he : u.Beta*(1-u.D*u.r) = c.point.cost/240 + u.d := by
    change pivot C ρ*(1-(1.5+2.5*(ρ-1))*(ρ-1)) = c.point.cost/240 + (C-c.point.cost)/240
    linear_combination (cost_at_pivot (C := C) hl hr)/240
  have h₁ : u.v*u.Beta = 1+u.v*u.db := by
    unfold Params.db
    linear_combination u.v*he + h₀
  refine ⟨hb,h₁,?_⟩
  apply mul_right_cancel₀ hb
  rw [inv_mul_cancel₀ hb]
  have h₂ : u.Ga*u.Beta = 1 := inv_mul_cancel₀ hb
  unfold Params.db at h₁
  unfold Params.dg
  linear_combination -h₁ + u.v*u.d*h₂

private theorem baseline (c : Root) (p : Point ℝ) :
    let w := SplitSeed.anchor c
    scalar w p 1 w.t₀ 0 0 = w.d.residual w.p w.t₀ w.v (shift (pointMass p) w.p) := by
  intro w
  have hv : w.v * (4*c.W^2/15) = 1 := by
    have := c.W_pos
    simp only [w, SplitSeed.anchor]
    field_simp
  rw [← scalar_eq w p _ _ (4*c.W^2/15) _ _ (right_ne_zero_of_mul_eq_one hv)
    (by simpa using hv) (by simpa using (eq_inv_of_mul_eq_one_left hv).symm)]
  exact (pointMass p).residual_at_seed (seed_valid c).1 (collision_zero c) hv (collision_products c)

theorem large (c : Root) (hl : 1 ≤ ρ) (hu : ρ ≤ 503/500)
    (ht : |t-c.w/c.z| ≤ 1/25) (hc : c.point.cost ≤ C) (hk : C ≤ ceiling) :
    Large c ρ t C := by
  let w := SplitSeed.anchor c
  let u := params w ρ t (pivot C ρ) ((C-c.point.cost)/240)
  have ok : u.Ok := params_ok c hl hu ht hc hk
  have hb : u.Beta ≠ 0 ∧ u.v*u.Beta = 1+u.v*u.db ∧ u.Beta⁻¹ = u.v-u.dg :=
    changes (t := t) c hl hu hc
  intro p
  let x := shift (pointMass p) w.p
  have h₁ : u.translated x = p := by
    simp [Params.translated, u, params, x, shift, pointMass]
  have h₂ : u.weights = w := rfl
  have h₃ : 1+u.r = ρ := by change 1+(ρ-1) = _; ring
  have h₄ : u.t+u.s = t := by change w.t₀+(t-w.t₀) = _; ring
  have hg : first w = 0 := first_zero c
  have h₀ : scalar w p 1 u.t 0 0 = w.d.residual w.p u.t u.v x := baseline c p
  have he := u.expansion x
  rw [h₁, h₂, h₃, h₄, hg, h₀, ← scalar_eq w p ρ t u.Beta u.db u.dg hb.1 hb.2.1 hb.2.2] at he
  have hq := u.quad_nonneg x.X x.Y x.Z x.P x.B x.H x.K u.s u.r u.d ok
  have hd : C-c.point.cost = 240*u.d := by change _ = 240*((C-c.point.cost)/240); ring
  rw [hd]
  change error x / 8 + (0.01*u.r + 0.40*u.s^2 - 0.014*(240*u.d)) ≤
    (pointMass p).residual w u.Beta ρ t
  linarith only [he, hq, u.pay ok]

end
end Mhd.RankOneKypMomentRigidity.Continuation.Central
