import Navier.FreeSurfaceResponse.ResidualDualBound

/-! Uniform poloidal coercivity on the full primitive L2 carrier. -/

namespace Navier.FreeSurfaceResponse.ResidualCoercivity

open Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace ResidualDualBound
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem primitive_square_identity (s : ℝ) (f : L2) :
    4*s^2*‖K f‖^2 + ‖f+s^2 • K (K f)‖^2 - (589/625 : ℝ)*‖f‖^2 =
      ‖(6/25 : ℝ) • f - ((25/16 : ℝ)*s) • K f + s^2 • K (K f)‖^2 +
        (247/6400 : ℝ)*s^2*‖K f‖^2 +
        (3/8 : ℝ)*s*(trace f+(152/75 : ℝ)*s*trace (K f))^2 +
        (667/30000 : ℝ)*s^3*(trace (K f))^2 := by
  have first : inner ℝ f (K f) = (trace f)^2/2 := by
    have balance := primitive_inner_balance f f
    rw [real_inner_comm f (K f)] at balance
    nlinarith
  have second : inner ℝ f (K (K f)) = trace f*trace (K f)-‖K f‖^2 := by
    have balance := primitive_inner_balance f (K f)
    rw [real_inner_self_eq_norm_sq] at balance
    linarith
  have third : inner ℝ (K f) (K (K f)) = (trace (K f))^2/2 := by
    have balance := primitive_inner_balance (K f) (K f)
    rw [real_inner_comm (K f) (K (K f))] at balance
    nlinarith
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_sub_left,
    inner_add_right, inner_sub_right, real_inner_smul_left, inner_smul_right]
  rw [real_inner_comm f (K f), real_inner_comm f (K (K f)),
    real_inner_comm (K f) (K (K f))]
  simp only [real_inner_self_eq_norm_sq, first, second, third]
  ring

theorem primitive_uniform_lower (a : ℝ) (nonnegative : 0 ≤ a) (f : L2) :
    (589/625 : ℝ)*‖f‖^2 ≤ 4*a*‖K f‖^2 + ‖f+a • K (K f)‖^2 := by
  let s := Real.sqrt a
  have root_nonnegative : 0 ≤ s := Real.sqrt_nonneg a
  have root_square : s^2 = a := Real.sq_sqrt nonnegative
  have identity := primitive_square_identity s f
  have first : 0 ≤ (247/6400 : ℝ)*s^2*‖K f‖^2 := by positivity
  have second : 0 ≤ (3/8 : ℝ)*s*(trace f+(152/75 : ℝ)*s*trace (K f))^2 := by
    positivity
  have third : 0 ≤ (667/30000 : ℝ)*s^3*(trace (K f))^2 := by positivity
  have square := sq_nonneg
    ‖(6/25 : ℝ) • f - ((25/16 : ℝ)*s) • K f + s^2 • K (K f)‖
  rw [← root_square]
  linarith

theorem primitive_uniform_coercive (a : ℝ) (nonnegative : 0 ≤ a) (f : L2) :
    ‖f‖^2 ≤ (17/16 : ℝ)*(4*a*‖K f‖^2 + ‖f+a • K (K f)‖^2) := by
  have bound := primitive_uniform_lower a nonnegative f
  nlinarith [sq_nonneg ‖f‖]

def uniformPoloidalFactor (p : Parameters) (k : Frequency) : ℝ :=
  17*p.waveSquare k*p.physical.1.depth^3/(16*p.physical.1.viscosity)

theorem uniformPoloidalFactor_alpha (p : Parameters) (k : Frequency) :
    uniformPoloidalFactor p k =
      17/(16*(p.physical.1.viscosity/(p.waveSquare k*p.physical.1.depth^3))) := by
  have h := p.physical.2.depth
  have m := p.physical.2.viscosity
  have l := waveSquare_pos p k
  dsimp [uniformPoloidalFactor]
  field_simp [h.ne', m.ne', l.ne']

theorem uniformPoloidalFactor_pos (p : Parameters) (k : Frequency) :
    0 < uniformPoloidalFactor p k := by
  have h := p.physical.2.depth
  have m := p.physical.2.viscosity
  have l := waveSquare_pos p k
  dsimp [uniformPoloidalFactor]
  positivity

theorem uniformPoloidalFactor_le (p : Parameters) (k : Frequency) :
    uniformPoloidalFactor p k ≤ poloidalFactor p k := by
  have h := p.physical.2.depth
  have m := p.physical.2.viscosity
  have l := waveSquare_pos p k
  have gap : poloidalFactor p k - uniformPoloidalFactor p k =
      15*p.waveSquare k*p.physical.1.depth^3/(16*p.physical.1.viscosity) +
        p.waveSquare k^2*p.physical.1.depth^5/(2*p.physical.1.viscosity) := by
    dsimp [poloidalFactor, uniformPoloidalFactor]
    field_simp [m.ne']
    ring
  have nonnegative : 0 ≤
      15*p.waveSquare k*p.physical.1.depth^3/(16*p.physical.1.viscosity) +
        p.waveSquare k^2*p.physical.1.depth^5/(2*p.physical.1.viscosity) := by
    positivity
  linarith

theorem poloidal_uniform_coercive (p : Parameters) (k : Frequency) (f : L2) :
    ‖f‖^2 ≤ uniformPoloidalFactor p k*poloidalEnergy p k f := by
  have h := p.physical.2.depth
  have m := p.physical.2.viscosity
  have l := waveSquare_pos p k
  have bound := primitive_uniform_coercive
    (p.waveSquare k*p.physical.1.depth^2) (by positivity) f
  have formula : uniformPoloidalFactor p k*poloidalEnergy p k f =
      (17/16 : ℝ)*(4*(p.waveSquare k*p.physical.1.depth^2)*‖K f‖^2 +
        ‖f+(p.waveSquare k*p.physical.1.depth^2) • K (K f)‖^2) := by
    dsimp [uniformPoloidalFactor, poloidalEnergy]
    field_simp [h.ne', m.ne', l.ne']
  rw [formula]
  exact bound

end
end Navier.FreeSurfaceResponse.ResidualCoercivity
