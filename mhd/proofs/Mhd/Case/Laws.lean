import Mhd.Bridges.CaseScaling
import Mhd.Bridges.EddyMidpoint

/-! Two physical reference problems at fixed dimensionless parameters. -/

namespace Mhd.Case

open Aeneas.Std Result Mhd.Generated.CaseScaling

set_option autoImplicit false

/-- Uniform velocity perpendicular to the field has no viscous loss.
The implicit endpoint accounts for both physical and temporal dissipation. -/
theorem uniform_damping {l u ρ ha n σ ν b₂ dt : ℚ}
    (hl : 0 < l) (hu : 0 < u) (hr : 0 < ρ) (hh : 0 < ha) (hn : 0 < n) (hc : 0 < σ)
    (hd : 0 < dt) (run : hartmann rational l u ρ ha n σ = ok (ν, b₂)) (x : ℚ) :
    let factor := 1 / (1 + dt*n*u/l)
    let y := factor*x
    0 < factor ∧ factor < 1 ∧ ρ*(x-y) = dt*σ*b₂*y ∧
      ρ*(x^2-y^2)/2 = dt*σ*b₂*y^2 + ρ*(x-y)^2/2 := by
  obtain ⟨_,_,_,h,_⟩ := shear_groups hl hu hr hh hn hc run
  have pos : 0 < dt*n*u/l := by positivity
  have div : 0 < 1 + dt*n*u/l := by positivity
  dsimp only
  refine ⟨by positivity, (div_lt_one div).mpr (lt_add_of_pos_right _ pos), ?_⟩
  have step : ρ*(x - 1/(1 + dt*n*u/l)*x) = dt*σ*b₂*(1/(1 + dt*n*u/l)*x) := by
    rw [← h]
    field_simp
    ring
  refine ⟨step, ?_⟩
  generalize 1 / (1 + dt*n*u/l) * x = y at step ⊢
  rw [pow_two y, ← mul_assoc, ← step]
  ring

/-- A series subdivision leaves the exact loop map invariant. The statement
uses ideal segment conductances before rounding geometry and materials. -/
theorem ring_refinement {l u rm μ σ area count : ℚ}
    (hl : 0 < l) (hu : 0 < u) (hm : 0 < rm) (hp : 0 < μ)
    (ha : 0 < area) (hc : 0 < count)
    (run : conductivity rational rm μ u l = ok σ)
    (inductance dt current volts : ℚ) :
    let g := σ * area / (l / count)
    0 < g ∧
    Eddy.oneLoop inductance (count / g) dt current volts =
      Eddy.oneLoop inductance (μ*u*l^2 / (rm*area)) dt current volts := by
  obtain ⟨_,_,ev⟩ := wave_eval l u 0 rm 0 0 μ
  rw [ev] at run
  cases Result.ok.inj run
  dsimp only
  refine ⟨by positivity, ?_⟩
  congr 1
  field_simp

end Mhd.Case
