import Mhd.Bridges.HallReversal.Cell

/-! The squared norm of a cell error is its integral on the unit interval.
The periodic representatives are supplied by the two primitive solves. -/

namespace Mhd.HallReversal.Check

open MeasureTheory Set CellLift
open Mhd.Generated.HallReversal
open Aeneas.Std.Result

private theorem cell_norm_sq {x y : CellSpace} {f g : ℝ → ℂ}
    (hx : x =ᵐ[cell] f) (hy : y =ᵐ[cell] g) :
    ‖x - y‖ ^ 2 = ∫ s in (0 : ℝ)..1, ‖f s - g s‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub x y, hx, hy] with s hs hf hg
  rw [real_inner_self_eq_norm_sq, hs, Pi.sub_apply, hf, hg]

/-- Integral bounds on the two explicit lifts suffice for the quarter-turn
loss estimate. Square integrability of each lift follows from its graph. -/
theorem integral_loss {o : IncidentOrbit} {c : ColumnSquares} {b : QuarterBound}
    (run : quarter_turn o c = ok (.Ok b))
    {θ ε ν ω t : ℝ} {K : ℝ → ℝ} {φ : ℝ → ℂ}
    (hθ : θ ∈ Ioo 0 Real.pi) (hε : ε ≠ 0) (hν : 0 < ν)
    (hK : Measurable K) (hφ : MemLp φ 2 cell)
    (F : ContractiveFlow CellSpace) (hF : Realizes F θ ε (material ν K))
    (E : PairState →ₗᵢ[ℂ] CellSpace) (hE : ∀ z, E z =ᵐ[cell] embed φ z)
    (ha : (c.scale.val : ℝ) * (∫ s in (0 : ℝ)..1,
      ‖lift θ ε (reciprocal ν K) (load φ ω (damping o ω) !₂[1, 0]) s -
        embed φ !₂[1, 0] s‖ ^ 2) ≤ c.visible.val)
    (hd : (c.scale.val : ℝ) * (∫ s in (0 : ℝ)..1,
      ‖lift θ ε (reciprocal ν K) (load φ ω (damping o ω) !₂[0, 1]) s -
        embed φ !₂[0, 1] s‖ ^ 2) ≤ c.companion.val)
    (hω : 0 < ω) (ht : 0 ≤ t) (hp : ω * t = Real.pi / 2) :
    (b.lower.val : ℝ) / 1000000000000000000 ≤ 1 - ‖F.S t (E !₂[1, 0])‖ ^ 2 ∧
    1 - ‖F.S t (E !₂[1, 0])‖ ^ 2 ≤ (b.upper.val : ℝ) / 1000000000000000000 := by
  have square (z : PairState) :=
    (companion_generator hθ hε hν hK hφ ω (damping o ω) z).field.square
  have hx := (square !₂[1, 0]).coeFn_toLp
  have hy := (square !₂[0, 1]).coeFn_toLp
  refine cell_loss run hθ hε hν hK hφ F hF E hE _ _ hx hy ?_ ?_ hω ht hp
  · rw [cell_norm_sq hx (hE _)]
    exact ha
  · rw [cell_norm_sq hy (hE _)]
    exact hd

end Mhd.HallReversal.Check
