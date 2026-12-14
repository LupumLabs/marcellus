import Mathlib.MeasureTheory.Function.L2Space
import Mhd.Bridges.HallReversal.QuarterField
import Mhd.Hall.Reversal.CellLift

/-! Realization of the periodic differential graph in the microscopic flow. -/

namespace Mhd.HallReversal.Check

open MeasureTheory Set CellLift
open Mhd.Generated.HallReversal
open Aeneas.Std.Result

noncomputable abbrev CellSpace := Lp ℂ 2 cell

/-- Only graph inclusion is needed. Representatives may differ on the seam. -/
def Realizes (F : ContractiveFlow CellSpace) (θ ε : ℝ) (m : ℝ → ℂ) : Prop :=
  ∀ {u p g : ℝ → ℂ} {x y : CellSpace}, HasGenerator θ ε m u p g →
    x =ᵐ[cell] u → y =ᵐ[cell] g →
    HasDerivWithinAt (fun s => F.S s x) y (Ici 0) 0

private noncomputable def pairOf (x y : CellSpace) : PairState →L[ℂ] CellSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ z 0 • x + z 1 • y
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add, mul_smul] }

/-- The input norms refer to the two periodic solves at this material, phase
and damping. No assumption on the derivative of the prepared field is needed. -/
theorem cell_loss {o : IncidentOrbit} {c : ColumnSquares} {b : QuarterBound}
    (run : quarter_turn o c = ok (.Ok b))
    {θ ε ν ω t : ℝ} {K : ℝ → ℝ} {φ : ℝ → ℂ}
    (hθ : θ ∈ Ioo 0 Real.pi) (hε : ε ≠ 0) (hν : 0 < ν)
    (hK : Measurable K) (hφ : MemLp φ 2 cell)
    (F : ContractiveFlow CellSpace) (hF : Realizes F θ ε (material ν K))
    (E : PairState →ₗᵢ[ℂ] CellSpace) (hE : ∀ z, E z =ᵐ[cell] embed φ z)
    (x y : CellSpace)
    (hx : x =ᵐ[cell] lift θ ε (reciprocal ν K) (load φ ω (damping o ω) !₂[1, 0]))
    (hy : y =ᵐ[cell] lift θ ε (reciprocal ν K) (load φ ω (damping o ω) !₂[0, 1]))
    (ha : (c.scale.val : ℝ) * ‖x - E !₂[1, 0]‖ ^ 2 ≤ c.visible.val)
    (hd : (c.scale.val : ℝ) * ‖y - E !₂[0, 1]‖ ^ 2 ≤ c.companion.val)
    (hω : 0 < ω) (ht : 0 ≤ t) (hp : ω * t = Real.pi / 2) :
    (b.lower.val : ℝ) / 1000000000000000000 ≤ 1 - ‖F.S t (E !₂[1, 0])‖ ^ 2 ∧
    1 - ‖F.S t (E !₂[1, 0])‖ ^ 2 ≤ (b.upper.val : ℝ) / 1000000000000000000 := by
  have ex : pairOf x y !₂[1, 0] = x := by
    change (1 : ℂ) • x + (0 : ℂ) • y = x
    simp
  have ey : pairOf x y !₂[0, 1] = y := by
    change (0 : ℂ) • x + (1 : ℂ) • y = y
    simp
  have init : trajectory o ω 0 = !₂[1, 0] := by
    cases o <;> simp [trajectory, abruptState, criticalState]
  rw [← init]
  refine quarter_loss run F E (pairOf x y) ?_ hω ht hp ?_ ?_
  · simpa only [Covers, sub_apply, ex, ey,
      LinearIsometry.coe_toContinuousLinearMap] using And.intro ha hd
  · unfold GeneratorAt
    rw [ex]
    exact hF (companion_generator hθ hε hν hK hφ _ _ _) hx (hE _)
  · unfold GeneratorAt
    rw [ey]
    exact hF (companion_generator hθ hε hν hK hφ _ _ _) hy (hE _)

end Mhd.HallReversal.Check
