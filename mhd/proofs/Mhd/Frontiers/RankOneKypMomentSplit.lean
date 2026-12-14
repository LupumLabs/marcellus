import Mhd.Frontiers.RankOneKypMomentSurvivorsModel

/-! The nine product tests and their Gram contractions. -/

namespace Mhd.RankOneKypMomentRigidity

open Matrix
open scoped RealInnerProductSpace MatrixOrder

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Moments

variable (s : Moments E)

/-- The sole mixed tensor is at the lower endpoint. -/
structure Nine (β ρ t : ℝ) : Prop where
  lower : s.Tests β 1 t
  upper14 : (tensor (s.L14 β ρ) (s.L14 β ρ)).PosSemidef
  upper23 : (tensor (s.L23 β ρ t) (s.L23 β ρ t)).PosSemidef
  y14 : (withY s (s.L14 β 1)).PosSemidef
  y23 : (withY s (s.L23 β 1 t)).PosSemidef
  y14u : (withY s (s.L14 β ρ)).PosSemidef
  y23u : (withY s (s.L23 β ρ t)).PosSemidef
  first : s.g₁ t ≤ 0
  second : 0 ≤ s.g₂ t

theorem Full.nine {s : Moments E} {W t : ℝ} (h : s.Full W t) : s.Nine (4*W^2/15) 1 t := by
  obtain ⟨hl,hr⟩ := h.withY
  exact ⟨h.pencils, h.pencils.left, h.pencils.right, hl, hr, hl, hr, h.first.le, h.second.ge⟩

/-- Expected total Schur trace at either endpoint. -/
def tau (β t : ℝ) : ℝ :=
  4 / 5 - ((1 + t ^ 2) * ⟪s.Z, s.Z⟫ + 2 * ⟪s.Y, s.Y⟫) / β

end Moments

end
end Mhd.RankOneKypMomentRigidity
