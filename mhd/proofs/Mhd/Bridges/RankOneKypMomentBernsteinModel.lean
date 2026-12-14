import Mhd.Bridges.RankOneKypMomentCoverBridge
import Mhd.Certificates.PositiveDefinite

/-! Quadratic forms grouped by the two factors of each product. -/

namespace Mhd.RankOneKypMomentCover.Bernstein

open Mhd.Certificates.PositiveDefinite
open RankOneKypMomentRigidity.Continuation

/-- The factor indices are ordered. Only the upper triangle of the coordinate
matrix is read, with the same convention as the integer positivity check. -/
abbrev Form := Fin 4 → Fin 4 → Fin 8 → Fin 8 → ℤ

noncomputable def scalar (ρ t : ℝ) : Fin 4 → ℝ :=
  ![1, ρ, t, pivot ceiling ρ]

noncomputable def eval (A : Form) (ρ t : ℝ) (x : Fin 8 → ℝ) : ℝ :=
  ∑ k, ∑ l, scalar ρ t k * scalar ρ t l * quad (A k l) x

end Mhd.RankOneKypMomentCover.Bernstein
