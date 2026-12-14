import Mhd.Kyp.Hall.Locality.PhysicalMarginScore
import Mhd.Kyp.Hall.Locality.PhysicalShortcutRadius

/-! A zero objective can coexist with a strictly negative optimum. -/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
open Margin

/-- Even strictly positive blocks and exact cancellation at zero constant
cannot certify a closed feasible design. -/
theorem zero_without_closed :
    ¬ClosedFits 19 12 ∧ ∃ Z : Fin (19/2) → Multiplier,
      (∀ i, (Z i).U.PD ∧ (Z i).V.PD) ∧ 0 < totalTrace 19 Z ∧
      Moments 19 12 (columns 19 Z) ∧ constant 19 Z = 0 := by
  have hn := Shortcut.no_closed_twelve
  obtain ⟨Z,hp,hh,hc⟩ := not_closed_iff.mp hn
  exact ⟨hn,strictify hp hh hc hc⟩

end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
