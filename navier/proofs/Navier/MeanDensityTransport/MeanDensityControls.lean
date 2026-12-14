import Navier.MeanDensityTransport.MeanDensity

/-! A reference interpolation defect can accrue without physical time passing. -/

namespace Navier.MeanDensityTransport.MeanDensity

open Matrix Navier.PairedSecant Navier.PairedSquareBudget
open PairedHistory Window Transport TransportedSquare

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private def quadratic : PhysicalSamples 8 := fun _ mesh i => (mesh.coordinate i) ^ 2

/-- The exceptional first reverse row gives an error of 1/24 for the
normalized primitive of the quadratic sample, with no elapsed evolution. -/
theorem reverse_defect_at_zero_elapsed :
    let incoming : Pair 8 := ⟨.shifted, quadratic 0 .shifted, quadratic 0 .shifted⟩
    let history : List (Step 8) := [.remap .uniform]
    let terminal : Node 8 → ℝ := Pi.single 1 1
    let L := ledger (1 / 8) 0 0 quadratic terminal history incoming 0
    elapsed (stages 0 0 history incoming) = 0 ∧ L.mean = 0 ∧ L.paired = 0 ∧ L.defect = 1 / 24 := by
  dsimp only [ledger, stages, elapsed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Step.stage, duration, Step.advance, sources, adjoint]
  simp only [add_zero, dotProduct_zero, single_dotProduct, one_mul, true_and, normalized]
  change (interpolate .shifted .uniform (quadratic 0 .shifted) ⟨1, by decide⟩ -
    quadratic 0 .uniform ⟨1, by decide⟩) / (1 / 8) = 1 / 24
  rw [first_reverse_overlap (cells := 8) (by decide)]
  have distinct : Mesh.uniform ≠ Mesh.shifted := by decide
  norm_num [quadratic, Mesh.coordinate, Mesh.tick, distinct]

end

end Navier.MeanDensityTransport.MeanDensity
