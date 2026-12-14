import Navier.Semantics.Dissolution

/-! Regression carriers for nonnegative first contact and the split's extinction horizon.
These concern the exact model, not native evaluation or an endpoint-error grade. -/

namespace Navier.Semantics.DissolutionExamples

open scoped NNReal
open Navier.Semantics.Dissolution

noncomputable section

-- Negative real times are outside the local crossing domain.
example : ¬FirstCrossing (fun _ => 0) 0 (-1) := by
  norm_num [FirstCrossing]

-- Initial contact is a first crossing on the canonical nonnegative-time domain.
example : Minerva.Order.FirstCrossing (fun _ : ℝ≥0 => (0 : ℝ)) id 0 0 := by
  exact (firstCrossing_iff_minerva (fun _ => 0) 0 0).mp
    ⟨le_rfl, le_rfl, fun _ nonnegative before => False.elim (not_lt_of_ge nonnegative before)⟩

private def material : Material := ⟨1, 0, 1, by norm_num, by norm_num⟩
private def law : Law := surfaceLaw material (κa := 1) (by norm_num)
private def coefficients : HybridModel.Coefficients := ⟨0, 0, 0⟩
private def initial : SplitState 1 1 := ⟨0, some ⟨0, 2⟩, 0⟩

-- Threshold arrival is valid and can be reset at the same physical time.
example : law.extinction 2 = 1 := by
  norm_num [law, surfaceLaw, surfaceExtinction, material]

-- An overlong split can conserve salt while its grain is below the valid threshold.
example : splitTotal law (split law coefficients 2 initial) = splitTotal law initial :=
  split_mass_ledger law coefficients 2 initial

example : ¬SplitValid law (split law coefficients 2 initial) := by
  intro valid
  have below := valid.2 ⟨0, 0⟩ (by
    norm_num [split, initial, move, law, surfaceLaw, surfaceRadius,
      coefficients, surfaceSlip, material])
  norm_num [law, surfaceLaw, material] at below

end
end Navier.Semantics.DissolutionExamples
