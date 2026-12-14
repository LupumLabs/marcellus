import Navier.Semantics.RadauNeutralLeaf

/-! Exact local Radau IIA publications for the scalar system `z' = -z + v`, with
outgoing wave `u = z` and physical storage `z²`. -/

namespace Navier.Semantics.RadauEndpointRepair.Scalar

set_option autoImplicit false

open RadauTank

private def determinant (s : ℚ) : ℚ := 1 + 2 * s / 3 + s ^ 2 / 6

private theorem determinant_pos (s : ℚ) : 0 < determinant s := by
  calc
    0 < ((s + 2) ^ 2 + 2) / 6 := by positivity
    _ = determinant s := by
      unfold determinant
      ring

/-- Solve `(I + s A) u = start + s A v` for the two-stage Radau IIA tableau.
Both stage states are outgoing waves, and the last stage is the successor. -/
def solve (s start : ℚ) (incoming : StageWaves) : Publication ℚ StageWaves :=
  let firstRhs := start + s * (5 / 12 * incoming 0 - 1 / 12 * incoming 1)
  let lastRhs := start + s * (3 / 4 * incoming 0 + 1 / 4 * incoming 1)
  let stages : StageWaves :=
    ![((1 + s / 4) * firstRhs + (s / 12) * lastRhs) / determinant s,
      ((1 + 5 * s / 12) * lastRhs - (3 * s / 4) * firstRhs) / determinant s]
  ⟨stages 1, stages⟩

theorem solve_stage_equations (s start : ℚ) (incoming : StageWaves) :
    let u := (solve s start incoming).waves
    u 0 = start + s * (5 / 12 * (incoming 0 - u 0) - 1 / 12 * (incoming 1 - u 1)) ∧
      u 1 = start + s * (3 / 4 * (incoming 0 - u 0) + 1 / 4 * (incoming 1 - u 1)) := by
  constructor <;> simp [solve] <;> field_simp [(determinant_pos s).ne'] <;>
    unfold determinant <;> ring

theorem solve_state_eq_last (s start : ℚ) (incoming : StageWaves) :
    (solve s start incoming).state = (solve s start incoming).waves 1 := rfl

theorem solve_state_eq_localEndpoint {s : ℚ} (hs : 0 ≤ s) (start : ℚ)
    (incoming : StageWaves) :
    (solve s start incoming).state = RadauNeutralLeaf.localEndpoint s start (incoming 0) (incoming 1) := by
  rw [solve_state_eq_last]
  obtain ⟨firstStage, lastStage⟩ := solve_stage_equations s start incoming
  apply RadauNeutralLeaf.localEndpoint_of_stages (a := (solve s start incoming).waves 0) hs
  · simpa only [sub_eq_add_neg, add_comm] using firstStage
  · simpa only [sub_eq_add_neg, add_comm] using lastStage

/-- Both parts of the window use the same local solver at their own step lengths. -/
def solvers : LocalSolvers ℚ ℚ where
  coarse := fun s start incoming => some (solve s start incoming)
  fine := fun s start incoming => some (solve s start incoming)

private theorem stage_energy_change {s start first last k₀ k₁ : ℚ}
    (firstStage : first = start + s * (5 / 12 * k₀ - 1 / 12 * k₁))
    (lastStage : last = start + s * (3 / 4 * k₀ + 1 / 4 * k₁)) :
    last ^ 2 - start ^ 2 =
      2 * s * (3 / 4 * first * k₀ + 1 / 4 * last * k₁) - s ^ 2 * (k₀ - k₁) ^ 2 / 16 := by
  rw [firstStage, lastStage]
  ring

/-- Signed ordinary work plus the physical storage change equals the negative
sum of physical and Radau numerical dissipation. -/
theorem work_identity (s start : ℚ) (incoming : StageWaves) :
    let next := solve s start incoming
    let k₀ := incoming 0 - next.waves 0
    let k₁ := incoming 1 - next.waves 1
    next.state ^ 2 - start ^ 2 + energy s next.waves - energy s incoming =
      -s * (3 / 4 * k₀ ^ 2 + 1 / 4 * k₁ ^ 2) - s ^ 2 * (k₀ - k₁) ^ 2 / 16 := by
  obtain ⟨firstStage, lastStage⟩ := solve_stage_equations s start incoming
  let first := (solve s start incoming).waves 0
  let last := (solve s start incoming).waves 1
  let k₀ := incoming 0 - first
  let k₁ := incoming 1 - last
  change last ^ 2 - start ^ 2 + s * (3 / 4 * first ^ 2 + 1 / 4 * last ^ 2) -
    s * (3 / 4 * incoming 0 ^ 2 + 1 / 4 * incoming 1 ^ 2) =
    -s * (3 / 4 * k₀ ^ 2 + 1 / 4 * k₁ ^ 2) - s ^ 2 * (k₀ - k₁) ^ 2 / 16
  rw [stage_energy_change firstStage lastStage]
  dsimp only [k₀, k₁]
  linear_combination (3 / 4 * s) * RadauNeutralLeaf.local_passive first (incoming 0) +
    (1 / 4 * s) * RadauNeutralLeaf.local_passive last (incoming 1)

theorem passive {s : ℚ} (hs : 0 ≤ s) (start : ℚ) (incoming : StageWaves) :
    let next := solve s start incoming
    next.state ^ 2 - start ^ 2 + energy s next.waves - energy s incoming ≤ 0 := by
  dsimp only
  rw [work_identity]
  apply sub_nonpos.mpr
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (by positivity))
    (by positivity)

theorem coarse_fixture :
    let next := solve (1 / 8) (3 / 4) (fun _ => 1 / 4)
    next.waves 0 = 1217 / 1668 ∧ next.waves 1 = 1153 / 1668 ∧ next.state = 1153 / 1668 := by
  decide +kernel

theorem fine_fixture :
    let incoming : StageWaves := fun _ => 1 / 4
    let midpoint := solve (1 / 8 / 2) (1 / 4) incoming
    let endpoint := solve (1 / 8 / 2) midpoint.state incoming
    midpoint.waves 0 = 1 / 4 ∧ midpoint.waves 1 = 1 / 4 ∧ midpoint.state = 1 / 4 ∧
      endpoint.waves 0 = 1 / 4 ∧ endpoint.waves 1 = 1 / 4 ∧ endpoint.state = 1 / 4 := by
  decide +kernel

end Navier.Semantics.RadauEndpointRepair.Scalar
