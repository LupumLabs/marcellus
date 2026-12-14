import Navier.FreeSurfaceResponseCurl.WetChartHandoff.Successor

/-! The following solve reuses the exact Q48 acceptance call and pays its
later candidate's own duration-scaled nonlinear residual. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff.SuccessorBranch

open Aeneas.Std
open NonlinearWetStage ReciprocalGraph
open NavierNonlinearWetSource
open scoped NNReal RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι]
  {c : FrozenCell n ι} {b : c.Branch} {ball : c.Ball b} {candidate : c.StoredCandidate b ball}
  {refresh : Bool} (s : SuccessorBranch c b candidate refresh)

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H

/-- Each admitted word is an upper operand for the local gain, center
defect divided by radius, or later displacement divided by that same radius. -/
structure Admission (radius gain defect displacement : ℝ) : Type where
  gainWord : U64
  defectWord : U64
  distanceWord : U64
  gainUpper : gain ≤ q48 gainWord
  defectUpper : defect / radius ≤ q48 defectWord
  distanceUpper : displacement / radius ≤ q48 distanceWord
  accepted : admit gainWord defectWord distanceWord = .ok true

/-- The accepted Rust call produces the invariant-ball margin and later
membership. The raw residual includes the shared carried B4 endpoint, the
B5 clock and wind, and the paired trace rows assembled on this chart. -/
theorem certified_endpoint (next : Following c) (center later : Fin 2 → Z)
    {r β βLater A : ℝ} (J : Fin 2 → ℝ) {gain : ℝ≥0}
    (radius : 0 < r) (beta : 0 ≤ β) (betaLater : 0 ≤ βLater)
    (centerResidual : s.metric.budget (rowMap s.strain) (rowMap s.trace.matrix) next.duration
      (carried c b candidate).decode (s.effectiveLoad next center) center ≤ β ^ 2)
    (laterResidual : s.metric.budget (rowMap s.strain) (rowMap s.trace.matrix) next.duration
      (carried c b candidate).decode (s.effectiveLoad next later) later ≤ βLater ^ 2)
    (words : Admission r gain β
      (stageNorm ((fun j => s.metric.state (later j)) - (fun j => s.metric.state (center j)))))
    (A_nonneg : 0 ≤ A)
    (quadratic : ∀ u v, ‖energyBilinear s.metric s.convection u v‖ ≤ A * ‖u‖ * ‖v‖)
    (J_bound : ∀ j v, ‖jacobian (energyBilinear s.metric s.convection) (s.metric.state (center j)).fst v‖ ≤
      J j * ‖v‖)
    (bound : ∀ j, next.duration * (J j + 2 * A * (r / weightRoot j)) ≤ (gain : ℝ)) :
    ∃ root, s.Solves next root ∧
      stageNorm (root - (fun j => s.metric.state (center j))) ≤ r ∧
      (∀ other, stageNorm (other - (fun j => s.metric.state (center j))) ≤ r →
        s.Solves next other → other = root) ∧
      ‖s.metric.state (later 1) - root 1‖ ≤ 2 * (βLater / (1 - (gain : ℝ))) := by
  obtain ⟨contracting, invariant, inside⟩ :=
    admit_sound radius words.gainUpper words.defectUpper words.distanceUpper words.accepted
  have gainLt : gain < 1 := by exact_mod_cast contracting
  obtain ⟨root, solves, inBall, unique, posterior, _⟩ :=
    s.later_endpoint_bound next center later J radius.le beta betaLater centerResidual laterResidual
      inside A_nonneg quadratic J_bound bound gainLt invariant
  exact ⟨root, solves, inBall, unique, posterior⟩

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff.SuccessorBranch
