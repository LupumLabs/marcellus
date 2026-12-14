import Navier.FreeSurfaceResponseCurl.WetVolume.Matrix
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Existence

/-! The reciprocal finite rows use the same frozen mass metric and strain
operator throughout one Radau step. -/

namespace Navier.FreeSurfaceResponseCurl.WetVolume

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Transport (SlabVelocity)
open ReciprocalGraph (Coordinates EnergyState Metric Stages coupled_work inverseTableau)
open ContinuousLinearMap (adjoint_inner_right)
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ν κ : Type} [Fintype ν] [Fintype κ]

local notation "V" => Coordinates ν
local notation "H" => Coordinates κ
local notation "Z" => EnergyState V H

/-- The kinetic term is the wet integral. The restoring term uses the
original fixed gravity-capillary metric. -/
def energy (p : Parameters) (eta : Horizontal → ℝ) (s : Metric V H)
    (u : V → SlabVelocity) (z : Z) : ℝ :=
  massPair p eta (u z.fst) (u z.fst) / 2 + ‖s.height z.snd‖ ^ 2 / 2

theorem scaledEnergy_eq (p : Parameters) (eta : Horizontal → ℝ) (s : Metric V H)
    (u : V → SlabVelocity) (mass : ∀ a b, inner ℝ a (s.mass b) = massPair p eta (u a) (u b))
    (z : Z) : Temporal.energy (s.state z) = energy p eta s u z := by
  have kinetic : ‖s.velocity z.fst‖ ^ 2 = massPair p eta (u z.fst) (u z.fst) := by
    rw [← mass, Metric.mass, ContinuousLinearMap.comp_apply, adjoint_inner_right,
      ContinuousLinearEquiv.coe_coe, real_inner_self_eq_norm_sq]
  rw [Temporal.energy, WithLp.prod_norm_sq_eq_of_L2]
  simp only [Metric.state, WithLp.toLp_fst, WithLp.toLp_snd, kinetic, energy]
  ring

private theorem inverseTableau_eq_half (old : Z) (stage : Fin 2 → Z) (j : Fin 2) :
    inverseTableau (fun i => stage i - old) j = (1 / 2 : ℝ) • Temporal.numerator old stage j := by
  unfold inverseTableau Temporal.numerator
  split_ifs <;> module

/-- The matched pressure and kinematic work cancel at each stage. The exact
Radau balance retains the physical wet dissipation and the temporal loss. -/
theorem radau_energy (p : Parameters) (eta : Horizontal → ℝ) (s : Metric V H)
    (u : V → SlabVelocity) (mass : ∀ a b, inner ℝ a (s.mass b) = massPair p eta (u a) (u b))
    (K : V →L[ℝ] V) (viscosity : ∀ a b, inner ℝ a (K b) = viscousPair p eta (u a) (u b))
    (B : V →L[ℝ] H) (D : ℝ) (old : Z) (wind : Fin 2 → V) (stage : Fin 2 → Z)
    (solves : Stages (s.viscous K) (s.flux B) D (s.state old)
      (fun j => WithLp.toLp 2 (s.dual (wind j), 0)) stage) :
    let next := fun j => u (s.unscale (stage j)).fst
    energy p eta s u (s.unscale (stage 1)) + Temporal.radauLoss (s.state old) stage +
      D * Temporal.weighted (fun j => viscousPair p eta (next j) (next j)) =
      energy p eta s u old + D * Temporal.weighted (fun j => inner ℝ (s.unscale (stage j)).fst (wind j)) := by
  dsimp only
  have work (j : Fin 2) :
      (1 / 2 : ℝ) * inner ℝ (stage j) (Temporal.numerator (s.state old) stage j) +
        D * viscousPair p eta (u (s.unscale (stage j)).fst) (u (s.unscale (stage j)).fst) =
        D * inner ℝ (s.unscale (stage j)).fst (wind j) := by
    have row := congrArg (inner ℝ (stage j)) (solves j)
    change inner ℝ (stage j) (inverseTableau (fun i => stage i - s.state old) j +
      D • ReciprocalGraph.coupled (s.viscous K) (s.flux B) (stage j)) =
      inner ℝ (stage j) (D • WithLp.toLp 2 (s.dual (wind j), (0 : H))) at row
    have dissipates : inner ℝ (stage j).fst (s.viscous K (stage j).fst) =
        viscousPair p eta (u (s.unscale (stage j)).fst) (u (s.unscale (stage j)).fst) := by
      rw [Metric.viscous, Metric.dual, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        adjoint_inner_right, ContinuousLinearEquiv.coe_coe]
      exact viscosity _ _
    have applied : inner ℝ (stage j) (WithLp.toLp 2 (s.dual (wind j), (0 : H))) =
        inner ℝ (s.unscale (stage j)).fst (wind j) := by
      rw [WithLp.prod_inner_apply]
      change inner ℝ (stage j).fst (s.dual (wind j)) + inner ℝ (stage j).snd (0 : H) = _
      rw [inner_zero_right, add_zero, Metric.dual, adjoint_inner_right]
      rfl
    simpa only [inverseTableau_eq_half, inner_add_right, real_inner_smul_right,
      coupled_work, dissipates, applied] using row
  have time := Temporal.radau_pairing (s.state old) stage
  rw [← s.state_unscale (stage 1), scaledEnergy_eq p eta s u mass,
    scaledEnergy_eq p eta s u mass] at time
  unfold Temporal.weighted at time ⊢
  linarith only [time, work 0, work 1]

/-- Physical wet dissipation verifies the passivity premise of the finite
reciprocal solver and its duration-scaled endpoint residual. -/
theorem exactStages_exists_unique (p : Parameters) {eta : Horizontal → ℝ}
    (wet : ∀ x, -p.physical.1.depth ≤ eta x) (s : Metric V H)
    (u : V → SlabVelocity) (K : V →L[ℝ] V)
    (viscosity : ∀ a, inner ℝ a (K a) = viscousPair p eta (u a) (u a))
    (B : V →L[ℝ] H) (D : ℝ) (duration : 0 ≤ D) (old : Z) (wind : Fin 2 → V) :
    ∃! stage, Stages (s.viscous K) (s.flux B) D (s.state old)
      (fun j => WithLp.toLp 2 (s.dual (wind j), 0)) stage :=
  ReciprocalGraph.exact_stages_exists_unique _
    (s.viscous_nonneg K (fun a => viscosity a ▸ viscousPair_nonneg p wet (u a))) _ D duration _ _

theorem endpoint_error (p : Parameters) {eta : Horizontal → ℝ}
    (wet : ∀ x, -p.physical.1.depth ≤ eta x) (s : Metric V H)
    (u : V → SlabVelocity) (K : V →L[ℝ] V)
    (viscosity : ∀ a, inner ℝ a (K a) = viscousPair p eta (u a) (u a))
    (B : V →L[ℝ] H) (D : ℝ) (duration : 0 ≤ D) (old : Z) (wind : Fin 2 → V)
    (approximate exactStage : Fin 2 → Z)
    (solves : Stages (s.viscous K) (s.flux B) D (s.state old)
      (fun j => WithLp.toLp 2 (s.dual (wind j), 0)) exactStage) :
    ‖s.state (approximate 1) - exactStage 1‖ ^ 2 ≤ 4 * s.budget K B D old wind approximate :=
  s.endpoint_error K (fun a => viscosity a ▸ viscousPair_nonneg p wet (u a))
    B D duration old wind approximate exactStage solves

end
end Navier.FreeSurfaceResponseCurl.WetVolume
