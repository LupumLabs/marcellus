import Mhd.Frontiers.RankOneKypSparseLift

/-! Cost saturation preserves the scaled storage and both physical rotations. -/

namespace Mhd.RankOneKypCostSaturation

open RankOneKypSparseLift RankOneKypRecoveryArcs

noncomputable section

def coefficient (ρ : ℝ) := 32 * ρ * (7 - 5 * ρ)

variable {a b W ρ q C : ℝ} {s : ScaledStorage}

theorem coefficient_pos (hl : 1 ≤ ρ) (hu : ρ < 7 / 5) : 0 < coefficient ρ := by
  unfold coefficient
  exact mul_pos (by linarith) (by linarith)

theorem cost_eq (W ρ : ℝ) :
    32 * W ^ 2 * ρ * (7 - 5 * ρ) = coefficient ρ * W ^ 2 := by
  unfold coefficient
  ring

/-- Increasing squared frequency only adds to the bottom-right entry of each lift. -/
theorem saturate (h : Feasible s a b ρ q) (hc : coefficient ρ * q ≤ C) :
    Feasible s a b ρ (C / coefficient ρ) :=
  h.mono ((le_div_iff₀ (coefficient_pos h.lower h.upper)).mpr (by rwa [mul_comm]))

/-- This is an equivalence for the terminal problem. Strict recovery gives
convergence in cost and need not approach C from below. -/
theorem terminal_sublevel_iff :
    (∃ U W, TerminalFeasible U a b W ρ ∧ 32 * W ^ 2 * ρ * (7 - 5 * ρ) ≤ C) ↔
      ∃ U W, TerminalFeasible U a b W ρ ∧ 32 * W ^ 2 * ρ * (7 - 5 * ρ) = C := by
  constructor
  · rintro ⟨U, W, h, hc⟩
    rw [cost_eq] at hc
    have hs := saturate (lift_terminal h) hc
    refine ⟨_, _, hs.reconstruct, ?_⟩
    rw [cost_eq, Real.sq_sqrt hs.scale_pos.le,
      mul_div_cancel₀ _ (coefficient_pos h.rho_lower h.rho_upper).ne']
  · rintro ⟨U, W, h, hc⟩
    exact ⟨U, W, h, hc.le⟩

/-- At cost 200 the Schur multiplier is determined by the ratio. -/
def penalty200 (ρ : ℝ) := 3 / 5 * ρ * (7 - 5 * ρ)

/-- Twelve polynomial signs in seven real variables. -/
def At200 (s : ScaledStorage) (a b ρ : ℝ) : Prop :=
  s.tests a b 1 (penalty200 ρ) ∧ s.tests a b ρ (penalty200 ρ)

theorem at200_iff_lift (hl : 1 ≤ ρ) (hu : ρ < 7 / 5) :
    At200 s a b ρ ↔ Feasible s a b ρ (200 / coefficient ρ) := by
  have hk := coefficient_pos hl hu
  have hq : 0 < 200 / coefficient ρ := by positivity
  have hγ : 15 / 4 / (200 / coefficient ρ) = penalty200 ρ := by
    rw [div_div_eq_mul_div]
    unfold coefficient penalty200
    ring
  simp only [At200, ← hγ, ← ScaledStorage.lifted_iff_tests hq]
  exact ⟨fun h => ⟨hl, hu, h.1, h.2⟩, fun h => ⟨h.first, h.second⟩⟩

/-- Equivalence at each scalar slice, with no bounds on the rotations. -/
theorem terminal_200_iff :
    (∃ U W, TerminalFeasible U a b W ρ ∧ 32 * W ^ 2 * ρ * (7 - 5 * ρ) ≤ 200) ↔
    1 ≤ ρ ∧ ρ < 7 / 5 ∧ ∃ s, At200 s a b ρ := by
  constructor
  · rintro ⟨U, W, h, hc⟩
    rw [cost_eq] at hc
    exact ⟨h.rho_lower, h.rho_upper, _,
      (at200_iff_lift h.rho_lower h.rho_upper).mpr (saturate (lift_terminal h) hc)⟩
  · rintro ⟨hl, hu, s, ht⟩
    have h := (at200_iff_lift hl hu).mp ht
    refine ⟨_, _, h.reconstruct, ?_⟩
    rw [cost_eq, Real.sq_sqrt h.scale_pos.le, mul_div_cancel₀ _ (coefficient_pos hl hu).ne']

end
end Mhd.RankOneKypCostSaturation
