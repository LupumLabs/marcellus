import Mhd.Frontiers.RankOneKypRecoveryArcs
import Mhd.Frontiers.RankOneKypDistinctGap
import Mhd.Frontiers.RankOneKypCollisionAnchor
import Mathlib.Topology.Instances.Matrix

/-! Every finite physical terminal point is a limit of strictly feasible pencils. -/

namespace Mhd.RankOneKypFiniteRecovery

open Matrix Filter Set RankOneKypTraceGap RankOneKypRecoveryBounds RankOneKypRecoveryArcs
open RankOneKypTerminalStorage RankOneKypDistinctGap RankOneKypCollisionAnchor
open RankOneKypWitness (StrictFeasible)
open scoped Topology

/-- The distinct-frequency arc realizes the explicit pencil margin `με/4` with
`μ = (45/296)(ρ - 1)²` on the full finite recovery interval. -/
theorem distinct_frequency_recovery {U : Mat4} {a b W ρ ε : ℝ}
    (hf : TerminalFeasible U a b W ρ) (hr : 1 < ρ)
    (hε : 0 < ε) (hcap : ε ≤ 5 * distinctGap ρ / 384) :
    ArcMargins (distinctStorage U ε) a b (distinctLower W ρ ε) (distinctRatio W ρ ε)
      (restoredParameter ε) ((7 / 10) * ε ^ 2) ((4 / 5) * ε ^ 2) (distinctGap ρ * ε / 4) :=
  distinct_arc_of_gap hf hr (by
    simpa only [distinctGap, mul_comm W ρ] using
      terminal_endpoint_sum_gap hf.symmetric hr hf.rho_upper hf.pencil_w
        (by simpa only [mul_comm W ρ] using hf.pencil_v)) hε hcap

/-- A finite collision has a strict perspective anchor at the same rotations.
The entire interval `0 < ε ≤ 5η/428` recovers the original pencils. -/
theorem collision_recovery {U : Mat4} {a b W : ℝ} (hf : TerminalFeasible U a b W 1) :
    ∃ (U₁ : Mat4) (W₁ η : ℝ), W < W₁ ∧ 0 < η ∧ η ≤ 1 / 10 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 5 * η / 428 →
        ArcMargins (interpolatedStorage U U₁ W W₁ ε) a b (interpolatedFrequency W W₁ ε)
          (collisionRatio ε) (restoredParameter ε) (ε / 5) (3 * ε / 10) (η * ε / 4) := by
  obtain ⟨U₁, W₁, η, hW, hη, hη', _, hl, hu, hF⟩ :=
    exists_strict_collision_anchor hf.symmetric hf.w_pos hf.pencil_w
  exact ⟨U₁, W₁, η, hW, hη, hη', fun _ hε hcap =>
    collision_arc_of_anchor hf hW.le hη hη' hl.posSemidef hu.posSemidef hF hε hcap⟩

/-- Coordinates `(U, W, ρ, t)` with the rotations held fixed. -/
abbrev Coordinates := Mat4 × ℝ × ℝ × ℝ

def strictDomain (a b : ℝ) : Set Coordinates :=
  {p | ∃ m : ℝ, StrictFeasible p.1 a b p.2.1 p.2.2.1 p.2.2.2 m}

private noncomputable def distinctArc (U : Mat4) (W ρ ε : ℝ) : Coordinates :=
  (distinctStorage U ε, distinctLower W ρ ε, distinctRatio W ρ ε, restoredParameter ε)

private noncomputable def collisionArc (U U₁ : Mat4) (W W₁ ε : ℝ) : Coordinates :=
  (interpolatedStorage U U₁ W W₁ ε, interpolatedFrequency W W₁ ε,
    collisionRatio ε, restoredParameter ε)

private theorem distinctArc_zero (U : Mat4) {W ρ : ℝ} (hW : 0 < W) :
    distinctArc U W ρ 0 = (U, W, ρ, 4 / 3) := by
  simp [distinctArc, distinctStorage, distinctLower, distinctRatio, distinctUpper, restoredParameter]
  field_simp

private theorem distinctArc_continuousAt (U : Mat4) {W ρ : ℝ} (hW : 0 < W) :
    ContinuousAt (distinctArc U W ρ) 0 := by
  have hU : Continuous (distinctStorage U) := by unfold distinctStorage; fun_prop
  have hWl : Continuous (distinctLower W ρ) := by unfold distinctLower; fun_prop
  have hVu : Continuous (distinctUpper W ρ) := by unfold distinctUpper; fun_prop
  have ht : Continuous restoredParameter := by unfold restoredParameter; fun_prop
  have hρ : ContinuousAt (distinctRatio W ρ) 0 :=
    hVu.continuousAt.div hWl.continuousAt (by simpa [distinctLower] using hW.ne')
  exact hU.continuousAt.prodMk (hWl.continuousAt.prodMk (hρ.prodMk ht.continuousAt))

private theorem collisionArc_zero (U U₁ : Mat4) {W W₁ : ℝ} (hW : 0 < W) :
    collisionArc U U₁ W W₁ 0 = (U, W, 1, 4 / 3) := by
  simp only [collisionArc, interpolatedStorage, interpolatedFrequency, restoredParameter, collisionRatio,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_smul, add_zero, sub_zero,
    one_mul, one_smul, Real.sqrt_sq hW.le, smul_smul, inv_mul_cancel₀ hW.ne']
  congr 1
  module

private theorem collisionArc_continuousAt (U U₁ : Mat4) {W W₁ : ℝ} (hW : 0 < W) :
    ContinuousAt (collisionArc U U₁ W W₁) 0 := by
  have hf : Continuous (interpolatedFrequency W W₁) := by unfold interpolatedFrequency; fun_prop
  have hne : interpolatedFrequency W W₁ 0 ≠ 0 := by
    simpa [interpolatedFrequency, Real.sqrt_sq hW.le] using hW.ne'
  have hinv := hf.continuousAt.inv₀ hne
  have hU : ContinuousAt (interpolatedStorage U U₁ W W₁) 0 := by
    unfold interpolatedStorage
    fun_prop
  have hρ : Continuous collisionRatio := by unfold collisionRatio; fun_prop
  have ht : Continuous restoredParameter := by unfold restoredParameter; fun_prop
  exact hU.prodMk (hf.continuousAt.prodMk (hρ.continuousAt.prodMk ht.continuousAt))

private theorem mem_closure_of_arc {S : Set Coordinates} {φ : ℝ → Coordinates} {δ : ℝ}
    (hδ : 0 < δ) (hφ : ContinuousAt φ 0) (hS : ∀ ε, 0 < ε → ε ≤ δ → φ ε ∈ S) :
    φ 0 ∈ closure S := by
  apply mem_closure_of_tendsto (hφ.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε he
  exact hS ε he.1 he.2.le

/-- The recovered arcs converge in the physical coordinates to every finite
terminal point, including at collision and at an inclusive storage boundary. -/
theorem TerminalFeasible.mem_closure_strictDomain {U : Mat4} {a b W ρ : ℝ}
    (hf : TerminalFeasible U a b W ρ) : (U, W, ρ, 4 / 3) ∈ closure (strictDomain a b) := by
  rcases eq_or_lt_of_le hf.rho_lower with heq | hlt
  · subst ρ
    obtain ⟨U₁, W₁, η, _, hη, _, hArc⟩ := collision_recovery hf
    rw [← collisionArc_zero U U₁ (W₁ := W₁) hf.w_pos]
    apply mem_closure_of_arc (δ := 5 * η / 428) (by positivity) (collisionArc_continuousAt U U₁ hf.w_pos)
    intro ε he hcap
    exact ⟨η * ε / 4 / 2, (hArc ε he hcap).strictFeasible⟩
  · rw [← distinctArc_zero U (ρ := ρ) hf.w_pos]
    have hgap : 0 < distinctGap ρ := by unfold distinctGap; positivity
    apply mem_closure_of_arc (δ := 5 * distinctGap ρ / 384) (by positivity)
      (distinctArc_continuousAt U hf.w_pos)
    intro ε he hcap
    exact ⟨distinctGap ρ * ε / 4 / 2,
      (distinct_frequency_recovery hf hlt he hcap).strictFeasible⟩

/-- Feasible points of the verified affine lift are also limits of strict
physical witnesses after reconstructing the positive square-root frequency. -/
theorem terminal_lift_mem_closure {Y : Mat4} {a b ρ q h : ℝ}
    (hr : 1 ≤ ρ) (hr' : ρ < 7 / 5)
    (hW : (RankOneKypPerspective.terminalLift Y a b 1 q).PosSemidef)
    (hV : (RankOneKypPerspective.terminalLift Y a b ρ q).PosSemidef)
    (hh : (storageScalarLift q h).PosSemidef)
    (hl : (Y + ((7 / 10 : ℝ) * h) • 1).PosSemidef)
    (hu : (((4 / 5 : ℝ) * h) • 1 - Y).PosSemidef) :
    let W := Real.sqrt q
    let U := (6 / 5 : ℝ) • 1 + W⁻¹ • Y
    (U, W, ρ, 4 / 3) ∈ closure (strictDomain a b) := by
  obtain ⟨hq, hL, hU, hFw, hFv⟩ :=
    (terminalLift_feasible_iff_physical Y a b ρ q).1 ⟨hW, hV, h, hh, hl, hu⟩
  exact TerminalFeasible.mem_closure_strictDomain
    ⟨Real.sqrt_pos.mpr hq, hr, hr', hL, hU, hFw, by simpa only [mul_comm] using hFv⟩

/-- Finite terminal recovery also approximates the normalized objective value. -/
theorem TerminalFeasible.cost_mem_closure {U : Mat4} {a b W ρ : ℝ}
    (hf : TerminalFeasible U a b W ρ) :
    32 * W ^ 2 * ρ * (7 - 5 * ρ) ∈
      closure ((fun p : Coordinates => 32 * p.2.1 ^ 2 * p.2.2.1 * (7 - 5 * p.2.2.1)) ''
        strictDomain a b) := by
  refine mem_closure_image ?_ (TerminalFeasible.mem_closure_strictDomain hf)
  fun_prop

end Mhd.RankOneKypFiniteRecovery
