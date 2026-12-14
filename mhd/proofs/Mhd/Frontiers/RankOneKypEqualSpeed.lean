import Mhd.Frontiers.RankOneKypQuarticSharp
import Mhd.Frontiers.RankOneKypTaggedModes
import Mhd.Frontiers.RankOneKypFixedRotations
import Mhd.Frontiers.RankOneKypCompetitor

/-! Transfer the quartic theorem to terminal storage at equal speeds. -/

namespace Mhd.RankOneKypQuartic

open Matrix RankOneKypTagged RankOneKypRecoveryArcs RankOneKypCollisionBase
open RankOneKypLowerCertificates RankOneKypCompetitor RankOneKypTailBounds
open RankOneKypOuterProjection RankOneKypZeroFace

noncomputable section

/-- The amplitude (m₂₂, −m₁₂) avoids division even at resonance. -/
private theorem harmonic_identity (a b ν t : ℝ) :
    let l := m₂₂ (b^2) t (ν^2)
    let h := -t*b*ν*(2*(a^2-ν^2)+1)
    (harmonic a b ν l h).cov.supply t 1 = l * D (a^2) (b^2) t (ν^2) := by
  have form (l h : ℝ) : (harmonic a b ν l h).cov.supply t 1 =
      m₁₁ (a^2) (b^2) t (ν^2) * l^2 + 2*(t*b*ν*(2*(a^2-ν^2)+1))*l*h +
        m₂₂ (b^2) t (ν^2) * h^2 := by
    simp [Tag.supply, Tag.state, Tag.input, Mode.cov, harmonic, cons_val_two, m₁₁, m₂₂, g]
    ring
  intro l h
  rw [form, D]
  unfold h l
  ring

variable {U : Matrix (Fin 4) (Fin 4) ℝ} {a b W ρ : ℝ}

/-- The first pencil alone forces the entire half-line condition. -/
theorem of_terminal (hf : TerminalFeasible U a b W ρ) :
    Feasible (a^2) (b^2) (16*W^2/15) := by
  intro s hs
  let ν := Real.sqrt s
  let t := 16*W^2/15
  let l := m₂₂ (b^2) t (ν^2)
  let h := -t*b*ν*(2*(a^2-ν^2)+1)
  let m := harmonic a b ν l h
  have hpsd : m.cov.PSD := by
    simpa [Tag.PSD, Mode.cov, star_trivial] using And.intro
      (posSemidef_vecMulVec_self_star m.even) (posSemidef_vecMulVec_self_star m.odd)
  have hp := supply_add_drift_nonneg (RankOneKypSparseLift.lift_terminal hf).first
    zero_lt_one hpsd
  rw [(harmonic_balanced a b ν l h).drift_eq_zero, add_zero, harmonic_identity] at hp
  have hl : 0 < m₂₂ (b^2) t (ν^2) := by unfold m₂₂ t g; positivity
  have hd := nonneg_of_mul_nonneg_right hp hl
  rwa [show ν^2 = s from Real.sq_sqrt hs] at hd

theorem terminal_price (r : Root) (hf : TerminalFeasible U a b W ρ) :
    r.point.cost ≤ 64 * W^2 ∧
      (64 * W^2 = r.point.cost → |a| = r.A / r.W ∧ |b| = r.B / r.W) := by
  have ho := outer_of_terminal hf
  have ha : a ≠ 0 := by
    have h := ho.fold_A_pos
    rw [signFold_A, abs_pos] at h
    exact right_ne_zero_of_mul h
  have hb : b ≠ 0 := by
    have h := ho.fold_B_pos
    rw [signFold_B, abs_pos] at h
    exact right_ne_zero_of_mul h
  have ht : 0 < 16*W^2/15 := by have := hf.w_pos; positivity
  have hd := of_terminal hf
  have hA := sq_pos_of_ne_zero ha
  have hB := sq_pos_of_ne_zero hb
  constructor
  · linarith only [cost_eq r, price_floor r hA hB ht hd]
  · intro he
    obtain ⟨ha',hb',_⟩ := (sharp_iff r hA hB ht).mp
      ⟨hd, by linarith only [cost_eq r,he]⟩
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs b, ha', hb', A₀, β,
      Real.sqrt_sq (div_pos r.A_pos r.W_pos).le, Real.sqrt_sq (div_pos r.B_pos r.W_pos).le]
    exact ⟨rfl,rfl⟩

/-- Equality of the first speed leaves no trace budget for a distinct second speed.
The fixed-rotation theorem recovers every storage entry omitted by the harmonic test. -/
theorem first_speed_rigidity (r : Root) (hf : TerminalFeasible U a b W ρ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 64 * W^2 ≤ r.point.cost) :
    U = storage r.point ∧ a = r.A / r.W ∧ b = r.B / r.W ∧
      W = r.W ∧ ρ = 1 := by
  obtain ⟨hl,he⟩ := terminal_price r hf
  obtain ⟨ea,eb⟩ := he (le_antisymm hu hl)
  rw [abs_of_nonneg ha] at ea
  rw [abs_of_nonneg hb] at eb
  have h₁ : TerminalFeasible U a b W 1 :=
    ⟨hf.w_pos, le_rfl, by norm_num, hf.storage_lower, hf.storage_upper, hf.pencil_w,
      by simpa using hf.pencil_w⟩
  have hc : (ofStorage U a b W 1).cost ≤ r.point.cost := by
    change 32 * W^2 * 1 * (7 - 5 * 1) ≤ _
    linarith only [hu]
  have ho := outer_of_terminal hf
  have hτ : |ρ - 1| ≤ traceSlack (ofStorage U a b W 1) / 2 :=
    ratio_gap ho.diag_one ho.diag_rho
  subst a b
  rcases RankOneKypFixedRotations.terminal_price r h₁ with hg | ⟨hU,hW⟩
  · linarith only [hτ, abs_nonneg (ρ-1), hg, hc]
  · have hz := ((terminal_sublevel_iff r).mpr ⟨hU,rfl,rfl,hW,rfl⟩).2.2.2.1
    refine ⟨hU,rfl,rfl,hW,sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩
    exact le_antisymm (by linarith only [hτ,hz]) (abs_nonneg _)

/-- Sign folding preserves both speeds, so the strict bound applies before folding. -/
theorem speed_gt_of_outer (r : Root) {p : ReducedPoint} (h : OuterFeasible p)
    (hr : 1 < p.ρ) : r.W < p.W := by
  have ho := h.fold_feasible
  have hf := RankOneKypSparseChart.terminal_of_endpoints ho.W_pos ho.rho_one_le ho.rho_lt
    ⟨ho.diag_one, ho.det14_one, ho.det23_one⟩ ⟨ho.diag_rho, ho.det14_rho, ho.det23_rho⟩
  by_contra! hu
  have hc : 64 * p.W^2 ≤ r.point.cost := by
    change _ ≤ 32 * r.W^2 * 1 * (7 - 5 * 1)
    linarith only [pow_le_pow_left₀ h.W_pos.le hu 2]
  have he := first_speed_rigidity r hf (div_pos h.fold_A_pos ho.W_pos).le
    (div_pos h.fold_B_pos ho.W_pos).le hc
  exact hr.ne' he.2.2.2.2

theorem speed_gt_of_strict (r : Root) {t m : ℝ}
    (h : RankOneKypWitness.StrictFeasible U a b W ρ t m) : r.W < W :=
  speed_gt_of_outer r (outer_of_strict h) h.rho_lower

theorem no_equal_speed_competitor (r : Root) : ¬ Competitor r 1 := by
  rintro ⟨U,a,b,W,hf,ha,hb,hc,hn⟩
  apply hn
  apply first_speed_rigidity r hf ha hb
  change 32 * W^2 * 1 * (7 - 5 * 1) ≤ _ at hc
  linarith only [hc]

end
end Mhd.RankOneKypQuartic
