import Mhd.Bridges.RankOneKypSharpPrice
import Mhd.Frontiers.RankOneKypStrictProfile

/-! Explicit price bounds at a prescribed margin, independent of the storage family. -/

namespace Mhd.RankOneKypStrictProfile

open Matrix RankOneKypRecoveryBounds RankOneKypTraceGap RankOneKypPerspective
open RankOneKypSharpPrice RankOneKypOptimality
open RankOneKypWitness (StrictFeasible)

variable {U : Mat4} {a b W ρ t m : ℝ}

/-- The drift has zero trace. The remaining trace budget bounds its largest eigenvalue. -/
private theorem drift_bound (ht : 1 < t) (hu : t < 4 / 3)
    (hp : (pencil U a b W t - m • 1).PosDef) :
    m < 1 / 5 ∧ ((9 / 5 - 3 * m) • 1 - drift U a b W).PosSemidef := by
  have h : (J0 + drift U a b W - m • 1).PosDef := by
    convert (terminal_margin ht hu hp).add_posSemidef (terminalPenalty_posSemidef U) using 1
    rw [pencil_terminal_eq]
    abel
  have htr : (J0 + drift U a b W - m • 1).trace = 4 / 5 - 4 * m := by
    rw [trace_sub, trace_add, trace_J0, trace_drift, trace_smul, trace_one]
    norm_num
    ring
  constructor
  · have hn := h.trace_pos
    rw [htr] at hn
    linarith
  · have hD := (posSemidef_trace_smul_one_sub h.posSemidef).add J0_add_one_posSemidef
    rw [htr] at hD
    convert hD using 1
    module

private theorem shrink {s : ℝ} (ht : 1 < t) (hu : t < 4 / 3)
    (hp : (pencil U a b W t - m • 1).PosDef)
    (hs : 0 ≤ s) (he : s * (9 / 5 - 3 * m) = m) :
    (pencil U a b ((1 - s) * W) t).PosSemidef := by
  have h := hp.posSemidef.add ((drift_bound ht hu hp).2.smul hs)
  rw [smul_sub, smul_smul, he] at h
  convert h using 1
  unfold pencil drift
  module

/-- A finite lower bound, with no asymptotic or localization hypotheses. -/
noncomputable def floorPrice (m : ℝ) := price * ((9 / 5 - 3 * m) / (9 / 5 - 4 * m)) ^ 2

theorem margin_gap (h : StrictFeasible U a b W ρ t m) :
    m < 1 / 5 ∧ price < floorPrice m ∧
      floorPrice m < 32 * W ^ 2 * ρ * (7 - 5 * ρ) := by
  have hb := (drift_bound h.t_lower h.t_upper h.pencil_w).1
  let s := m / (9 / 5 - 3 * m)
  have hm := h.margin_pos
  have hd : 0 < 9 / 5 - 3 * m := by linarith
  have hn : 0 < 9 / 5 - 4 * m := by linarith
  have hs : 0 < s := div_pos hm hd
  have he : s * (9 / 5 - 3 * m) = m := div_mul_cancel₀ _ hd.ne'
  have hs' : 0 < 1 - s := sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
  have h₁ := shrink h.t_lower h.t_upper h.pencil_w hs.le he
  have h₂ := shrink h.t_lower h.t_upper h.pencil_v hs.le he
  rw [← mul_assoc, mul_comm _ ρ] at h₂
  have hc := distinct h.symmetric (mul_pos hs' h.w_pos) h.rho_lower h.t_lower h.t_upper.le h₁
    h₂
  have hr : (9 / 5 - 3 * m) / (9 / 5 - 4 * m) = 1 / (1 - s) := by
    apply (div_eq_div_iff hn.ne' hs'.ne').mpr
    linarith only [he]
  refine ⟨hb, ?_, ?_⟩
  · have hq : 1 < (9 / 5 - 3 * m) / (9 / 5 - 4 * m) :=
      (one_lt_div hn).mpr (by linarith)
    exact lt_mul_of_one_lt_right (lt_trans (by norm_num) price_bounds.1)
      (one_lt_pow₀ hq (by decide))
  · rw [floorPrice, hr, div_pow, one_pow, ← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    linarith only [hc]

variable {family : Mat4 → Prop} {δ η J : ℝ}

/-- An accepted trial bounds a real infimum at exactly the requested profile.
The lower bound is shared by every admissible storage family. -/
structure Certified (family : Mat4 → Prop) (δ η m J : ℝ) : Prop where
  feasible : J ∈ costs family δ η m
  margin_lt : m < 1 / 5
  gap : price < floorPrice m
  lower : floorPrice m ≤ sInf (costs family δ η m)
  upper : sInf (costs family δ η m) < J

theorem certify (h : J ∈ costs family δ η m) : Certified family δ η m J := by
  have lower : ∀ K ∈ costs family δ η m, floorPrice m ≤ K := by
    rintro _ ⟨_, _, _, _, _, hf, rfl⟩
    exact (margin_gap hf).2.2.le
  obtain ⟨K, hK, hk⟩ := cheaper h
  have hm : m < 1 / 5 ∧ price < floorPrice m := by
    obtain ⟨_, _, _, _, _, hf, _⟩ := h
    exact ⟨(margin_gap hf).1, (margin_gap hf).2.1⟩
  exact ⟨h, hm.1, hm.2, le_csInf ⟨J, h⟩ lower, csInf_lt_of_lt ⟨_, fun _ => lower _⟩ hK hk⟩

private theorem of_trial {n : ℝ} (hu : family U) (h : StrictFeasible U a b W ρ t n)
    (hd : ρ = 1 + δ) (ht : t = 4 / 3 - η) (hm : 0 < m) (hle : m ≤ n) :
    Certified family δ η m (32 * W ^ 2 * ρ * (7 - 5 * ρ)) := by
  subst ρ t
  exact certify (weaken_margin hm hle ⟨U, a, b, W, hu, h, rfl⟩)

open Generated.RankOneKypWitness.grid_witness.kernel RankOneKypWitnessAeneasBridge in
theorem grid {w : Witness} {audit : WitnessAudit}
    (h : verify_witness w = .ok (.Ok audit)) (hu : family (storageValue w))
    (hd : ratioValue w.rho = 1 + δ) (ht : ratioValue w.t = 4 / 3 - η)
    (hm : 0 < m) (hle : m ≤ ratioValue w.margin) :
    Certified family δ η m (ratioValue audit.objective) := by
  obtain ⟨hf, _, he⟩ := verify_witness_sound h
  rw [he]
  exact of_trial hu hf hd ht hm hle

open Generated.RankOneKypWideWitness.grid_witness.kernel
    Generated.RankOneKypWideWitness.wide_witness.kernel RankOneKypWideWitness in
theorem wide {w : Witness}
    (h : verify_witness w = .ok (.Ok ())) (hu : family (storageValue w))
    (hd : ratioValue w.rho = 1 + δ) (ht : ratioValue w.t = 4 / 3 - η)
    (hm : 0 < m) (hle : m ≤ ratioValue w.margin) :
    Certified family δ η m
      (32 * ratioValue w.w ^ 2 * ratioValue w.rho * (7 - 5 * ratioValue w.rho)) :=
  of_trial hu (RankOneKypWideWitnessBridge.verify_witness_sound h) hd ht hm hle

end Mhd.RankOneKypStrictProfile
