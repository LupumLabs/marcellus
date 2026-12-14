import Mhd.Frontiers.RankOneKypRecoveryBounds
import Mhd.Frontiers.RankOneKypTerminalStorage
import Mhd.Frontiers.RankOneKypFeasibility

/-! Finite arcs restoring the two strict normalized pencils and physical storage. -/

namespace Mhd.RankOneKypRecoveryArcs

open Matrix RankOneKypTraceGap RankOneKypPerspective
open RankOneKypWitness (StrictFeasible)
open RankOneKypRecoveryBounds RankOneKypTerminalStorage

/-- The full physical terminal constraints at `t = 4/3`. -/
structure TerminalFeasible (U : Mat4) (a b W ρ : ℝ) : Prop where
  w_pos : 0 < W
  rho_lower : 1 ≤ ρ
  rho_upper : ρ < 7 / 5
  storage_lower : (U - (1 / 2 : ℝ) • 1).PosSemidef
  storage_upper : ((2 : ℝ) • 1 - U).PosSemidef
  pencil_w : (pencil U a b W (4 / 3)).PosSemidef
  pencil_v : (pencil U a b (W * ρ) (4 / 3)).PosSemidef

theorem TerminalFeasible.symmetric {U : Mat4} {a b W ρ : ℝ}
    (h : TerminalFeasible U a b W ρ) : U.IsSymm := by
  have hs := (isHermitian_iff_isSymm.mp h.storage_lower.isHermitian).add
    (isSymm_one.smul (1 / 2 : ℝ))
  simpa using hs

/-- The stated positive margins at a recovered point. Half the pencil margin can
be used as a strictly positive witness of the original normalized specification. -/
structure ArcMargins (U : Mat4) (a b W ρ t ℓ u m : ℝ) : Prop where
  w_pos : 0 < W
  rho_lower : 1 < ρ
  rho_upper : ρ < 7 / 5
  t_lower : 1 < t
  t_upper : t < 4 / 3
  lower_pos : 0 < ℓ
  upper_pos : 0 < u
  pencil_pos : 0 < m
  storage_lower : (U - (1 / 2 : ℝ) • 1 - ℓ • 1).PosSemidef
  storage_upper : ((2 : ℝ) • 1 - U - u • 1).PosSemidef
  pencil_w : (pencil U a b W t - m • 1).PosSemidef
  pencil_v : (pencil U a b (W * ρ) t - m • 1).PosSemidef

private theorem posDef_of_positive_slack {A : Mat4} {m : ℝ}
    (hm : 0 < m) (hA : (A - m • 1).PosSemidef) : A.PosDef := by
  have h := ((PosDef.one : (1 : Mat4).PosDef).smul hm).add_posSemidef hA
  simpa only [add_comm (m • (1 : Mat4)), sub_add_cancel] using h

private theorem psd_weaken {A : Mat4} {m n : ℝ}
    (h : (A - m • 1).PosSemidef) (hn : n ≤ m) : (A - n • 1).PosSemidef := by
  convert h.add ((PosSemidef.one : (1 : Mat4).PosSemidef).smul (sub_nonneg.mpr hn)) using 1
  module

theorem ArcMargins.strictFeasible {U : Mat4} {a b W ρ t ℓ u m : ℝ}
    (h : ArcMargins U a b W ρ t ℓ u m) : StrictFeasible U a b W ρ t (m / 2) := by
  have hl := posDef_of_positive_slack h.lower_pos h.storage_lower
  have hu := posDef_of_positive_slack h.upper_pos h.storage_upper
  have hs := (isHermitian_iff_isSymm.mp hl.isHermitian).add (isSymm_one.smul (1 / 2 : ℝ))
  have hm : 0 < m / 2 := div_pos h.pencil_pos (by norm_num)
  refine ⟨by simpa using hs, h.t_lower, h.t_upper, h.w_pos, h.rho_lower, h.rho_upper,
    hm, hl, hu, ?_, ?_⟩
  · apply posDef_of_positive_slack hm
    convert h.pencil_w using 1
    module
  · apply posDef_of_positive_slack hm
    convert h.pencil_v using 1
    module

noncomputable def restoredParameter (ε : ℝ) : ℝ := 4 / 3 - ε ^ 2

private theorem restored_signs {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1 / 4) :
    1 < restoredParameter ε ∧ restoredParameter ε < 4 / 3 ∧ ε ^ 2 ≤ 1 / 12 := by
  have hs : ε ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := (sq_le_sq₀ hε.le (by norm_num)).2 hsmall
  unfold restoredParameter
  exact ⟨by linarith, by linarith [sq_pos_of_pos hε], by linarith⟩

noncomputable def distinctGap (ρ : ℝ) : ℝ := (45 / 296) * (ρ - 1) ^ 2

noncomputable def distinctStorage (U : Mat4) (ε : ℝ) : Mat4 :=
  (1 - ε ^ 2) • U + ε ^ 2 • ((6 / 5 : ℝ) • 1)

def distinctLower (W ρ ε : ℝ) : ℝ := W + ε * (W * ρ - W)

def distinctUpper (W ρ ε : ℝ) : ℝ := W * ρ - ε * (W * ρ - W)

noncomputable def distinctRatio (W ρ ε : ℝ) : ℝ := distinctUpper W ρ ε / distinctLower W ρ ε

private theorem mix_margin {X Y : Mat4} {ε μ : ℝ}
    (hX : X.PosSemidef) (hXY : (X + Y - μ • 1).PosSemidef)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) :
    ((1 - ε) • X + ε • Y - (ε * μ) • 1).PosSemidef := by
  convert (hXY.smul hε).add (hX.smul (show 0 ≤ 1 - 2 * ε by linarith)) using 1
  module

private theorem distinct_storage_margins {U : Mat4} {ε : ℝ} (hε : ε ≤ 1 / 4) (hε₀ : 0 ≤ ε)
    (hl : (U - (1 / 2 : ℝ) • 1).PosSemidef) (hu : ((2 : ℝ) • 1 - U).PosSemidef) :
    ((distinctStorage U ε - (1 / 2 : ℝ) • 1) - ((7 / 10 : ℝ) * ε ^ 2) • 1).PosSemidef ∧
      (((2 : ℝ) • 1 - distinctStorage U ε) - ((4 / 5 : ℝ) * ε ^ 2) • 1).PosSemidef := by
  have hweight : 0 ≤ 1 - ε ^ 2 := by
    have h := (sq_le_sq₀ hε₀ (by norm_num : 0 ≤ (1 / 4 : ℝ))).2 hε
    linarith
  constructor
  · convert hl.smul hweight using 1
    unfold distinctStorage
    module
  · convert hu.smul hweight using 1
    unfold distinctStorage
    module

private theorem distinct_restore {U : Mat4} {a b W ε μ : ℝ}
    (hε : 0 < ε) (hsmall : ε ≤ 1 / 4) (hcap : ε ≤ 5 * μ / 384)
    (hμ : 0 < μ) (hη : ε ^ 2 ≤ 1 / 12)
    (hl : (distinctStorage U ε - (1 / 2 : ℝ) • 1).PosSemidef)
    (hu : ((2 : ℝ) • 1 - distinctStorage U ε).PosSemidef)
    (h : (pencil U a b W (4 / 3) - (ε * μ) • 1).PosSemidef) :
    (pencil (distinctStorage U ε) a b W (restoredParameter ε) - (μ * ε / 4) • 1).PosSemidef := by
  have hs : ε ^ 2 ≤ 1 / 4 := by
    have hsq := (sq_le_sq₀ hε.le (by norm_num : 0 ≤ (1 / 4 : ℝ))).2 hsmall
    linarith
  have hweight : 0 ≤ 1 - ε ^ 2 := by linarith
  have hterm : 0 ≤ ε ^ 2 * (1 - ε ^ 2) := by positivity
  have hcenter : (pencil (distinctStorage U ε) a b W (4 / 3) -
      ((1 - ε ^ 2) * (ε * μ) - ε ^ 2) • 1).PosSemidef := by
    rw [distinctStorage, pencil_terminal_center_mix]
    convert ((h.smul hweight).add (J0_add_one_posSemidef.smul (sq_nonneg ε))).add
      ((terminalPenalty_posSemidef U).smul hterm) using 1
    module
  have h1 : ε ^ 2 ≤ ε * μ / 4 := by
    have h' := mul_le_mul_of_nonneg_right (show ε ≤ μ / 4 by linarith) hε.le
    nlinarith only [h']
  have h2 := mul_le_mul_of_nonneg_right hs (mul_nonneg hε.le hμ.le)
  have hrelax : ε * μ / 2 ≤ (1 - ε ^ 2) * (ε * μ) - ε ^ 2 := by
    nlinarith only [h1, h2]
  have hrestored := pencil_restore_margin hl hu (sq_nonneg ε) hη (psd_weaken hcenter hrelax)
  apply psd_weaken hrestored
  have h' := mul_le_mul_of_nonneg_right (show (96 / 5 : ℝ) * ε ≤ μ / 4 by linarith) hε.le
  nlinarith only [h']

/-- The distinct-frequency arc from its quantitative endpoint-sum gap. It
moves both frequencies inward before spending quadratic slack on storage and `t`. -/
theorem distinct_arc_of_gap {U : Mat4} {a b W ρ ε : ℝ}
    (hf : TerminalFeasible U a b W ρ) (hr : 1 < ρ)
    (hgap : (pencil U a b W (4 / 3) + pencil U a b (W * ρ) (4 / 3) -
       distinctGap ρ • 1).PosSemidef)
    (hε : 0 < ε) (hcap : ε ≤ 5 * distinctGap ρ / 384) :
    ArcMargins (distinctStorage U ε) a b (distinctLower W ρ ε) (distinctRatio W ρ ε)
      (restoredParameter ε) ((7 / 10) * ε ^ 2) ((4 / 5) * ε ^ 2) (distinctGap ρ * ε / 4) := by
  let μ := distinctGap ρ
  have hμ : 0 < μ := mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hr))
  have hμ' : μ ≤ 1 := by
    have hsq := (sq_le_sq₀ (sub_nonneg.mpr hr.le) (by norm_num : 0 ≤ (2 / 5 : ℝ))).2
      (show ρ - 1 ≤ 2 / 5 by linarith only [hf.rho_upper])
    dsimp [μ, distinctGap]
    nlinarith only [hsq]
  have hsmall : ε ≤ 1 / 4 := by linarith
  have hsmall' : ε < 1 / 2 := by linarith
  obtain ⟨ht, ht', hη⟩ := restored_signs hε hsmall
  have hd : 0 < W * ρ - W := by
    rw [← mul_sub_one]
    exact mul_pos hf.w_pos (sub_pos.mpr hr)
  have hw : W ≤ distinctLower W ρ ε := le_add_of_nonneg_right (mul_nonneg hε.le hd.le)
  have hw' : 0 < distinctLower W ρ ε := hf.w_pos.trans_le hw
  have hsep : distinctLower W ρ ε < distinctUpper W ρ ε := by
    have hprod := mul_pos (show 0 < 1 - 2 * ε by linarith) hd
    dsimp [distinctLower, distinctUpper]
    nlinarith only [hprod]
  have hρ : 1 < distinctRatio W ρ ε := by
    rw [distinctRatio, lt_div_iff₀ hw', one_mul]
    exact hsep
  have hρ' : distinctRatio W ρ ε < 7 / 5 := by
    apply lt_trans _ hf.rho_upper
    rw [distinctRatio, div_lt_iff₀ hw']
    have hWρ := mul_le_mul_of_nonneg_right hw (show 0 ≤ ρ by linarith)
    exact (sub_lt_self _ (mul_pos hε hd)).trans_le (by simpa only [mul_comm] using hWρ)
  have hwv : distinctLower W ρ ε * distinctRatio W ρ ε = distinctUpper W ρ ε := by
    unfold distinctRatio
    field_simp
  have hwl : distinctLower W ρ ε = (1 - ε) * W + ε * (W * ρ) := by
    unfold distinctLower
    ring
  have hwv' : distinctUpper W ρ ε = (1 - ε) * (W * ρ) + ε * W := by
    unfold distinctUpper
    ring
  obtain ⟨hl, hu⟩ := distinct_storage_margins hsmall hε.le hf.storage_lower hf.storage_upper
  have hl' := psd_weaken hl (by positivity : 0 ≤ (7 / 10 : ℝ) * ε ^ 2)
  have hu' := psd_weaken hu (by positivity : 0 ≤ (4 / 5 : ℝ) * ε ^ 2)
  simp only [zero_smul, sub_zero] at hl' hu'
  refine ⟨hw', hρ, hρ', ht, ht', by positivity, by positivity, by positivity, hl, hu, ?_, ?_⟩
  · apply distinct_restore hε hsmall hcap hμ hη hl' hu'
    rw [hwl, pencil_terminal_frequency_mix]
    exact mix_margin hf.pencil_w hgap hε.le hsmall'.le
  · rw [hwv]
    apply distinct_restore hε hsmall hcap hμ hη hl' hu'
    rw [hwv', pencil_terminal_frequency_mix]
    exact mix_margin hf.pencil_v (by simpa only [add_comm] using hgap) hε.le hsmall'.le

/-- At collision the new upper endpoint is a quadratic relative increment. -/
def collisionRatio (ε : ℝ) : ℝ := 1 + ε ^ 2

private theorem collision_perspective_margin {U U₁ : Mat4} {a b W W₁ ε η : ℝ}
    (hW : 0 < W) (hW₁ : W ≤ W₁) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hF : (pencil U a b W (4 / 3)).PosSemidef)
    (hA : (pencil U₁ a b W₁ (4 / 3) - (η / 2) • 1).PosSemidef) :
    (pencil (interpolatedStorage U U₁ W W₁ ε) a b (interpolatedFrequency W W₁ ε) (4 / 3) -
      (ε * (η / 2)) • 1).PosSemidef := by
  let C : Mat4 := (6 / 5 : ℝ) • 1
  let Y := (1 - ε) • (W • (U - C)) + ε • (W₁ • (U₁ - C))
  let q := (1 - ε) * W ^ 2 + ε * W₁ ^ 2
  let Wε := interpolatedFrequency W W₁ ε
  let Uε := interpolatedStorage U U₁ W W₁ ε
  have hW₁' : 0 < W₁ := hW.trans_le hW₁
  have hWε : 0 < Wε := (interpolationWeights_nonneg hW hW₁ hε hε').1
  have hsq : Wε ^ 2 = q := Real.sq_sqrt (show 0 ≤ q by dsimp [q]; positivity)
  have hY : Wε • (Uε - C) = Y := by
    change Wε • (C + Wε⁻¹ • Y - C) = Y
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hWε.ne', one_smul]
  have hzero : (terminalPencil (W • (U - C)) a b 1 (W ^ 2) - (0 : ℝ) • 1).PosSemidef := by
    dsimp only [C]
    rw [terminalPencil_eq_pencil_at_four_thirds U a b 1 hW.ne', one_mul, zero_smul, sub_zero]
    exact hF
  have hone : (terminalPencil (W₁ • (U₁ - C)) a b 1 (W₁ ^ 2) - (η / 2) • 1).PosSemidef := by
    dsimp only [C]
    rw [terminalPencil_eq_pencil_at_four_thirds U₁ a b 1 hW₁'.ne', one_mul]
    exact hA
  have hmid : (terminalPencil Y a b 1 q - (ε * (η / 2)) • 1).PosSemidef := by
    simpa only [mul_zero, zero_add] using terminalPencil_interpolate_margin
      (W • (U - C)) (W₁ • (U₁ - C)) a b 1 (sq_pos_of_pos hW) (sq_pos_of_pos hW₁')
      hε hε' hzero hone
  have heq := terminalPencil_eq_pencil_at_four_thirds Uε a b 1 hWε.ne'
  change terminalPencil (Wε • (Uε - C)) a b 1 (Wε ^ 2) = _ at heq
  rw [hY, hsq, one_mul] at heq
  rw [heq] at hmid
  exact hmid

/-- The collision arc mixes the verified perspective points before splitting
the frequencies and restoring `t` at quadratic cost. -/
theorem collision_arc_of_anchor {U U₁ : Mat4} {a b W W₁ ε η : ℝ}
    (hf : TerminalFeasible U a b W 1) (hW₁ : W ≤ W₁) (hη : 0 < η) (hη' : η ≤ 1 / 10)
    (hl₁ : (U₁ - (1 / 2 : ℝ) • 1 - (1 / 5 : ℝ) • 1).PosSemidef)
    (hu₁ : ((2 : ℝ) • 1 - U₁ - (3 / 10 : ℝ) • 1).PosSemidef)
    (hA : (pencil U₁ a b W₁ (4 / 3) - (η / 2) • 1).PosSemidef)
    (hε : 0 < ε) (hcap : ε ≤ 5 * η / 428) :
    ArcMargins (interpolatedStorage U U₁ W W₁ ε) a b (interpolatedFrequency W W₁ ε)
      (collisionRatio ε) (restoredParameter ε) (ε / 5) (3 * ε / 10) (η * ε / 4) := by
  let Wε := interpolatedFrequency W W₁ ε
  let Uε := interpolatedStorage U U₁ W W₁ ε
  have hsmall : ε ≤ 1 / 4 := by linarith
  have hweight : ε ≤ 1 := by linarith
  have hw : 0 < Wε := (interpolationWeights_nonneg hf.w_pos hW₁ hε.le hweight).1
  obtain ⟨ht, ht', hs⟩ := restored_signs hε hsmall
  have hr : 1 < collisionRatio ε := by unfold collisionRatio; linarith [sq_pos_of_pos hε]
  have hr' : collisionRatio ε < 7 / 5 := by unfold collisionRatio; linarith
  obtain ⟨hl, hu⟩ := interpolatedStorage_margin U U₁ hf.w_pos hW₁ hε.le hweight
    (by norm_num) (by norm_num) hf.storage_lower hf.storage_upper hl₁ hu₁
  have hl' := psd_weaken hl (by positivity : 0 ≤ ε * (1 / 5 : ℝ))
  have hu' := psd_weaken hu (by positivity : 0 ≤ ε * (3 / 10 : ℝ))
  simp only [zero_smul, sub_zero] at hl' hu'
  have hWm := collision_perspective_margin hf.w_pos hW₁ hε.le hweight hf.pencil_w hA
  have hWpsd := psd_weaken hWm (by positivity : 0 ≤ ε * (η / 2))
  simp only [zero_smul, sub_zero] at hWpsd
  have hVm := pencil_terminal_frequency_increase (sq_nonneg ε) hWpsd hWm
  have hcost : (107 / 5 : ℝ) * ε ^ 2 ≤ η * ε / 4 := by
    have h' := mul_le_mul_of_nonneg_right (show (107 / 5 : ℝ) * ε ≤ η / 4 by linarith) hε.le
    nlinarith only [h']
  have hlm : (Uε - (1 / 2 : ℝ) • 1 - (ε / 5) • 1).PosSemidef := by
    convert hl using 1
    module
  have hum : ((2 : ℝ) • 1 - Uε - (3 * ε / 10) • 1).PosSemidef := by
    convert hu using 1
    module
  refine ⟨hw, hr, hr', ht, ht', by positivity, by positivity, by positivity, hlm, hum, ?_, ?_⟩
  · apply psd_weaken (pencil_restore_margin hl' hu' (sq_nonneg ε) hs hWm)
    nlinarith only [hcost, sq_nonneg ε]
  · rw [mul_comm Wε, collisionRatio]
    apply psd_weaken (pencil_restore_margin hl' hu' (sq_nonneg ε) hs hVm)
    nlinarith only [hcost]

end Mhd.RankOneKypRecoveryArcs
