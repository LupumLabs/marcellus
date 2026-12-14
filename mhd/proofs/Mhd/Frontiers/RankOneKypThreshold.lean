import Mhd.Frontiers.RankOneKypFiniteSearch

/-! The terminal cost-200 decision as twelve polynomial signs on a closed box. -/

namespace Mhd.RankOneKypThreshold

open RankOneKypLowerCertificates ReducedPoint RankOneKypRecoveryArcs
open RankOneKypTailBounds RankOneKypOuterProjection RankOneKypFiniteSearch
open RankOneKypRotationTail RankOneKypSparseChart RankOneKypSparseLift RankOneKypCostSaturation

noncomputable section

variable {p : ReducedPoint}

private theorem scaled_v_bound (h : OuterFeasible p) (hc : p.cost ≤ 200) :
    -(7 / 16) ≤ P p ∧ P p ≤ 7 / 16 := by
  have hw := transverse_lt h (k := 5 / 8) (by norm_num) (by linarith only [hc])
  exact abs_le.mp (hw.le.trans (by linarith only [h.Z_upper]))

/-- The (1,1) direction in block 23 and the other two diagonals
absorb the off-diagonal Gram term without an absolute-value loss. -/
private theorem residual_lower (h : OuterFeasible p) : -(1 / 5) ≤ R₂ p := by
  have he : Endpoint p 1 := ⟨h.diag_one, h.det14_one, h.det23_one⟩
  have hf := he.form23 1 1
  have ht := OuterFeasible.trace_eq (p := p) 1
  have heq : p.p23 1 = 2 * R₂ p - 15 / 4 * p.w * p.y := by
    dsimp [p23, R₂, a, b, X, Z, P]
    field_simp [h.W_pos.ne']
  linarith only [hf, ht, heq, h.diag_one.1, h.diag_one.2.2.2,
    sq_nonneg p.z, sq_nonneg (p.w + p.y), sq_nonneg p.y]

/-- A large X would make both rotations small. The resulting bound on
aZ - bV contradicts the 23 direction. -/
private theorem scaled_x_bound (h : OuterFeasible p) (hA : 0 < p.A) (hB : 0 < p.B)
    {v L : ℝ} (hv : -v ≤ P p) (hv0 : 0 ≤ v)
    (hL : 9 / 10 ≤ L) (hgap : 11 / 20 + 3 / 4 * v < L) : X p < L := by
  by_contra! hx
  have ha := h.a_pos hA
  have hb := h.b_pos hB
  have ha' : a p ≤ 1 / 2 := by
    linarith only [h.α_eq_aX, h.α_upper, mul_le_mul_of_nonneg_left (hL.trans hx) ha.le]
  have hb' : b p ≤ 3 / 4 := by
    rcases le_total 1 (a p + b p) with hs | hs
    · linarith only [ha', (abs_lt.mp (h.rotation_diff_of_sum hA hB hs)).1]
    · linarith only [hs, (abs_lt.mp (h.rotation_diff hA hB)).1]
  have hr := residual_lower h
  unfold R₂ at hr
  linarith only [hx, hr, ha', mul_le_mul_of_nonneg_left h.Z_upper ha.le,
    mul_le_mul_of_nonneg_left hv hb.le, mul_le_mul_of_nonneg_right hb' hv0, hgap]

theorem scaled_x_lt (h : OuterFeasible p) (hA : 0 < p.A) (hB : 0 < p.B)
    (hc : p.cost ≤ 200) : X p < 9 / 10 :=
  scaled_x_bound h hA hB (scaled_v_bound h hc).1 (by norm_num) le_rfl (by norm_num)

/-- V retains both signs. Every storage interval is independent of the tail radius. -/
structure SearchBox (s : ScaledStorage) (left right ρ : ℝ) : Prop where
  left_rotation : 5 / 18 ≤ left ∧ left ≤ 2
  right_rotation : 3 / 10 ≤ right ∧ right ≤ 2
  ratio : 1 ≤ ρ ∧ ρ ≤ ratioCap
  x : 1 / 8 ≤ s.X ∧ s.X ≤ 9 / 10
  z : 1 / 2 ≤ s.Z ∧ s.Z ≤ 7 / 10
  v : -(7 / 16) ≤ s.V ∧ s.V ≤ 7 / 16
  t : -(1 / 2) ≤ s.T ∧ s.T ≤ -(3 / 40)

theorem search_box (h : OuterFeasible p) (hA : 0 < p.A) (hB : 0 < p.B) (hc : p.cost ≤ 200) :
    SearchBox (ScaledStorage.encode p) (a p) (b p) p.ρ := by
  have hJ : p.cost ≤ 231 := by linarith
  have hf := h.scaled_cost_bound
  have hz : 1 / 4 ≤ Z p ^ 2 := by nlinarith only [h.Z_lower, sq_nonneg (Z p - 1 / 2)]
  have ht : -(1 / 2) ≤ T p := by
    nlinarith only [hc, hz, hf, sq_nonneg (P p), sq_nonneg (T p + 1 / 2)]
  have hx := scaled_x_lt h hA hB hc
  have ha : 5 / 18 ≤ a p := by
    linarith only [h.α_lower, h.α_eq_aX, mul_le_mul_of_nonneg_left hx.le (h.a_pos hA).le]
  have hb : 3 / 10 ≤ b p := by
    linarith only [h.β_lower, h.β_eq_neg_bT, mul_le_mul_of_nonneg_left ht (h.b_pos hB).le]
  obtain ⟨hal, hbl⟩ := rotation_200 h hA hB hc
  have hx' : 1 / 8 ≤ X p := by
    linarith only [h.α_lower, h.α_eq_aX,
      mul_le_mul_of_nonneg_right hal.le (show 0 ≤ X p from (mul_pos h.W_pos (h.x_pos hA)).le)]
  have ht' : T p ≤ -(3 / 40) := by
    linarith only [h.β_lower, h.β_eq_neg_bT,
      mul_le_mul_of_nonpos_right hbl.le
        (show T p ≤ 0 from (mul_neg_of_pos_of_neg h.W_pos (h.y_neg hB)).le)]
  exact ⟨⟨ha, hal.le⟩, ⟨hb, hbl.le⟩, ⟨h.rho_one_le, (ratio_lt_cap h hJ).le⟩,
    ⟨hx', hx.le⟩, ⟨h.Z_lower, h.Z_upper⟩, scaled_v_bound h hc, ⟨ht, ht'⟩⟩

/-- A single outward grid enclosure works for every positive cap through 220. -/
structure CapBox (s : ScaledStorage) (left right ρ : ℝ) : Prop where
  left_rotation : 1 / 4 ≤ left ∧ left ≤ 9 / 4
  right_rotation : 3 / 10 ≤ right ∧ right ≤ 9 / 4
  ratio : 1 ≤ ρ ∧ ρ ≤ ratioCap
  x : 1 / 10 ≤ s.X ∧ s.X ≤ 1
  z : 1 / 2 ≤ s.Z ∧ s.Z ≤ 7 / 10
  v : -(1 / 2) ≤ s.V ∧ s.V ≤ 1 / 2
  t : -(1 / 2) ≤ s.T ∧ s.T ≤ -(3 / 50)

theorem cap_box (h : OuterFeasible p) (hA : 0 < p.A) (hB : 0 < p.B) (hc : p.cost ≤ 220) :
    CapBox (ScaledStorage.encode p) (a p) (b p) p.ρ := by
  have hw := transverse_lt h (k := 5 / 7) (by norm_num) (by linarith only [hc])
  have hv : -(1 / 2) ≤ P p ∧ P p ≤ 1 / 2 := abs_le.mp (hw.le.trans (by linarith only [h.Z_upper]))
  have hx := scaled_x_bound h hA hB hv.1 (by norm_num) (L := 1) (by norm_num) (by norm_num)
  have hz : 1 / 4 ≤ Z p ^ 2 := by nlinarith only [h.Z_lower, sq_nonneg (Z p - 1 / 2)]
  have ht : -(1 / 2) ≤ T p := by
    nlinarith only [hc, hz, h.scaled_cost_bound, sq_nonneg (P p), sq_nonneg (T p + 1 / 2)]
  have ha : 1 / 4 ≤ a p := by
    linarith only [h.α_lower, h.α_eq_aX, mul_le_mul_of_nonneg_left hx.le (h.a_pos hA).le]
  have hb : 3 / 10 ≤ b p := by
    linarith only [h.β_lower, h.β_eq_neg_bT, mul_le_mul_of_nonneg_left ht (h.b_pos hB).le]
  obtain ⟨hal, hbl⟩ := rotation_220 h hA hB hc
  have hx' : 1 / 10 ≤ X p := by
    linarith only [h.α_lower, h.α_eq_aX,
      mul_le_mul_of_nonneg_right hal.le (show 0 ≤ X p from (mul_pos h.W_pos (h.x_pos hA)).le)]
  have ht' : T p ≤ -(3 / 50) := by
    linarith only [h.β_lower, h.β_eq_neg_bT, mul_le_mul_of_nonpos_right hbl.le
      (show T p ≤ 0 from (mul_neg_of_pos_of_neg h.W_pos (h.y_neg hB)).le)]
  exact ⟨⟨ha, hal.le⟩, ⟨hb, hbl.le⟩, ⟨h.rho_one_le, (ratio_lt_cap h (by linarith only [hc])).le⟩,
    ⟨hx', hx.le⟩, ⟨h.Z_lower, h.Z_upper⟩, hv, ⟨ht, ht'⟩⟩

/-- Sign folding moves the coordinates and rotations together. Saturation
leaves every scaled entry of the folded point unchanged. -/
theorem reduce_outer (h : OuterFeasible p) (hc : p.cost ≤ 200) :
    ∃ s left right ρ, SearchBox s left right ρ ∧ At200 s left right ρ := by
  have hf := h.fold_feasible
  have hj : (signFold p).cost ≤ 200 := hc
  refine ⟨_, _, _, _, search_box hf h.fold_A_pos h.fold_B_pos hj, ?_⟩
  apply (at200_iff_lift hf.rho_one_le hf.rho_lt).mpr
  have hl := lift_outer (a := a (signFold p)) (b := b (signFold p)) hf
    (mul_div_cancel₀ _ hf.W_pos.ne').symm (mul_div_cancel₀ _ hf.W_pos.ne').symm
  exact saturate hl (by rwa [← RankOneKypCostSaturation.cost_eq])

/-- The bounded polynomial decision has exactly the full terminal witnesses
up to projection, sign folding and saturation. -/
theorem terminal_iff_bounded :
    (∃ U a b W ρ, TerminalFeasible U a b W ρ ∧ 32 * W ^ 2 * ρ * (7 - 5 * ρ) ≤ 200) ↔
      ∃ s left right ρ, SearchBox s left right ρ ∧ At200 s left right ρ := by
  constructor
  · rintro ⟨U, a, b, W, ρ, h, hc⟩
    exact reduce_outer (outer_of_terminal h) hc
  · rintro ⟨s, left, right, ρ, hb, h⟩
    have hu : ρ < 7 / 5 := hb.ratio.2.trans_lt (by norm_num [ratioCap, frequencyCap])
    obtain ⟨U, W, hf, hc⟩ := terminal_200_iff.mpr ⟨hb.ratio.1, hu, s, h⟩
    exact ⟨U, left, right, W, ρ, hf, hc⟩

/-- Empty bounded search implies strict exclusion even at equality. -/
theorem strict_exclusion
    (empty : ∀ s left right ρ, SearchBox s left right ρ → ¬ At200 s left right ρ)
    {U : Matrix (Fin 4) (Fin 4) ℝ} {a b W ρ t m : ℝ}
    (h : RankOneKypWitness.StrictFeasible U a b W ρ t m) :
    200 < 32 * W ^ 2 * ρ * (7 - 5 * ρ) := by
  by_contra! hc
  obtain ⟨s, l, r, ρ', hb, ht⟩ := reduce_outer (outer_of_strict h) hc
  exact empty s l r ρ' hb ht

end
end Mhd.RankOneKypThreshold
