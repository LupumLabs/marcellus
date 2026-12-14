import Mhd.Frontiers.RankOneKypRotationWindow
import Mhd.Frontiers.RankOneKypMovingInverse

/-! An exact saturated test for a cheaper point or a second minimizer. -/

namespace Mhd.RankOneKypCompetitor

open RankOneKypMovingInverse RankOneKypLowerCertificates RankOneKypCollisionBase RankOneKypZeroFace
open RankOneKypTailBounds RankOneKypOuterProjection RankOneKypRecoveryArcs
open RankOneKypSparseLift RankOneKypRotation RankOneKypCostSaturation

noncomputable section

/-- A tie away from the center matters as much as a strict improvement. -/
def Competitor (r : Root) (ρ : ℝ) : Prop :=
  ∃ U a b W, TerminalFeasible U a b W ρ ∧ 0 ≤ a ∧ 0 ≤ b ∧
    (ofStorage U a b W ρ).cost ≤ r.point.cost ∧
    ¬ (U = storage r.point ∧ a = r.A / r.W ∧ b = r.B / r.W ∧ W = r.W ∧ ρ = 1)

/-- Strict interior of the projected trace ellipsoid at saturated scale. -/
def Interior (f : Fiber) (q : ℝ) : Prop :=
  15 / 4 * (f.Z ^ 2 + f.V ^ 2 + 2 * f.Y ^ 2) < 4 / 5 * q

private theorem interior_of_competitor {p : ReducedPoint} {q : ℝ}
    (hw : 0 < p.W) (ht : 0 < traceSlack p) (hq : p.W ^ 2 ≤ q) (P B : ℝ) :
    Interior ⟨p.W * p.z, p.W * p.w, -(p.W * p.y), P, B⟩ q := by
  simp only [Interior, neg_sq]
  unfold traceSlack at ht
  linarith only [mul_pos (sq_pos_of_pos hw) ht, hq]

theorem recover {ρ q : ℝ} {f : Fiber} (hl : 1 ≤ ρ) (hu : ρ < 7 / 5)
    (hq : 0 < q) (hv : f.Valid) (hpass : f.passes ρ q) :
    ∃ X a b, 0 < a ∧ 0 < b ∧ Feasible ⟨X, f.Z, f.V, -f.Y⟩ a b ρ q := by
  have hr : 0 < ρ := zero_lt_one.trans_le hl
  obtain ⟨H, K, X, hc', ha⟩ := (Fiber.passes_iff hv hr hq).mp hpass
  let s := f.slice H K
  have hs : s.Valid := ⟨hv.chart.transverse, hv.chart.left, hv.chart.right⟩
  obtain ⟨a, b, ha', hb', he⟩ := hc'.recover hs
  let w := s.storage X f.Y
  have h₀ : (Slice.encode w a b).admissible (-w.T) ρ q := by
    rw [show Slice.encode w a b = s from he]
    simpa only [w, Slice.storage, neg_neg] using ha
  have hf : Feasible w a b ρ q := ⟨hl, hu, Slice.encode_lifted.mp h₀.1,
    Slice.encode_lifted.mp h₀.2⟩
  exact ⟨X, a, b, ha', hb', hf⟩

private theorem scaled_trace {q : ℝ} (hq : 0 < q) (f : Fiber) (X a b ρ : ℝ) :
    let w : ScaledStorage := ⟨X, f.Z, f.V, -f.Y⟩
    let W := Real.sqrt q
    traceSlack (ofStorage (storage (w.decode a b W ρ)) a b W ρ) * q =
      4 / 5 * q - 15 / 4 * (f.Z ^ 2 + f.V ^ 2 + 2 * f.Y ^ 2) := by
  change (4 / 5 - 15 / 4 * ((f.Z / Real.sqrt q) ^ 2 + (f.V / Real.sqrt q) ^ 2 +
    2 * (-f.Y / Real.sqrt q) ^ 2)) * q = _
  rw [div_pow, div_pow, div_pow, neg_sq, Real.sq_sqrt hq.le]
  field_simp

/-- Saturation preserves strictly positive trace. This first reduction uses no inverse estimate. -/
theorem competitor_iff (r : Root) (ρ : ℝ) :
    Competitor r ρ ↔ 1 ≤ ρ ∧ ρ < 11 / 10 ∧
      ∃ f : Fiber, f.Valid ∧ 1 / 5 < f.V / f.Z ∧ f.V / f.Z < 7 / 15 ∧
        Interior f (r.point.cost / coefficient ρ) ∧ f.passes ρ (r.point.cost / coefficient ρ) := by
  have hc : r.point.cost ≤ 2293 / 10 := by linarith only [r.cost_bounds.2]
  constructor
  · rintro ⟨U, a, b, W, hf, ha, hb, hj, hn⟩
    let p := ofStorage U a b W ρ
    have h : OuterFeasible p := outer_of_terminal hf
    have ht : 0 < traceSlack p := by
      have he : traceSlack p ≠ 0 := fun hz =>
        hn ((RankOneKypZeroFace.terminal_sublevel_iff r).mp ⟨hf, ha, hb, hz, hj⟩)
      have hn₀ := (abs_nonneg _).trans (ratio_gap h.diag_one h.diag_rho)
      exact lt_of_le_of_ne (by linarith only [hn₀]) (Ne.symm he)
    have hA : 0 < p.A := by
      simpa only [signFold_A, abs_of_nonneg (show 0 ≤ p.A from mul_nonneg hf.w_pos.le ha)]
        using h.fold_A_pos
    have hB : 0 < p.B := by
      simpa only [signFold_B, abs_of_nonneg (show 0 ≤ p.B from mul_nonneg hf.w_pos.le hb)]
        using h.fold_B_pos
    have hr := RankOneKypOpening.rho_lt_of_cost_le_229_3 h (hj.trans hc)
    obtain ⟨hl, hu⟩ := RankOneKypOpening.ratio_bounds_of_cost_le_229_3 h hA hB (hj.trans hc)
    have hZ : |P p| < Z p := by
      simpa only [one_mul] using RankOneKypRotationTail.transverse_lt h (k := 1) zero_lt_one
        (by linarith only [show p.cost ≤ r.point.cost from hj, hc])
    let w := ScaledStorage.encode p
    let s := Slice.encode w a b
    let f : Fiber := ⟨w.Z, w.V, -w.T, s.P, s.B⟩
    have hx : 0 < w.X := mul_pos hf.w_pos (h.x_pos hA)
    have hy : w.T < 0 := mul_neg_of_pos_of_neg hf.w_pos (h.y_neg hB)
    have ha' : 0 < a := pos_of_mul_pos_right hA hf.w_pos.le
    have hb' : 0 < b := pos_of_mul_pos_right hB hf.w_pos.le
    have hv : f.Valid := ⟨⟨hZ, mul_pos ha' hx,
      neg_pos.mpr (mul_neg_of_pos_of_neg hb' hy)⟩, neg_pos.mpr hy⟩
    have hcost : coefficient ρ * W ^ 2 ≤ r.point.cost := by
      rwa [← RankOneKypCostSaturation.cost_eq]
    have hq := saturate (lift_terminal hf) hcost
    have hw := (le_div_iff₀ (coefficient_pos hf.rho_lower hf.rho_upper)).mpr
      ((mul_comm ..).trans_le hcost)
    refine ⟨hf.rho_lower, hr, f, hv, hl, hu, interior_of_competitor h.W_pos ht hw _ _, ?_⟩
    exact (Fiber.passes_iff hv h.rho_pos hq.scale_pos).mpr
      ⟨s.H, s.K, w.X, Slice.encode_compatible hx hy, Slice.encode_lifted.mpr hq.first,
        Slice.encode_lifted.mpr hq.second⟩
  · rintro ⟨hl, hu, f, hv, _, _, ht, hpass⟩
    have hρ : ρ < 7 / 5 := by linarith
    have hk := coefficient_pos hl hρ
    let q := r.point.cost / coefficient ρ
    have hq : 0 < q := div_pos (by linarith only [r.cost_bounds.1]) hk
    obtain ⟨X, a, b, ha', hb', hf⟩ := recover hl hρ hq hv hpass
    refine ⟨_, _, _, _, hf.reconstruct, ha'.le, hb'.le, ?_, ?_⟩
    · change 32 * Real.sqrt q ^ 2 * ρ * (7 - 5 * ρ) ≤ r.point.cost
      rw [RankOneKypCostSaturation.cost_eq, Real.sq_sqrt hq.le,
        show q = r.point.cost / coefficient ρ from rfl,
        mul_div_cancel₀ _ hk.ne']
    · intro heq
      have hz := ((RankOneKypZeroFace.terminal_sublevel_iff r).mpr heq).2.2.2.1
      have he := scaled_trace hq f X a b ρ
      dsimp only at he
      rw [hz, zero_mul] at he
      exact (sub_pos.mpr ht).ne he

/-- Closed ellipsoid for the remote search. The boundary is included. -/
def Remote (f : Fiber) (q : ℝ) : Prop :=
  15 / 4 * (f.Z ^ 2 + f.V ^ 2 + 2 * f.Y ^ 2) ≤ (4 / 5 - cutoff) * q

theorem Remote.interior {f : Fiber} {q : ℝ} (h : Remote f q) (hq : 0 < q) : Interior f q :=
  lt_of_le_of_lt h (mul_lt_mul_of_pos_right (sub_lt_self _ cutoff_pos) hq)

/-- A common tuple remains a witness when the price is rounded upwards. -/
theorem Remote.raise {f : Fiber} {ρ q q' : ℝ} (h : Remote f q) (hv : f.Valid)
    (hr : 0 < ρ) (hq : 0 < q) (hle : q ≤ q') (hp : f.passes ρ q) :
    Remote f q' ∧ f.passes ρ q' := by
  obtain ⟨H, K, X, hx, h₁, h₂⟩ := (Fiber.passes_iff hv hr hq).mp hp
  refine ⟨le_trans h (mul_le_mul_of_nonneg_left hle (by unfold cutoff; norm_num)),
    (Fiber.passes_iff hv hr (hq.trans_le hle)).mpr ⟨H, K, X, hx, ?_, ?_⟩⟩
  · exact ⟨Block.mono _ h₁.1 hle, Block.mono _ h₁.2 hle⟩
  · exact ⟨Block.mono _ h₂.1 hle, Block.mono _ h₂.2 hle⟩

private theorem remote_of_interior (r : Root) {f : Fiber} {ρ : ℝ}
    (hl : 1 ≤ ρ) (hu : ρ < 11 / 10) (hv : f.Valid)
    (ht : Interior f (r.point.cost / coefficient ρ))
    (hp : f.passes ρ (r.point.cost / coefficient ρ)) :
    Remote f (r.point.cost / coefficient ρ) := by
  have hr : ρ < 7 / 5 := by linarith
  have hk := coefficient_pos hl hr
  let q := r.point.cost / coefficient ρ
  have hq : 0 < q := div_pos (by linarith only [r.cost_bounds.1]) hk
  obtain ⟨X, a, b, ha, hb, hf⟩ := recover hl hr hq hv hp
  let w : ScaledStorage := ⟨X, f.Z, f.V, -f.Y⟩
  let p := ofStorage (storage (w.decode a b (Real.sqrt q) ρ)) a b (Real.sqrt q) ρ
  have hc : p.cost = r.point.cost := by
    change 32 * Real.sqrt q ^ 2 * ρ * (7 - 5 * ρ) = _
    rw [RankOneKypCostSaturation.cost_eq, Real.sq_sqrt hq.le,
      show q = r.point.cost / coefficient ρ from rfl, mul_div_cancel₀ _ hk.ne']
  have he : traceSlack p * q =
      4 / 5 * q - 15 / 4 * (f.Z ^ 2 + f.V ^ 2 + 2 * f.Y ^ 2) := scaled_trace hq f X a b ρ
  have hw := Real.sqrt_pos.mpr hq
  rcases center_or_remote r (outer_of_terminal hf.reconstruct) (mul_pos hw ha)
      (mul_pos hw hb) hc with h | h
  · have hz : traceSlack p = 0 := by
      rw [show p = r.point from h]
      dsimp only [traceSlack, Root.point]
      rw [r.trace_sq]
      norm_num
    rw [hz, zero_mul] at he
    exact absurd he (sub_pos.mpr ht).ne
  · change cutoff < traceSlack p at h
    change _ ≤ (4 / 5 - cutoff) * q
    linarith only [he, mul_lt_mul_of_pos_right h hq]

/-- The five-coordinate search, with the collision separated by a uniform margin. -/
def RemoteSearch (C ρ : ℝ) : Prop :=
  1 ≤ ρ ∧ ρ < 11 / 10 ∧
    ∃ f : Fiber, f.Valid ∧ 1 / 5 < f.V / f.Z ∧ f.V / f.Z < 7 / 15 ∧
      Remote f (C / coefficient ρ) ∧ f.passes ρ (C / coefficient ρ)

theorem competitor_iff_remote (r : Root) (ρ : ℝ) :
    Competitor r ρ ↔ RemoteSearch r.point.cost ρ := by
  rw [competitor_iff]
  constructor
  · rintro ⟨hl, hu, f, hv, ha, hb, ht, hp⟩
    exact ⟨hl, hu, f, hv, ha, hb, remote_of_interior r hl hu hv ht hp, hp⟩
  · rintro ⟨hl, hu, f, hv, ha, hb, ht, hp⟩
    have hq := div_pos (show 0 < r.point.cost by linarith only [r.cost_bounds.1])
      (coefficient_pos hl (by linarith only [hu]))
    exact ⟨hl, hu, f, hv, ha, hb, ht.interior hq, hp⟩

/-- Only exclusion transports back from the rational ceiling. -/
theorem Competitor.at_ceiling {r : Root} {ρ : ℝ} (h : Competitor r ρ) :
    RemoteSearch (229268907503 / 10 ^ 9) ρ := by
  obtain ⟨hl, hu, f, hv, ha, hb, ht, hp⟩ := (competitor_iff_remote r ρ).mp h
  have hk := coefficient_pos hl (by linarith only [hu])
  have hq := div_pos (show 0 < r.point.cost by linarith only [r.cost_bounds.1]) hk
  exact ⟨hl, hu, f, hv, ha, hb, ht.raise hv (zero_lt_one.trans_le hl) hq
    (div_le_div_of_nonneg_right (by linarith only [r.cost_bounds.2]) hk.le) hp⟩

/-- The saturated center itself passes the positive-trace test at the
rational ceiling. The closed remote constraint rejects it. -/
theorem rounded_center (r : Root) :
    let q := (229268907503 / 10 ^ 9) / coefficient 1
    ∃ f : Fiber, f.Valid ∧ 1 / 5 < f.V / f.Z ∧ f.V / f.Z < 7 / 15 ∧
      f.passes 1 q ∧ Interior f q ∧ ¬Remote f q := by
  let w := ScaledStorage.encode r.point
  let a := r.A / r.W
  let b := r.B / r.W
  let s := Slice.encode w a b
  let f : Fiber := ⟨w.Z, w.V, -w.T, s.P, s.B⟩
  have hw := r.W_pos
  have hz : 0 < w.Z := mul_pos hw r.z_pos
  have hv : 0 < w.V := mul_pos hw r.w_pos
  have hy : w.T < 0 := mul_neg_of_pos_of_neg hw r.y_neg
  have hx : 0 < w.X := mul_pos hw r.x_pos
  have hl : 1 / 5 * w.Z < w.V := by
    change 1 / 5 * (r.W * r.z) < r.W * r.w
    linarith only [mul_lt_mul_of_pos_left
      (show 1 / 5 * r.z < r.w by linarith only [r.w_bounds.1, r.z_bounds.2]) hw]
  have hu : w.V < 7 / 15 * w.Z := by
    change r.W * r.w < 7 / 15 * (r.W * r.z)
    linarith only [mul_lt_mul_of_pos_left
      (show r.w < 7 / 15 * r.z by linarith only [r.w_bounds.2, r.z_bounds.1]) hw]
  have hf : f.Valid := ⟨⟨(abs_of_pos hv).trans_lt (show w.V < w.Z by linarith only [hu, hz]),
    mul_pos (div_pos r.A_pos hw) hx, neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos r.B_pos hw) hy)⟩,
    neg_pos.mpr hy⟩
  have hc : Feasible w a b 1 (r.W ^ 2) := by
    simpa [a, b, w, ScaledStorage.encode, ofStorage, storage, Root.point, Matrix.cons_val_two,
      Matrix.cons_val_three] using lift_terminal r.terminal_feasible
  have lo := r.cost_bounds.1
  have hi := r.cost_bounds.2
  dsimp only [ReducedPoint.cost, Root.point] at lo hi
  have he : 15 / 4 * (f.Z ^ 2 + f.V ^ 2 + 2 * f.Y ^ 2) = 4 / 5 * r.W ^ 2 := by
    dsimp only [f, w, ScaledStorage.encode, Root.point]
    linear_combination 15 / 4 * r.W ^ 2 * r.trace_sq
  refine ⟨f, hf, (lt_div_iff₀ hz).mpr hl, (div_lt_iff₀ hz).mpr hu, ?_, ?_, ?_⟩
  · have hm := hc.mono (show r.W ^ 2 ≤ (229268907503 / 10 ^ 9) / coefficient 1 by
      unfold coefficient; linarith only [hi])
    exact (Fiber.passes_iff hf zero_lt_one hm.scale_pos).mpr
      ⟨s.H, s.K, w.X, Slice.encode_compatible hx hy, Slice.encode_lifted.mpr hm.first,
        Slice.encode_lifted.mpr hm.second⟩
  · unfold Interior coefficient
    linarith only [he, hi]
  · unfold Remote coefficient cutoff
    linarith only [he, lo]

end
end Mhd.RankOneKypCompetitor
