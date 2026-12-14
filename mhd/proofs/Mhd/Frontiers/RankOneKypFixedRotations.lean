import Mhd.Frontiers.RankOneKypZeroFace
import Mhd.Frontiers.RankOneKypSparseGrowth
import Mhd.Frontiers.RankOneKypSparseLift

/-! Local growth extends to the entire collision fiber by perspective interpolation. -/

namespace Mhd.RankOneKypFixedRotations

open RankOneKypLowerCertificates RankOneKypCollisionBase RankOneKypGrowthData
open RankOneKypSparseChart RankOneKypSparseLift RankOneKypSparseGrowth
open RankOneKypRecoveryArcs RankOneKypZeroFace RankOneKypTailBounds RankOneKypRecoveryBounds
open Filter Topology

noncomputable section

private theorem perspective {θ W w : ℝ} (hl : 0 < θ) (hh : θ < 1) (hw : 0 < w) (x y : ℝ) :
    (((1 - θ) * (w * x) + θ * (W * y)) / Real.sqrt ((1 - θ) * w^2 + θ * W^2)) ^ 2 ≤
      (1 - θ) * x^2 + θ * y^2 := by
  have h := sub_pos.mpr hh
  have hq : 0 < (1 - θ) * w^2 + θ * W^2 := by positivity
  rw [div_pow, Real.sq_sqrt hq.le, div_le_iff₀ hq]
  linarith only [mul_nonneg (mul_pos h hl).le (sq_nonneg (w * y - W * x))]

private def scale (r : Root) (p : ReducedPoint) (θ : ℝ) :=
  (1 - θ) * r.W ^ 2 + θ * p.W ^ 2

private def path (r : Root) (p : ReducedPoint) (θ : ℝ) :=
  ((ScaledStorage.encode r.point).mix (ScaledStorage.encode p) θ).decode
    (r.A / r.W) (r.B / r.W) (Real.sqrt (scale r p θ)) 1

private theorem trace_lower (r : Root) (p : ReducedPoint) {θ : ℝ} (hl : 0 < θ) (hh : θ < 1) :
    θ * traceSlack p ≤ traceSlack (path r p θ) := by
  have h₁ := perspective (W := p.W) hl hh r.W_pos r.z p.z
  have h₂ := perspective (W := p.W) hl hh r.W_pos r.w p.w
  have h₃ := perspective (W := p.W) hl hh r.W_pos r.y p.y
  dsimp only [traceSlack, path, ScaledStorage.decode, ScaledStorage.mix, ScaledStorage.encode,
    Root.point, scale]
  linarith only [h₁, h₂, h₃, congrArg (fun u => (1 - θ) * u) r.trace_sq]

private theorem small_step (r : Root) (p : ReducedPoint) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ distSq r (path r p θ) ≤ (1 / 1000 : ℝ)^2 := by
  have hw : Real.sqrt (scale r p 0) = r.W := by
    simp [scale, Real.sqrt_sq r.W_pos.le]
  have h₀ : distSq r (path r p 0) = 0 := by
    simp [distSq_eq, path, ScaledStorage.decode, ScaledStorage.mix, ScaledStorage.encode,
      Root.point, hw, r.W_pos.ne', mul_div_cancel₀ _ r.W_pos.ne']
  have hc : ContinuousAt (fun θ => distSq r (path r p θ)) 0 := by
    have hn : Real.sqrt (scale r p 0) ≠ 0 := hw ▸ r.W_pos.ne'
    simp only [distSq_eq, path, ScaledStorage.decode, ScaledStorage.mix, scale] at hn ⊢
    fun_prop (disch := exact hn)
  have he : ∀ᶠ θ in 𝓝[>] (0 : ℝ), distSq r (path r p θ) < (1 / 1000 : ℝ)^2 :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by norm_num [h₀]))
  obtain ⟨θ, h, hl, hh⟩ := (he.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one))).exists
  exact ⟨θ, hl, hh, h.le⟩

private theorem center (r : Root) :
    Feasible (ScaledStorage.encode r.point) (r.A / r.W) (r.B / r.W) 1 (r.W ^ 2) := by
  simpa [ScaledStorage.encode, ofStorage, storage, Root.point, Matrix.cons_val_two,
    Matrix.cons_val_three] using lift_terminal r.terminal_feasible

private theorem endpoint_growth (r : Root) {p : ReducedPoint} (h : Endpoint p 1)
    (hw : 0 < p.W) (hr : p.ρ = 1) (hd : distSq r p ≤ (1 / 1000 : ℝ)^2) :
    7 * traceSlack p + 3 * (p.W - r.W)^2 ≤ p.cost - r.point.cost := by
  have hm := h.pencil_psd hw
  rw [terminal_pencil_eq_blocks p hw.ne'] at hm
  have hp : (endpoint p 1).PosSemidef := hm
  have hg := sparse_growth r p hd (by rw [hr]; norm_num) (by rw [hr]; norm_num) hp (hr.symm ▸ hp)
  rw [endpoint_trace, distSq_eq, hr] at hg
  unfold traceSlack
  linarith only [hg, sq_nonneg (p.x-r.x), sq_nonneg (p.z-r.z),
    sq_nonneg (p.w-r.w), sq_nonneg (p.y-r.y), sq_nonneg (p.A-r.A), sq_nonneg (p.B-r.B)]

/-- Equality in the global trace price forces both zero trace and the collision price. -/
theorem trace_price (r : Root) {p : ReducedPoint} (hw : 0 < p.W) (hr : p.ρ = 1)
    (h : Feasible (ScaledStorage.encode p) (r.A / r.W) (r.B / r.W) 1 (p.W ^ 2)) :
    7 * traceSlack p < p.cost - r.point.cost ∨
      (traceSlack p = 0 ∧ p.cost = r.point.cost) := by
  obtain ⟨θ, hl, hh, hd⟩ := small_step r p
  have hm := (center r).mix h hl.le hh.le
  have hq : 0 < scale r p θ := hm.scale_pos
  have hW : 0 < (path r p θ).W := Real.sqrt_pos.mpr hq
  have he : Endpoint (path r p θ) 1 := by
    have hx := hm.first
    change ((ScaledStorage.encode r.point).mix (ScaledStorage.encode p) θ).lifted
      (r.A / r.W) (r.B / r.W) 1 (scale r p θ) at hx
    rw [← Real.sq_sqrt hq.le] at hx
    exact (ScaledStorage.lifted_iff_endpoint (ρ := 1) (Real.sqrt_pos.mpr hq)).mp hx
  have hg := endpoint_growth r he hW rfl hd
  have ht := trace_lower r p hl hh
  have hs : (path r p θ).W ^ 2 = scale r p θ := Real.sq_sqrt hq.le
  have hj : (path r p θ).cost - r.point.cost = θ * (p.cost - r.point.cost) := by
    change 32 * (path r p θ).W ^ 2 * 1 * (7 - 5 * 1) - _ = _
    rw [hs]
    simp only [scale, ReducedPoint.cost, Root.point, hr]
    ring
  rw [hj] at hg
  rcases (sq_nonneg ((path r p θ).W - r.W)).eq_or_lt with heq | hpos
  · have hprice : p.cost = r.point.cost := by
      have hsame := sub_eq_zero.mp (sq_eq_zero_iff.mp heq.symm)
      have hsq : p.W ^ 2 = r.W ^ 2 := by
        apply mul_left_cancel₀ hl.ne'
        rw [hsame, scale] at hs
        linarith only [hs]
      simp only [ReducedPoint.cost, hsq, Root.point, hr]
    rw [hprice] at hg
    have hnonneg : 0 ≤ traceSlack p := by
      have hdg := (ScaledStorage.lifted_iff_endpoint (ρ := 1) hw).mp h.first
      have ha := (abs_nonneg _).trans (ratio_gap hdg.diagonal hdg.diagonal)
      simp [traceSlack, ScaledStorage.decode, ScaledStorage.encode, hw.ne'] at ha ⊢
      linarith
    exact .inr ⟨le_antisymm (le_of_mul_le_mul_left (by linarith only [hg, ht, heq]) hl) hnonneg,
      hprice⟩
  · exact .inl (lt_of_mul_lt_mul_left (by linarith only [hg, ht, hpos]) hl.le)

/-- On the exact rotation fiber, even a remote point pays for the entire
projected trace. Equality identifies the full storage, including discarded entries. -/
theorem terminal_price (r : Root) {U : Mat4} {W : ℝ}
    (h : TerminalFeasible U (r.A / r.W) (r.B / r.W) W 1) :
    let p := ofStorage U (r.A / r.W) (r.B / r.W) W 1
    7 * traceSlack p < p.cost - r.point.cost ∨ (U = storage r.point ∧ W = r.W) := by
  let p := ofStorage U (r.A / r.W) (r.B / r.W) W 1
  rcases trace_price r (p := p) h.w_pos rfl (lift_terminal h) with hg | ⟨ht, hc⟩
  · exact .inl hg
  · have he := (terminal_sublevel_iff r).mp
      ⟨h, (div_pos r.A_pos r.W_pos).le, (div_pos r.B_pos r.W_pos).le, ht, hc.le⟩
    exact .inr ⟨he.1, he.2.2.2.1⟩

/-- The rational ceiling in the trace search cannot mask a remote point in this fiber. -/
theorem protected_trace (r : Root) {U : Mat4} {W : ℝ}
    (h : TerminalFeasible U (r.A / r.W) (r.B / r.W) W 1)
    (hc : 64 * W ^ 2 ≤ 229268907503 / 10 ^ 9) :
    traceSlack (ofStorage U (r.A / r.W) (r.B / r.W) W 1) < 1 / 2500000000 := by
  rcases terminal_price r h with hg | ⟨rfl, rfl⟩
  · change 7 * traceSlack (ofStorage U (r.A / r.W) (r.B / r.W) W 1) <
      32 * W ^ 2 * 1 * (7 - 5 * 1) - r.point.cost at hg
    linarith only [hc, hg, r.cost_bounds.1]
  · have ht := ((terminal_sublevel_iff r).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩).2.2.2.1
    rw [ht]
    norm_num

end
end Mhd.RankOneKypFixedRotations
