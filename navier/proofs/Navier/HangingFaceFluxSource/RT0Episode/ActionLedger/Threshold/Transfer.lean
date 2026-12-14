import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Transfer of rate mass between two tents

A rate `w` with `0 ≤ w ≤ u` on an open interval, a weight `H` and the cap `u`, all continuous.
If no continuous same-mass replacement inside the band on a compact subinterval lowers
`∫ H (z - w)`, then `H` at a point with `w > 0` is at most `H` at a point with `w < u`.
The replacement moves a small multiple of a tent at the donor to a tent at the receiver; the
tents may overlap. Cone and box thresholds are the caps `u = w + 1` and `u = 1`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold

noncomputable section

/-- A tent of half-width `ρ` centred at `c`. -/
def tent (c ρ t : ℝ) : ℝ := max 0 (ρ - |t - c|)

theorem tent_nonneg (c ρ t : ℝ) : 0 ≤ tent c ρ t := le_max_left _ _

theorem tent_le {c ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : tent c ρ t ≤ ρ :=
  max_le hρ (by linarith [abs_nonneg (t - c)])

theorem tent_continuous (c ρ : ℝ) : Continuous (tent c ρ) := by
  unfold tent
  fun_prop

theorem abs_sub_lt_of_tent_pos {c ρ t : ℝ} (h : 0 < tent c ρ t) : |t - c| < ρ := by
  by_contra h'
  have hle : ρ - |t - c| ≤ 0 := by linarith [not_lt.mp h']
  rw [tent, max_eq_left hle] at h
  exact lt_irrefl _ h

theorem tent_pos {c ρ t : ℝ} (h : |t - c| < ρ) : 0 < tent c ρ t :=
  lt_max_of_lt_right (by linarith)

theorem tent_integral_pos {c ρ α β : ℝ} (hρ : 0 < ρ) (hα : α ≤ c - ρ) (hβ : c + ρ ≤ β) :
    0 < ∫ t in α..β, tent c ρ t := by
  have hpos : 0 < ∫ t in (c - ρ)..(c + ρ), tent c ρ t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((tent_continuous c ρ).intervalIntegrable _ _) (fun t ht => tent_pos ?_) (by linarith)
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  refine hpos.trans_le (intervalIntegral.integral_mono_interval hα (by linarith) hβ ?_
    ((tent_continuous c ρ).intervalIntegrable _ _))
  exact Filter.Eventually.of_forall fun t => tent_nonneg c ρ t

/-- A weight bounded on the support of a tent bounds its tent integral. -/
theorem integral_mul_tent_le {H : ℝ → ℝ} {c ρ α β K : ℝ} (hαβ : α ≤ β)
    (hH : ContinuousOn H (Icc α β)) (hK : ∀ t ∈ Icc α β, |t - c| < ρ → H t ≤ K) :
    ∫ t in α..β, H t * tent c ρ t ≤ K * ∫ t in α..β, tent c ρ t := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hαβ ?_ ?_ fun t ht => ?_
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hαβ]
    exact hH.mul (tent_continuous c ρ).continuousOn
  · exact ((tent_continuous c ρ).const_mul K).intervalIntegrable _ _
  · rcases (tent_nonneg c ρ t).lt_or_eq with hp | hp
    · exact mul_le_mul_of_nonneg_right (hK t ht (abs_sub_lt_of_tent_pos hp)) hp.le
    · rw [← hp, mul_zero, mul_zero]

theorem le_integral_mul_tent {H : ℝ → ℝ} {c ρ α β K : ℝ} (hαβ : α ≤ β)
    (hH : ContinuousOn H (Icc α β)) (hK : ∀ t ∈ Icc α β, |t - c| < ρ → K ≤ H t) :
    K * ∫ t in α..β, tent c ρ t ≤ ∫ t in α..β, H t * tent c ρ t := by
  have h := integral_mul_tent_le (H := fun t => -H t) (K := -K) hαβ hH.neg
    fun t ht hc => neg_le_neg (hK t ht hc)
  simp only [neg_mul, intervalIntegral.integral_neg] at h
  linarith

/-- Points within `ε` of a point of `I` lie in `I`, and the tents of half-width
`ρ < ε` sit inside one compact interval of `I`. -/
private theorem common_interval {I : Set ℝ} (hI' : I.OrdConnected) {t₀ t₁ ε₀ ε₁ ρ : ℝ}
    (hρ : 0 < ρ) (h₀ : ρ < ε₀) (h₁ : ρ < ε₁)
    (m₀ : ∀ ⦃y⦄, dist y t₀ < ε₀ → y ∈ I) (m₁ : ∀ ⦃y⦄, dist y t₁ < ε₁ → y ∈ I) :
    Icc (min (t₀ - ρ) (t₁ - ρ)) (max (t₀ + ρ) (t₁ + ρ)) ⊆ I := by
  have lo : min (t₀ - ρ) (t₁ - ρ) ∈ I := by
    rcases min_choice (t₀ - ρ) (t₁ - ρ) with h | h <;> rw [h]
    · refine m₀ ?_
      rw [Real.dist_eq, show t₀ - ρ - t₀ = -ρ by ring, abs_neg, abs_of_pos hρ]
      exact h₀
    · refine m₁ ?_
      rw [Real.dist_eq, show t₁ - ρ - t₁ = -ρ by ring, abs_neg, abs_of_pos hρ]
      exact h₁
  have hi : max (t₀ + ρ) (t₁ + ρ) ∈ I := by
    rcases max_choice (t₀ + ρ) (t₁ + ρ) with h | h <;> rw [h]
    · refine m₀ ?_
      rw [Real.dist_eq, show t₀ + ρ - t₀ = ρ by ring, abs_of_pos hρ]
      exact h₀
    · refine m₁ ?_
      rw [Real.dist_eq, show t₁ + ρ - t₁ = ρ by ring, abs_of_pos hρ]
      exact h₁
  exact hI'.out lo hi

/-- The transfer core: with a cap `u` and continuous data on an open interval, `H` at a donor
with `w > 0` is at most `H` at a receiver with `w < u`. -/
theorem level_le_of_transfer {I : Set ℝ} {H w u : ℝ → ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    (hH : ContinuousOn H I) (hw : ContinuousOn w I) (hu : ContinuousOn u I)
    (hw0 : ∀ t ∈ I, 0 ≤ w t) (hwu : ∀ t ∈ I, w t ≤ u t)
    (transfer : ∀ α β, α < β → Icc α β ⊆ I → ∀ z : ℝ → ℝ, ContinuousOn z (Icc α β) →
      (∀ t ∈ Icc α β, 0 ≤ z t ∧ z t ≤ u t) → ∫ t in α..β, z t = ∫ t in α..β, w t →
      0 ≤ ∫ t in α..β, H t * (z t - w t))
    {t₀ t₁ : ℝ} (h₀ : t₀ ∈ I) (h₁ : t₁ ∈ I) (hpos : 0 < w t₀) (hroom : w t₁ < u t₁) :
    H t₀ ≤ H t₁ := by
  by_contra hlt'
  have hlt := not_le.mp hlt'
  set δ := (H t₀ - H t₁) / 3 with hδ
  have δpos : 0 < δ := by rw [hδ]; linarith
  set g₀ := w t₀
  set g₁ := u t₁ - w t₁
  have g₁pos : 0 < g₁ := by simp only [g₁]; linarith
  have e₀ : ∀ᶠ t in 𝓝 t₀, t ∈ I ∧ g₀ / 2 < w t ∧ H t₀ - δ < H t :=
    Filter.Eventually.and (hI.mem_nhds h₀) (((hw.continuousAt (hI.mem_nhds h₀)).eventually
      (lt_mem_nhds (by linarith))).and ((hH.continuousAt (hI.mem_nhds h₀)).eventually
      (lt_mem_nhds (by linarith))))
  have e₁ : ∀ᶠ t in 𝓝 t₁, t ∈ I ∧ g₁ / 2 < u t - w t ∧ H t < H t₁ + δ :=
    Filter.Eventually.and (hI.mem_nhds h₁) ((((hu.sub hw).continuousAt (hI.mem_nhds h₁)).eventually
      (lt_mem_nhds (show g₁ / 2 < u t₁ - w t₁ by simp only [g₁]; linarith))).and
      ((hH.continuousAt (hI.mem_nhds h₁)).eventually (gt_mem_nhds (by linarith))))
  obtain ⟨ε₀, ε₀pos, n₀⟩ := Metric.eventually_nhds_iff.mp e₀
  obtain ⟨ε₁, ε₁pos, n₁⟩ := Metric.eventually_nhds_iff.mp e₁
  set ρ := min ε₀ ε₁ / 2
  have ρpos : 0 < ρ := by positivity
  have ρ₀ : ρ < ε₀ := by simp only [ρ]; linarith [min_le_left ε₀ ε₁]
  have ρ₁ : ρ < ε₁ := by simp only [ρ]; linarith [min_le_right ε₀ ε₁]
  set α := min (t₀ - ρ) (t₁ - ρ)
  set β := max (t₀ + ρ) (t₁ + ρ)
  have sub : Icc α β ⊆ I := common_interval (I := I) ‹_› ρpos ρ₀ ρ₁
    (fun y hy => (n₀ hy).1) (fun y hy => (n₁ hy).1)
  have α₀ : α ≤ t₀ - ρ := min_le_left _ _
  have α₁ : α ≤ t₁ - ρ := min_le_right _ _
  have β₀ : t₀ + ρ ≤ β := le_max_left _ _
  have β₁ : t₁ + ρ ≤ β := le_max_right _ _
  have αβ : α < β := by linarith
  have near₀ : ∀ t, |t - t₀| < ρ → g₀ / 2 < w t ∧ H t₀ - δ < H t := fun t ht =>
    (n₀ (by rw [Real.dist_eq]; linarith)).2
  have near₁ : ∀ t, |t - t₁| < ρ → g₁ / 2 < u t - w t ∧ H t < H t₁ + δ := fun t ht =>
    (n₁ (by rw [Real.dist_eq]; linarith)).2
  set φ₀ := tent t₀ ρ
  set φ₁ := tent t₁ ρ
  set m₀ := ∫ t in α..β, φ₀ t
  set m₁ := ∫ t in α..β, φ₁ t
  have m₀pos : 0 < m₀ := tent_integral_pos ρpos α₀ β₀
  have m₁pos : 0 < m₁ := tent_integral_pos ρpos α₁ β₁
  set κ := min (m₀ * g₀) (m₁ * g₁)
  have κpos : 0 < κ := lt_min (mul_pos m₀pos hpos) (mul_pos m₁pos g₁pos)
  set c := κ / (2 * ρ)
  have cpos : 0 < c := by positivity
  set A := c / m₁
  set B := c / m₀
  have Apos : 0 < A := div_pos cpos m₁pos
  have Bpos : 0 < B := div_pos cpos m₀pos
  have Am : A * m₁ = c := div_mul_cancel₀ c m₁pos.ne'
  have Bm : B * m₀ = c := div_mul_cancel₀ c m₀pos.ne'
  have Bρ : B * ρ ≤ g₀ / 2 := by
    have e : B * ρ = κ / (2 * m₀) := by
      simp only [B, c]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [min_le_left (m₀ * g₀) (m₁ * g₁)]
  have Aρ : A * ρ ≤ g₁ / 2 := by
    have e : A * ρ = κ / (2 * m₁) := by
      simp only [A, c]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [min_le_right (m₀ * g₀) (m₁ * g₁)]
  set z : ℝ → ℝ := fun t => w t + A * φ₁ t - B * φ₀ t
  have hwI : ContinuousOn w (Icc α β) := hw.mono sub
  have hφ₀ := tent_continuous t₀ ρ
  have hφ₁ := tent_continuous t₁ ρ
  have zc : ContinuousOn z (Icc α β) :=
    (hwI.add (hφ₁.const_mul A).continuousOn).sub (hφ₀.const_mul B).continuousOn
  have zband : ∀ t ∈ Icc α β, 0 ≤ z t ∧ z t ≤ u t := by
    intro t ht
    have tI := sub ht
    have b₀ : B * φ₀ t ≤ B * ρ := mul_le_mul_of_nonneg_left (tent_le ρpos.le t) Bpos.le
    have b₁ : A * φ₁ t ≤ A * ρ := mul_le_mul_of_nonneg_left (tent_le ρpos.le t) Apos.le
    have p₀ : 0 ≤ B * φ₀ t := mul_nonneg Bpos.le (tent_nonneg _ _ _)
    have p₁ : 0 ≤ A * φ₁ t := mul_nonneg Apos.le (tent_nonneg _ _ _)
    constructor
    · rcases (tent_nonneg t₀ ρ t).lt_or_eq with hp | hp
      · have := (near₀ t (abs_sub_lt_of_tent_pos hp)).1
        simp only [z]; linarith
      · have : φ₀ t = 0 := hp.symm
        simp only [z, this, mul_zero]; linarith [hw0 t tI]
    · rcases (tent_nonneg t₁ ρ t).lt_or_eq with hp | hp
      · have := (near₁ t (abs_sub_lt_of_tent_pos hp)).1
        simp only [z]; linarith
      · have : φ₁ t = 0 := hp.symm
        simp only [z, this, mul_zero]; linarith [hwu t tI]
  have iw : IntervalIntegrable w volume α β := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le αβ.le]; exact hwI
  have i₀ : IntervalIntegrable (fun t => B * φ₀ t) volume α β :=
    (hφ₀.const_mul B).intervalIntegrable _ _
  have i₁ : IntervalIntegrable (fun t => A * φ₁ t) volume α β :=
    (hφ₁.const_mul A).intervalIntegrable _ _
  have zmass : ∫ t in α..β, z t = ∫ t in α..β, w t := by
    simp only [z]
    rw [intervalIntegral.integral_sub (iw.add i₁) i₀, intervalIntegral.integral_add iw i₁,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change (∫ t in α..β, w t) + A * m₁ - B * m₀ = _
    rw [Am, Bm]; ring
  have key := transfer α β αβ sub z zc zband zmass
  have hHI : ContinuousOn H (Icc α β) := hH.mono sub
  have split : ∫ t in α..β, H t * (z t - w t) =
      A * (∫ t in α..β, H t * φ₁ t) - B * ∫ t in α..β, H t * φ₀ t := by
    have iH₀ : IntervalIntegrable (fun t => H t * φ₀ t) volume α β := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le αβ.le]; exact hHI.mul hφ₀.continuousOn
    have iH₁ : IntervalIntegrable (fun t => H t * φ₁ t) volume α β := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le αβ.le]; exact hHI.mul hφ₁.continuousOn
    have e : (fun t => H t * (z t - w t)) = fun t => A * (H t * φ₁ t) - B * (H t * φ₀ t) := by
      funext t
      simp only [z]
      ring
    rw [e, intervalIntegral.integral_sub (iH₁.const_mul A) (iH₀.const_mul B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have up : ∫ t in α..β, H t * φ₁ t ≤ (H t₁ + δ) * m₁ :=
    integral_mul_tent_le αβ.le hHI fun t _ ht => (near₁ t ht).2.le
  have lo : (H t₀ - δ) * m₀ ≤ ∫ t in α..β, H t * φ₀ t :=
    le_integral_mul_tent αβ.le hHI fun t _ ht => (near₀ t ht).2.le
  have up' := mul_le_mul_of_nonneg_left up Apos.le
  have lo' := mul_le_mul_of_nonneg_left lo Bpos.le
  have e1 : A * ((H t₁ + δ) * m₁) = c * (H t₁ + δ) := by rw [← Am]; ring
  have e2 : B * ((H t₀ - δ) * m₀) = c * (H t₀ - δ) := by rw [← Bm]; ring
  rw [split] at key
  have chain := key.trans (sub_le_sub up' lo')
  rw [e1, e2, show c * (H t₁ + δ) - c * (H t₀ - δ) = -(c * δ) by rw [hδ]; ring] at chain
  linarith [mul_pos cpos δpos]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold
