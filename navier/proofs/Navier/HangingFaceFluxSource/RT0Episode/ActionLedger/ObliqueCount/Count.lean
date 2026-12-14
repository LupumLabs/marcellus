import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Clamp
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Pieces

/-! # Pieces from two threshold level sets

The regime at progress `z` is read off two thresholds at the momentum `p`: lower stop where
`p ≤ L(z)`, upper stop where `H(z) ≤ p`, free otherwise. Off the level sets `{L = p}` and
`{H = p}` both comparisons are locally constant, so the regime is. With at most `k` level
points each (or a threshold equal to `p` throughout), the pieces end at `z₁` or at one of at
most `2k` level points: at most `2k + 1` pieces. A seam where a threshold only touches `p` is
one of these level points; it splits one regime into two pieces only when it is a singleton of
another regime, and it is counted either way. Counting singleton stops themselves as pieces would
give `4k + 1` instead.
-/

open Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount

variable {L H : ℝ → ℝ} {z₀ z₁ p : ℝ}

/-- Off the level set, the comparison with the level is locally constant. -/
theorem eventually_le_iff_of_ne {f : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x) (hx : f x ≠ p) :
    (∀ᶠ y in 𝓝 x, (p ≤ f y ↔ p ≤ f x)) ∧ ∀ᶠ y in 𝓝 x, (f y ≤ p ↔ f x ≤ p) := by
  rcases lt_or_gt_of_ne hx with h | h
  · have e : ∀ᶠ y in 𝓝 x, f y < p := hf.eventually (gt_mem_nhds h)
    exact ⟨e.mono fun y hy => iff_of_false (not_le.2 hy) (not_le.2 h),
      e.mono fun y hy => iff_of_true hy.le h.le⟩
  · have e : ∀ᶠ y in 𝓝 x, p < f y := hf.eventually (lt_mem_nhds h)
    exact ⟨e.mono fun y hy => iff_of_true hy.le h.le,
      e.mono fun y hy => iff_of_false (not_le.2 hy) (not_le.2 h)⟩

/-- A finite set outside which the comparisons of a threshold with `p` are locally constant. -/
theorem exists_levelFinset {f : ℝ → ℝ} {k : ℕ} (hf : ∀ x ∈ Ioo z₀ z₁, ContinuousAt f x)
    (hz : (∀ x ∈ Ioo z₀ z₁, f x = p) ∨ {x ∈ Ioo z₀ z₁ | f x = p}.encard ≤ k) :
    ∃ Z : Finset ℝ, Z.card ≤ k ∧ ∀ x ∈ Ioo z₀ z₁, x ∉ Z →
      (∀ᶠ y in 𝓝 x, (p ≤ f y ↔ p ≤ f x)) ∧ ∀ᶠ y in 𝓝 x, (f y ≤ p ↔ f x ≤ p) := by
  rcases hz with hz | hz
  · refine ⟨∅, by simp, fun x hx _ => ?_⟩
    have e : ∀ᶠ y in 𝓝 x, f y = f x :=
      Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy => by rw [hz y hy, hz x hx]
    exact ⟨e.mono fun y hy => by rw [hy], e.mono fun y hy => by rw [hy]⟩
  · have fin : {x ∈ Ioo z₀ z₁ | f x = p}.Finite := finite_of_encard_le_coe hz
    refine ⟨fin.toFinset, ?_, fun x hx hn => eventually_le_iff_of_ne (hf x hx) fun e => hn ?_⟩
    · have := fin.encard_eq_coe_toFinset_card
      rw [this] at hz
      exact_mod_cast hz
    · simp only [Finite.mem_toFinset, mem_setOf_eq]
      exact ⟨hx, e⟩

/-- X2 on the real line: with at most `k` level points per threshold, or a threshold equal to
`p` on the whole open interval, the threshold regime has at most `2k + 1` pieces. -/
theorem encard_regime_le {k : ℕ} (hL : ∀ x ∈ Ioo z₀ z₁, ContinuousAt L x)
    (hH : ∀ x ∈ Ioo z₀ z₁, ContinuousAt H x)
    (zL : (∀ x ∈ Ioo z₀ z₁, L x = p) ∨ {x ∈ Ioo z₀ z₁ | L x = p}.encard ≤ k)
    (zH : (∀ x ∈ Ioo z₀ z₁, H x = p) ∨ {x ∈ Ioo z₀ z₁ | H x = p}.encard ≤ k) :
    (pieces (fun x => Regime.ofThresholds (L x) (H x) p) z₀ z₁).encard ≤ 2 * k + 1 := by
  obtain ⟨ZL, cL, sL⟩ := exists_levelFinset hL zL
  obtain ⟨ZH, cH, sH⟩ := exists_levelFinset hH zH
  have loc : ∀ x ∈ Ioo z₀ z₁, x ∉ ZL ∪ ZH → ∀ᶠ y in 𝓝 x,
      Regime.ofThresholds (L y) (H y) p = Regime.ofThresholds (L x) (H x) p := by
    intro x hx hn
    rw [Finset.mem_union, not_or] at hn
    filter_upwards [(sL x hx hn.1).1, (sH x hx hn.2).2] with y h₁ h₂
    simp only [Regime.ofThresholds, h₁, h₂]
  calc (pieces (fun x => Regime.ofThresholds (L x) (H x) p) z₀ z₁).encard
      ≤ (ZL ∪ ZH).card + 1 := encard_pieces_le _ loc
    _ ≤ 2 * k + 1 := by
      have := Finset.card_union_le ZL ZH
      exact_mod_cast (by omega : (ZL ∪ ZH).card + 1 ≤ 2 * k + 1)

/-- The regime of the clamped slope is the threshold regime, so the count transfers. -/
theorem pieces_clampSlope {A B C : ℝ → ℝ}
    (ell : ∀ z ∈ Ioo z₀ z₁, StopCalibration.Slope.Elliptic (A z) (B z) (C z)) :
    pieces (fun z => Regime.ofSlope (clampSlope (A z) (B z) (C z) p)) z₀ z₁ =
      pieces (fun z => Regime.ofThresholds (StopCalibration.Slope.threshold (A z) (B z))
        (upper (A z) (B z) (C z)) p) z₀ z₁ :=
  pieces_congr fun z hz => regime_clampSlope (ell z hz) p

theorem ofSlope_zero : Regime.ofSlope 0 = .lower := by simp [Regime.ofSlope]

theorem ofSlope_one : Regime.ofSlope 1 = .upper := by norm_num [Regime.ofSlope]

theorem ofSlope_free {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) : Regime.ofSlope w = .free := by
  rw [Regime.ofSlope, if_neg (not_le.2 hw.1), if_neg (not_le.2 hw.2)]

/-- Strict stops alternating between `0` and `1` at `m` increasing interior points force a free
piece between consecutive stops (intermediate values of the continuous slope): at least
`2m - 1` pieces. -/
theorem le_encard_pieces_stops {w : ℝ → ℝ} (m : ℕ) (x : ℕ → ℝ)
    (hw : ContinuousOn w (Icc z₀ z₁)) (mono : ∀ k, k + 1 < m → x k < x (k + 1))
    (mem : ∀ k < m, x k ∈ Ioo z₀ z₁) (stop : ∀ k < m, w (x k) = 0 ∨ w (x k) = 1)
    (loc : ∀ k < m, ∀ᶠ z in 𝓝 (x k), w z = w (x k))
    (alt : ∀ k, k + 1 < m → w (x k) ≠ w (x (k + 1))) :
    ((2 * m - 1 : ℕ) : ℕ∞) ≤ (pieces (fun z => Regime.ofSlope (w z)) z₀ z₁).encard := by
  have free : ∀ k, ∃ f, k + 1 < m → f ∈ Ioo (x k) (x (k + 1)) ∧ w f = 1 / 2 := by
    intro k
    by_cases hk : k + 1 < m
    · have sub : Icc (x k) (x (k + 1)) ⊆ Icc z₀ z₁ :=
        Icc_subset_Icc (mem k (by omega)).1.le (mem (k + 1) hk).2.le
      have hle := (mono k hk).le
      rcases stop k (by omega) with h0 | h1
      · have h1 : w (x (k + 1)) = 1 := by
          rcases stop (k + 1) hk with h | h
          · exact absurd (h0.trans h.symm) (alt k hk)
          · exact h
        obtain ⟨f, hf, e⟩ := intermediate_value_Ioo hle (hw.mono sub)
          (show (1 / 2 : ℝ) ∈ Ioo (w (x k)) (w (x (k + 1))) by rw [h0, h1]; norm_num)
        exact ⟨f, fun _ => ⟨hf, e⟩⟩
      · have h0 : w (x (k + 1)) = 0 := by
          rcases stop (k + 1) hk with h | h
          · exact h
          · exact absurd (h1.trans h.symm) (alt k hk)
        obtain ⟨f, hf, e⟩ := intermediate_value_Ioo' hle (hw.mono sub)
          (show (1 / 2 : ℝ) ∈ Ioo (w (x (k + 1))) (w (x k)) by rw [h0, h1]; norm_num)
        exact ⟨f, fun _ => ⟨hf, e⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose f hf using free
  set y : ℕ → ℝ := fun n => if n % 2 = 0 then x (n / 2) else f (n / 2) with hy
  have ye (k : ℕ) : y (2 * k) = x k := by
    simp only [hy, if_pos (show 2 * k % 2 = 0 by omega), show 2 * k / 2 = k by omega]
  have yo (k : ℕ) : y (2 * k + 1) = f k := by
    simp only [hy, if_neg (show ¬ (2 * k + 1) % 2 = 0 by omega),
      show (2 * k + 1) / 2 = k by omega]
  have ye' (k : ℕ) : y (2 * k + 1 + 1) = x (k + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, ye]
  have stopRegime {k : ℕ} (hk : k < m) : Regime.ofSlope (w (x k)) ≠ .free := by
    rcases stop k hk with h | h <;> rw [h]
    · rw [ofSlope_zero]
      exact fun e => Regime.noConfusion e
    · rw [ofSlope_one]
      exact fun e => Regime.noConfusion e
  have fmem {k : ℕ} (hk : k + 1 < m) : f k ∈ Ioo z₀ z₁ :=
    ⟨(mem k (by omega)).1.trans (hf k hk).1.1, (hf k hk).1.2.trans (mem (k + 1) hk).2⟩
  refine le_encard_pieces (2 * m - 1) y (fun n hn => ?_) (fun n hn => ?_) (fun n hn => ?_)
    (fun n hn => ?_)
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [ye, yo]
      exact (hf k (by omega)).1.1
    · rw [yo, ye']
      exact (hf k (by omega)).1.2
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [ye]
      exact mem k (by omega)
    · rw [yo]
      exact fmem (by omega)
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [ye]
      exact (loc k (by omega)).mono fun z hz => by rw [hz]
    · rw [yo]
      have hk : k + 1 < m := by omega
      have cont := hw.continuousAt (Icc_mem_nhds (fmem hk).1 (fmem hk).2)
      have near : ∀ᶠ z in 𝓝 (f k), w z ∈ Ioo (0 : ℝ) 1 :=
        cont.eventually (Ioo_mem_nhds (by rw [(hf k hk).2]; norm_num)
          (by rw [(hf k hk).2]; norm_num))
      exact near.mono fun z hz => by
        rw [ofSlope_free hz, ofSlope_free (by rw [(hf k hk).2]; norm_num)]
  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hk : k + 1 < m := by omega
      rw [ye, yo, ofSlope_free (w := w (f k)) (by rw [(hf k hk).2]; norm_num)]
      exact stopRegime (by omega)
    · have hk : k + 1 < m := by omega
      rw [yo, ye', ofSlope_free (w := w (f k)) (by rw [(hf k hk).2]; norm_num)]
      exact fun e => stopRegime (k := k + 1) hk e.symm

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount
