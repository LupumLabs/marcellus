import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Convert a strict first-order trial into an upper bound on the
minimum rate. The trial is parametrized by the gap to contact. -/

namespace Mhd.HallContrast
open Filter Topology

private theorem gap_tendsto (k : ℝ) :
    Tendsto (fun c => k-c) (𝓝[<] k) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : Continuous fun c => k-c := by fun_prop
    simpa using (h.continuousAt (x := k)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio k))
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact sub_pos.mpr (show c < k from hc)

theorem below_of_trial {R : ℝ → ℝ} {k b : ℝ} {S : ℝ → ℝ → Prop}
    (hk : 0 < k) (hb : 0 < b)
    (hr : ∀ c, 0 ≤ c → c < k → 0 < R c ∧ ∀ l : ℝ, 0 < l → S c (l^2)⁻¹ → R c < l)
    (trial : ∀ᶠ t in 𝓝[>] (0:ℝ), S (k-t) (b⁻¹*t)) :
    ∀ᶠ c in 𝓝[<] k, R c ^ 2 * (k-c) < b := by
  filter_upwards [(gap_tendsto k).eventually trial,self_mem_nhdsWithin,
    (eventually_gt_nhds hk).filter_mono nhdsWithin_le_nhds] with c hs hc hc₀
  have hd : 0 < k-c := sub_pos.mpr hc
  let l := Real.sqrt (b/(k-c))
  have hl : 0 < l := by unfold l; positivity
  have he : l^2 = b/(k-c) := Real.sq_sqrt (by positivity)
  obtain ⟨hm,hr⟩ := hr c hc₀.le hc
  apply (lt_div_iff₀ hd).mp
  rw [← he]
  apply pow_lt_pow_left₀ (hr l hl ?_) hm.le (by decide)
  rw [he,inv_div,div_eq_inv_mul]
  simpa only [sub_sub_cancel] using hs

theorem rate_limit_of_square {R : ℝ → ℝ} {k z : ℝ} (hk : 0 < k)
    (hr : ∀ c, 0 ≤ c → c < k → 0 < R c)
    (hs : Tendsto (fun c => R c ^ 2 * (k-c)) (𝓝[<] k) (𝓝 z)) :
    Tendsto (fun c => R c * Real.sqrt (k-c)) (𝓝[<] k) (𝓝 (Real.sqrt z)) := by
  apply (Real.continuous_sqrt.continuousAt.tendsto.comp hs).congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hk).filter_mono nhdsWithin_le_nhds] with c hc hc₀
  exact (Real.sqrt_mul (sq_nonneg (R c)) (k-c)).trans
    (by rw [Real.sqrt_sq (hr c hc₀.le hc).le])

end Mhd.HallContrast
