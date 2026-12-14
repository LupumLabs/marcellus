import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold.Box
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold.Cone

/-! # Counterexamples that pin the threshold hypotheses (T6)

Each theorem states the transfer premise of I1 or I2 literally (or the restricted premise it
tests) and refutes the conclusion that would follow without the dropped hypothesis.

* Two components: one level per component, none for the union.
* `H` discontinuous at one point: the pointwise conclusion fails there, the a.e. one holds.
* Replacements restricted to the support of `v`: the level holds on `{v > 0}`, the bound
  `H ≥ k` fails off it.
* Box with `w = 1` throughout: the levels are exactly `k ≥ 1`, none of them a value of `H`, and
  `H` is not constant on `{w > 0}`.
* Unbounded interval with `v = 0`: `H` unbounded below, so no level exists; the bounded-below
  premise of I1 in the zero case cannot be dropped.
-/

open MeasureTheory Set Filter

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold

private theorem integral_eq_zero_of_eqOn {f : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (h : ∀ t ∈ Icc α β, f t = 0) : ∫ t in α..β, f t = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
    rw [uIcc_of_le hαβ] at ht; exact h t ht)]
  simp

private theorem cont_integrable {z : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hz : ContinuousOn z (Icc α β)) : IntervalIntegrable z volume α β :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hαβ]; exact hz)

/-- T6 (i). On `(0, 1) ∪ (2, 3)` with `v = 1` and `H = min 1 (max 0 (2t - 2))`, every compact
subinterval lies in one component, where `H` is constant, so the cone premise holds; the levels
are `0` and `1` on the components and no single level serves the union. -/
theorem disconnected_levels :
    IsOpen (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) ∧
    Continuous (fun t : ℝ => min 1 (max 0 (2 * t - 2))) ∧
    (∀ α β, α < β → Icc α β ⊆ Ioo (0 : ℝ) 1 ∪ Ioo 2 3 → ∀ z : ℝ → ℝ,
      ContinuousOn z (Icc α β) → (∀ t ∈ Icc α β, 0 ≤ z t) →
      ∫ t in α..β, z t = ∫ _ in α..β, (1 : ℝ) →
      0 ≤ ∫ t in α..β, min 1 (max 0 (2 * t - 2)) * (z t - 1)) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, min 1 (max 0 (2 * t - 2)) = 0) ∧
    (∀ t ∈ Ioo (2 : ℝ) 3, min 1 (max 0 (2 * t - 2)) = 1) ∧
    ¬ ∃ k : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 ∪ Ioo 2 3, (0 : ℝ) < 1 → min 1 (max 0 (2 * t - 2)) = k := by
  have low : ∀ t : ℝ, t ≤ 1 → min 1 (max 0 (2 * t - 2)) = 0 := fun t ht => by
    rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
  have high : ∀ t : ℝ, 3 / 2 ≤ t → min 1 (max 0 (2 * t - 2)) = 1 := fun t ht => by
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  refine ⟨isOpen_Ioo.union isOpen_Ioo, by fun_prop, ?_, fun t ht => low t ht.2.le,
    fun t ht => high t (by linarith [ht.1]), ?_⟩
  · intro α β hαβ hsub z hz _ hmass
    have gap : β < 3 / 2 ∨ 3 / 2 < α := by
      by_contra h
      simp only [not_or, not_lt] at h
      rcases hsub ⟨h.2, h.1⟩ with h' | h'
      · linarith [h'.2]
      · linarith [h'.1]
    rcases gap with hβ | hα
    · refine (integral_eq_zero_of_eqOn hαβ.le fun t ht => ?_).ge
      rcases hsub ht with h' | h'
      · rw [low t h'.2.le, zero_mul]
      · linarith [h'.1, ht.2]
    · have e : ∫ t in α..β, min 1 (max 0 (2 * t - 2)) * (z t - 1) =
          ∫ t in α..β, (z t - 1) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hαβ.le] at ht
        show min 1 (max 0 (2 * t - 2)) * (z t - 1) = z t - 1
        rw [high t (by linarith [ht.1]), one_mul]
      rw [e, intervalIntegral.integral_sub (cont_integrable hαβ.le hz) intervalIntegrable_const,
        hmass, sub_self]
  · rintro ⟨k, hk⟩
    have h0 := hk (1 / 2) (Or.inl ⟨by norm_num, by norm_num⟩) one_pos
    have h1 := hk (5 / 2) (Or.inr ⟨by norm_num, by norm_num⟩) one_pos
    rw [low _ (by norm_num)] at h0
    rw [high _ (by norm_num)] at h1
    linarith

/-- T6 (ii). On `(-1, 1)` with `v = 1` and `H` the indicator of `{0}`, the cone premise holds
(the integrand vanishes off a null set) and `H` is not constant on `{v > 0}`; the a.e. level `0`
holds. -/
theorem discontinuous_level :
    (∀ α β, α < β → Icc α β ⊆ Ioo (-1 : ℝ) 1 → ∀ z : ℝ → ℝ,
      ContinuousOn z (Icc α β) → (∀ t ∈ Icc α β, 0 ≤ z t) →
      ∫ t in α..β, z t = ∫ _ in α..β, (1 : ℝ) →
      0 ≤ ∫ t in α..β, (if t = 0 then (1 : ℝ) else 0) * (z t - 1)) ∧
    ¬ ContinuousOn (fun t : ℝ => if t = 0 then (1 : ℝ) else 0) (Ioo (-1) 1) ∧
    (¬ ∃ k : ℝ, ∀ t ∈ Ioo (-1 : ℝ) 1, (0 : ℝ) < 1 → (if t = 0 then (1 : ℝ) else 0) = k) ∧
    ∀ᵐ t ∂volume, t ∈ Ioo (-1 : ℝ) 1 → (if t = 0 then (1 : ℝ) else 0) = 0 := by
  have ne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
    rw [ae_iff]
    simp
  refine ⟨?_, ?_, ?_, ne.mono fun t ht _ => if_neg ht⟩
  · intro α β _ _ z _ _ _
    refine le_of_eq (Eq.symm ?_)
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
      (ne.mono fun t ht _ => by simp only [if_neg ht, zero_mul])]
    simp
  · intro hc
    have h := (hc 0 ⟨by norm_num, by norm_num⟩).continuousAt (isOpen_Ioo.mem_nhds
      ⟨by norm_num, by norm_num⟩)
    have hev := h.eventually (lt_mem_nhds
      (show (1 / 2 : ℝ) < (fun t : ℝ => if t = 0 then (1 : ℝ) else 0) 0 by norm_num))
    obtain ⟨ε, εpos, hε⟩ := Metric.eventually_nhds_iff.mp hev
    have hne : ε / 2 ≠ 0 := by positivity
    have := @hε (ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    simp only [if_neg hne] at this
    norm_num at this
  · rintro ⟨k, hk⟩
    have h0 := hk 0 ⟨by norm_num, by norm_num⟩ one_pos
    have h1 := hk (1 / 2) ⟨by norm_num, by norm_num⟩ one_pos
    norm_num at h0 h1
    linarith

/-- T6 (iii). On `(-1, 1)` with `v = max t 0` and `H = min t 0`, replacements that vanish where
`v` vanishes never lower `∫ H (z - v)`, and `H = 0` on `{v > 0}`; but no level `k` has
`H ≥ k` on the interval and `H = k` on `{v > 0}`. -/
theorem support_restricted_level :
    (∀ α β, α < β → Icc α β ⊆ Ioo (-1 : ℝ) 1 → ∀ z : ℝ → ℝ,
      ContinuousOn z (Icc α β) → (∀ t ∈ Icc α β, 0 ≤ z t) →
      (∀ t ∈ Icc α β, max t 0 = 0 → z t = 0) →
      ∫ t in α..β, z t = ∫ t in α..β, max t 0 →
      0 ≤ ∫ t in α..β, min t 0 * (z t - max t 0)) ∧
    (∀ t ∈ Ioo (-1 : ℝ) 1, 0 < max t 0 → min t 0 = 0) ∧
    ¬ ∃ k : ℝ, (∀ t ∈ Ioo (-1 : ℝ) 1, k ≤ min t 0) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < max t 0 → min t 0 = k := by
  refine ⟨?_, fun t _ hp => min_eq_right (le_of_lt (by
    by_contra h; rw [max_eq_right (not_lt.mp h)] at hp; exact lt_irrefl 0 hp)), ?_⟩
  · intro α β hαβ _ z _ _ hsupp _
    refine (integral_eq_zero_of_eqOn hαβ.le fun t ht => ?_).ge
    rcases le_or_gt 0 t with h | h
    · rw [min_eq_right h, zero_mul]
    · have hv : max t 0 = 0 := max_eq_right h.le
      rw [hsupp t ht hv, hv, sub_self, mul_zero]
  · rintro ⟨k, hlow, hk⟩
    have h1 := hk (1 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
    have h2 := hlow (-1 / 2) ⟨by norm_num, by norm_num⟩
    rw [min_eq_right (by norm_num)] at h1
    rw [min_eq_left (by norm_num)] at h2
    linarith

/-- T6 (iv). On `(0, 1)` with `w = 1` and `H = t`, the box premise holds. The box conclusion
holds exactly for `k ≥ 1`, so no level is a value of `H`, and `H` is not constant on
`{w > 0}`: the saturated clause `H ≤ k where w = 1` cannot be replaced by `H = k`. -/
theorem saturated_box_level :
    (∀ α β, α < β → Icc α β ⊆ Ioo (0 : ℝ) 1 → ∀ z : ℝ → ℝ,
      ContinuousOn z (Icc α β) → (∀ t ∈ Icc α β, 0 ≤ z t ∧ z t ≤ 1) →
      ∫ t in α..β, z t = ∫ _ in α..β, (1 : ℝ) →
      0 ≤ ∫ t in α..β, t * (z t - 1)) ∧
    (∀ k : ℝ, ((∀ t ∈ Ioo (0 : ℝ) 1, (1 : ℝ) = 0 → k ≤ t) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, (0 : ℝ) < 1 → (1 : ℝ) < 1 → t = k) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, (1 : ℝ) = 1 → t ≤ k) ↔ 1 ≤ k) ∧
    (¬ ∃ t₀ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (1 : ℝ) = 1 → t ≤ t₀) ∧
    ¬ ∃ k : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, (0 : ℝ) < 1 → t = k := by
  refine ⟨?_, fun k => ⟨fun h => ?_, fun hk => ⟨fun _ _ h => by norm_num at h,
    fun _ _ _ h => by norm_num at h, fun _ ht _ => ht.2.le.trans hk⟩⟩, ?_, ?_⟩
  · intro α β hαβ hsub z hz hband hmass
    have iz := cont_integrable hαβ.le hz
    have lower : ∫ t in α..β, (z t - 1) ≤ ∫ t in α..β, t * (z t - 1) := by
      refine intervalIntegral.integral_mono_on hαβ.le (iz.sub intervalIntegrable_const)
        ((continuousOn_id.mul (hz.sub continuousOn_const)).intervalIntegrable_of_Icc
          hαβ.le) fun t ht => ?_
      have t1 := (hsub ht).2
      have z1 := (hband t ht).2
      nlinarith
    rw [intervalIntegral.integral_sub iz intervalIntegrable_const, hmass, sub_self] at lower
    exact lower
  · by_contra hk
    have hk' := not_le.mp hk
    have := h.2.2 ((max k 0 + 1) / 2) ⟨by
      have := le_max_right k 0; linarith, by have := max_lt hk' one_pos; linarith⟩ rfl
    have := le_max_left k 0
    linarith
  · rintro ⟨t₀, ht₀, h⟩
    have := h ((t₀ + 1) / 2) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ rfl
    linarith [ht₀.2]
  · rintro ⟨k, hk⟩
    have h1 := hk (1 / 4) ⟨by norm_num, by norm_num⟩ one_pos
    have h2 := hk (1 / 2) ⟨by norm_num, by norm_num⟩ one_pos
    linarith

/-- T6 (v). On `(0, ∞)` with `v = 0` and `H = -t`, the cone premise holds and `H` has no lower
bound, so no level exists. A primitive `Φ = t` of the bounded force `1` under `M = 0` therefore
admits no `P = Φ + k` with `P ≤ M` on an unbounded interval. -/
theorem unbounded_zero_rate :
    (∀ α β, α < β → Icc α β ⊆ Ioi (0 : ℝ) → ∀ z : ℝ → ℝ,
      ContinuousOn z (Icc α β) → (∀ t ∈ Icc α β, 0 ≤ z t) →
      ∫ t in α..β, z t = ∫ _ in α..β, (0 : ℝ) →
      0 ≤ ∫ t in α..β, (0 - t) * (z t - 0)) ∧
    ¬ ∃ k : ℝ, ∀ t ∈ Ioi (0 : ℝ), k ≤ 0 - t := by
  refine ⟨?_, ?_⟩
  · intro α β hαβ hsub z hz hz0 hmass
    have iz := cont_integrable hαβ.le hz
    have upper : ∫ t in α..β, t * z t ≤ ∫ t in α..β, β * z t := by
      refine intervalIntegral.integral_mono_on hαβ.le
        ((continuousOn_id.mul hz).intervalIntegrable_of_Icc hαβ.le) (iz.const_mul β)
        fun t ht => mul_le_mul_of_nonneg_right ht.2 (hz0 t ht)
    have nonneg : 0 ≤ ∫ t in α..β, t * z t :=
      intervalIntegral.integral_nonneg hαβ.le fun t ht =>
        mul_nonneg (le_of_lt (hsub ht)) (hz0 t ht)
    rw [intervalIntegral.integral_const_mul, hmass] at upper
    simp only [intervalIntegral.integral_zero, mul_zero] at upper
    have e : ∫ t in α..β, (0 - t) * (z t - 0) = -∫ t in α..β, t * z t := by
      rw [← intervalIntegral.integral_neg]
      congr 1
      funext t
      ring
    rw [e]
    linarith
  · rintro ⟨k, hk⟩
    have := hk (|k| + 1) (show (0 : ℝ) < |k| + 1 by positivity)
    linarith [le_abs_self k, neg_abs_le k]

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Threshold
