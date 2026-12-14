import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison.Continuation
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Continuity in `C⁰` does not suffice

`ContinuationC0` is the continuation principle with the joint continuity of slopes dropped:
each member is `C¹`, values are jointly continuous, the tangency rule holds and short chords
are good. It is false. On `(0, 1]` put `h(d) = max (d - 1/2) 0` and
`z d s = (d - s) · s (h - s)/(h + s)`. For `d ≤ 1/2` this is `s (s - d)`, good. For `d > 1/2` it
is positive on `(0, h)`, with `z' d 0 = d > 0`. The factor `s (h - s)/(h + s)` is continuous on
the closed quadrant, bounded by `s`, so values are jointly continuous; the slope at `s = 0` jumps
from `-1/2` to `1/2` across `d = 1/2`. No member has a tangency (every zero is simple), so the
rule holds. Openness needs the slopes at the ends, which is why the report needs an
equicontinuity estimate on velocities.
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison

open Set Filter Topology

/-- The continuation principle with slopes not required to be jointly continuous. -/
def ContinuationC0 : Prop :=
  ∀ (a b : ℝ) (z z' : ℝ → ℝ → ℝ),
    (∀ d ∈ Ioc a b, ∀ s ∈ Icc a d, HasDerivWithinAt (z d) (z' d s) (Icc a d) s) →
    (∀ d ∈ Ioc a b, ContinuousOn (z' d) (Icc a d)) →
    (∀ d ∈ Ioc a b, z d a = 0) → (∀ d ∈ Ioc a b, z d d = 0) →
    ContinuousOn (fun p : ℝ × ℝ => z p.1 (a + p.2 * (p.1 - a))) (Ioc a b ×ˢ Icc 0 1) →
    (∀ d ∈ Ioc a b, ∀ s ∈ Icc a d, z d s = 0 → z' d s = 0 →
      ∃ ε > 0, ∀ u ∈ Icc a d, u ≠ s → |u - s| < ε → 0 < z d u) →
    (∃ d₀ ∈ Ioc a b, ∀ d ∈ Ioc a d₀, (∀ s ∈ Ioo a d, z d s < 0) ∧ z' d a < 0 ∧ 0 < z' d d) →
    ∀ d ∈ Ioc a b, (∀ s ∈ Ioo a d, z d s < 0) ∧ z' d a < 0 ∧ 0 < z' d d

namespace CZero

/-- The height of the positive bump. -/
noncomputable def h (d : ℝ) : ℝ := max (d - 1 / 2) 0

/-- `s (h - s)/(h + s)`, continuous on the closed quadrant with value `0` at the corner. -/
noncomputable def φ (q : ℝ × ℝ) : ℝ := q.2 * (q.1 - q.2) / (q.1 + q.2)

noncomputable def z (d s : ℝ) : ℝ := (d - s) * φ (h d, s)

noncomputable def z' (d s : ℝ) : ℝ :=
  if d ≤ 1 / 2 then 2 * s - d else
    -φ (h d, s) + (d - s) * ((h d ^ 2 - 2 * h d * s - s ^ 2) / (h d + s) ^ 2)

theorem h_low {d : ℝ} (hd : d ≤ 1 / 2) : h d = 0 := max_eq_right (by linarith)

theorem h_high {d : ℝ} (hd : 1 / 2 < d) : h d = d - 1 / 2 := max_eq_left (by linarith)

theorem z_low {d : ℝ} (hd : d ≤ 1 / 2) (s : ℝ) : z d s = s * (s - d) := by
  simp only [z, φ, h_low hd, zero_sub, zero_add]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · field_simp
    ring

theorem φ_abs_le {q : ℝ × ℝ} (h1 : 0 ≤ q.1) (h2 : 0 ≤ q.2) : |φ q| ≤ q.2 := by
  unfold φ
  rcases eq_or_lt_of_le (add_nonneg h1 h2) with h | h
  · rw [← h, div_zero, abs_zero]; exact h2
  · rw [abs_div, abs_mul, abs_of_nonneg h2, abs_of_pos h, div_le_iff₀ h]
    have : |q.1 - q.2| ≤ q.1 + q.2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [mul_le_mul_of_nonneg_left this h2]

theorem φ_continuousOn : ContinuousOn φ (Ici 0 ×ˢ Ici 0) := by
  intro q hq
  have h1 : 0 ≤ q.1 := hq.1
  have h2 : 0 ≤ q.2 := hq.2
  by_cases hq0 : q.1 + q.2 = 0
  · have e1 : q.1 = 0 := by linarith
    have e2 : q.2 = 0 := by linarith
    have hφq : φ q = 0 := by simp [φ, e2]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx hdist => ?_⟩
    rw [Real.dist_eq, hφq, sub_zero]
    refine (φ_abs_le hx.1 hx.2).trans_lt ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, e1, e2, sub_zero, sub_zero] at hdist
    exact lt_of_le_of_lt ((le_abs_self _).trans (le_max_right _ _)) hdist
  · exact ((continuousAt_snd.mul (continuousAt_fst.sub continuousAt_snd)).div
      (continuousAt_fst.add continuousAt_snd) hq0).continuousWithinAt

theorem z_hasDerivAt {d s : ℝ} (hs : 0 ≤ s) : HasDerivAt (z d) (z' d s) s := by
  by_cases hlow : d ≤ 1 / 2
  · have e : z d = fun s => s * (s - d) := funext (z_low hlow)
    rw [e]
    simp only [z', hlow, if_true]
    refine (HasDerivAt.mul (hasDerivAt_id' s) ((hasDerivAt_id' s).sub_const d)).congr_deriv ?_
    ring
  · have hh : h d = d - 1 / 2 := h_high (not_le.1 hlow)
    have hpos : 0 < h d + s := by rw [hh]; linarith [not_le.1 hlow]
    simp only [z', hlow, if_false]
    have hφ : HasDerivAt (fun s => s * (h d - s) / (h d + s))
        ((h d ^ 2 - 2 * h d * s - s ^ 2) / (h d + s) ^ 2) s := by
      refine (HasDerivAt.div (HasDerivAt.mul (hasDerivAt_id' s)
        ((hasDerivAt_id' s).const_sub (h d))) ((hasDerivAt_id' s).const_add (h d))
        hpos.ne').congr_deriv ?_
      simp only [Pi.mul_apply]
      field_simp
      ring
    refine (HasDerivAt.mul ((hasDerivAt_id' s).const_sub d) hφ).congr_deriv ?_
    simp only [φ]
    ring

theorem z'_continuousOn {d : ℝ} : ContinuousOn (z' d) (Icc 0 d) := by
  by_cases hlow : d ≤ 1 / 2
  · have e : ∀ s, z' d s = 2 * s - d := fun s => by rw [z', if_pos hlow]
    exact (by fun_prop : Continuous fun s : ℝ => 2 * s - d).continuousOn.congr fun s _ => e s
  · have hh : h d = d - 1 / 2 := h_high (not_le.1 hlow)
    have e : ∀ s, z' d s = -(s * (h d - s) / (h d + s)) +
        (d - s) * ((h d ^ 2 - 2 * h d * s - s ^ 2) / (h d + s) ^ 2) := fun s => by
      rw [z', if_neg hlow, φ]
    refine ContinuousOn.congr ?_ fun s _ => e s
    refine ContinuousOn.add (ContinuousOn.neg ?_) (ContinuousOn.mul (by fun_prop) ?_)
    · exact (by fun_prop : Continuous fun s : ℝ => s * (h d - s)).continuousOn.div
        (by fun_prop) fun s hs => by rw [hh]; linarith [hs.1, not_le.1 hlow]
    · exact (by fun_prop : Continuous fun s : ℝ => h d ^ 2 - 2 * h d * s - s ^ 2).continuousOn.div
        (by fun_prop) fun s hs => by
          rw [hh]; exact pow_ne_zero 2 (by linarith [hs.1, not_le.1 hlow])

/-- Every hypothesis of `ContinuationC0` holds and the member at `d = 1` is not good. -/
theorem witness :
    (∀ d ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc 0 d, HasDerivWithinAt (z d) (z' d s) (Icc 0 d) s) ∧
    (∀ d ∈ Ioc (0 : ℝ) 1, ContinuousOn (z' d) (Icc 0 d)) ∧
    (∀ d ∈ Ioc (0 : ℝ) 1, z d 0 = 0) ∧ (∀ d ∈ Ioc (0 : ℝ) 1, z d d = 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => z p.1 (0 + p.2 * (p.1 - 0))) (Ioc 0 1 ×ˢ Icc 0 1) ∧
    (∀ d ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc 0 d, z d s = 0 → z' d s = 0 →
      ∃ ε > 0, ∀ u ∈ Icc 0 d, u ≠ s → |u - s| < ε → 0 < z d u) ∧
    (∀ d ∈ Ioc (0 : ℝ) (1 / 2), (∀ s ∈ Ioo 0 d, z d s < 0) ∧ z' d 0 < 0 ∧ 0 < z' d d) ∧
    z' 1 0 = 1 ∧ (∀ s ∈ Ioo (0 : ℝ) (1 / 2), 0 < z 1 s) := by
  refine ⟨fun d _ s hs => (z_hasDerivAt hs.1).hasDerivWithinAt,
    fun d _ => z'_continuousOn, fun d _ => by simp [z, φ],
    fun d _ => by simp [z], ?_, ?_, ?_, ?_, ?_⟩
  · -- Values: `(d - t d) · φ(h d, t d)`.
    have hc : ContinuousOn (fun p : ℝ × ℝ => (p.1 - p.2 * p.1) * φ (h p.1, p.2 * p.1))
        (Ioc 0 1 ×ˢ Icc 0 1) := by
      refine ContinuousOn.mul (by fun_prop) (φ_continuousOn.comp (by unfold h; fun_prop) ?_)
      intro p hp
      exact ⟨(le_max_right _ _ : (0 : ℝ) ≤ max (p.1 - 1 / 2) 0), mul_nonneg hp.2.1 hp.1.1.le⟩
    refine hc.congr fun p _ => ?_
    simp only [z, zero_add, sub_zero]
  · -- No member has a tangency: every zero is simple.
    intro d hd s hs h0 h0'
    exfalso
    by_cases hlow : d ≤ 1 / 2
    · rw [z_low hlow] at h0
      simp only [z', hlow, if_true] at h0'
      rcases mul_eq_zero.1 h0 with h | h
      · rw [h] at h0'; linarith [hd.1]
      · have : s = d := by linarith
        rw [this] at h0'; linarith [hd.1]
    · have hd1 : 1 / 2 < d := not_le.1 hlow
      set k := h d with hk
      have hh : k = d - 1 / 2 := h_high hd1
      have hk0 : 0 < k := by rw [hh]; linarith
      have hpos : 0 < k + s := by linarith [hs.1]
      simp only [z', hlow, if_false, φ] at h0'
      simp only [z, φ] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · -- `s = d`: the slope there is `d (d - k)/(k + d) ≠ 0`.
        have e : s = d := by linarith
        rw [e, sub_self, zero_mul, add_zero, neg_eq_zero] at h0'
        rcases div_eq_zero_iff.1 h0' with h' | h'
        · rcases mul_eq_zero.1 h' with h'' | h'' <;> linarith [hd.1]
        · linarith [hd.1]
      · rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hpos.ne') with h | h
        · -- `s = 0`: the slope there is `d`.
          rw [h] at h0'
          have : (k ^ 2 - 2 * k * 0 - 0 ^ 2) / (k + 0) ^ 2 = 1 := by field_simp; ring
          rw [this] at h0'
          simp at h0'
          linarith [hd.1]
        · -- `s = k`: the slope there is `-(d - k)/2`.
          have e : s = k := by linarith
          rw [e] at h0'
          have : (k ^ 2 - 2 * k * k - k ^ 2) / (k + k) ^ 2 = -1 / 2 := by field_simp; ring
          rw [this, sub_self, mul_zero, zero_div, neg_zero, zero_add] at h0'
          rcases mul_eq_zero.1 h0' with h' | h' <;> linarith
  · intro d hd
    have hlow : d ≤ 1 / 2 := hd.2
    simp only [z', hlow, if_true]
    refine ⟨fun s hs => ?_, by linarith [hd.1], by linarith [hd.1]⟩
    rw [z_low hlow]
    exact mul_neg_of_pos_of_neg hs.1 (by linarith [hs.2])
  · simp only [z', φ, h]
    norm_num
  · intro s hs
    have hh : h 1 = 1 / 2 := by norm_num [h]
    simp only [z, φ, hh]
    exact mul_pos (by linarith [hs.2])
      (div_pos (mul_pos hs.1 (by linarith [hs.2])) (by linarith [hs.1]))

end CZero

/-- K5: continuity of the family in `C⁰`, with each member `C¹`, the tangency rule and good short
chords, does not make every member good. -/
theorem not_continuationC0 : ¬ ContinuationC0 := by
  intro H
  obtain ⟨hd, hc', hl, hr, hc, ht, hs, h1, -⟩ := CZero.witness
  have := (H 0 1 CZero.z CZero.z' hd hc' hl hr hc ht ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hs⟩ 1
    ⟨by norm_num, le_rfl⟩).2.1
  rw [h1] at this
  norm_num at this

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison
