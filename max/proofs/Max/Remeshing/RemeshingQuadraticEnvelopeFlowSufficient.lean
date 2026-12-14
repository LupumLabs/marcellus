import Max.Remeshing.RemeshingQuadraticEnvelope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # Generator comparisons for finite envelopes

Nonpositive derivatives of the active pieces suffice for descent along a
continuous trajectory. The proof bounds the right slope at each time, including
ties between pieces.
-/

namespace Max.RemeshingQuadraticEnvelope

set_option autoImplicit false

open Filter Set
open scoped BigOperators Topology

variable {I : Type*} [Fintype I] [Nonempty I]

private theorem eventually_slope_maxValue_lt {p : I → ℝ → ℝ} {d : I → ℝ} {t r : ℝ}
    (hd : ∀ i, HasDerivWithinAt (p i) (d i) (Ici t) t)
    (hactive : ∀ i, p i t = maxValue p t → d i ≤ 0) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] t, slope (maxValue p) t s < r := by
  have hright : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
  have hp : ∀ᶠ s in 𝓝[>] t, ∀ i, p i s < maxValue p t + r * (s - t) := by
    apply Filter.eventually_all.2
    intro i
    by_cases hi : p i t = maxValue p t
    · have hlim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 (hd i).Ioi_of_Ici
      have hslope : ∀ᶠ s in 𝓝[>] t, slope (p i) t s < r :=
        hlim.eventually (Iio_mem_nhds ((hactive i hi).trans_lt hr))
      filter_upwards [hslope, hright] with s hs hts
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hts), hi] at hs
      linarith only [hs]
    · have hlt := lt_of_le_of_ne (piece_le_maxValue p t i) hi
      have hbelow : ∀ᶠ s in 𝓝[>] t, p i s < maxValue p t :=
        (hd i).Ioi_of_Ici.continuousWithinAt (Iio_mem_nhds hlt)
      filter_upwards [hbelow, hright] with s hs hts
      exact hs.trans_le (le_add_of_nonneg_right (mul_nonneg hr.le (sub_nonneg.mpr hts.le)))
  filter_upwards [hp, hright] with s hs hts
  have hmax : maxValue p s < maxValue p t + r * (s - t) := by
    exact (Finset.sup'_lt_iff Finset.univ_nonempty).2 (fun i _ => hs i)
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hts)]
  linarith only [hmax]

/-- A finite envelope is nonincreasing when the right derivative of each
active piece is nonpositive at every time before the right endpoint. -/
theorem antitoneOn_maxValue_of_active_deriv_nonpos {p d : I → ℝ → ℝ} {a b : ℝ}
    (hc : ∀ i, ContinuousOn (p i) (Icc a b))
    (hd : ∀ i t, t ∈ Ico a b → HasDerivWithinAt (p i) (d i t) (Ici t) t)
    (hactive : ∀ i t, t ∈ Ico a b → p i t = maxValue p t → d i t ≤ 0) :
    AntitoneOn (maxValue p) (Icc a b) := by
  intro s hs t ht hst
  have hm : ContinuousOn (maxValue p) (Icc s t) :=
    ContinuousOn.finset_sup'_apply Finset.univ_nonempty
      (fun i _ => (hc i).mono (Icc_subset_Icc hs.1 ht.2))
  have h := image_le_of_liminf_slope_right_le_deriv_boundary hm
    (B := fun _ => maxValue p s) (B' := fun _ => 0)
    le_rfl continuousOn_const (fun q _ => (hasDerivAt_const q (maxValue p s)).hasDerivWithinAt)
  refine h (fun q hq r hr => ?_) ⟨hst, le_rfl⟩
  have hab : q ∈ Ico a b := ⟨hs.1.trans hq.1, hq.2.trans_le ht.2⟩
  exact (eventually_slope_maxValue_lt (fun i => hd i q hab)
    (fun i hi => hactive i q hab hi) hr).frequently

/-- Nonnegative rates times the differences from the current piece give a
nonpositive bound whenever that piece is active. -/
theorem antitoneOn_maxValue_of_rate_bound {p d : I → ℝ → ℝ} {a b : ℝ}
    (hc : ∀ i, ContinuousOn (p i) (Icc a b))
    (hd : ∀ i t, t ∈ Ico a b → HasDerivWithinAt (p i) (d i t) (Ici t) t)
    (rate : I → I → ℝ) (hr : ∀ i j, 0 ≤ rate i j)
    (hbound : ∀ i t, t ∈ Ico a b → d i t ≤ ∑ j, rate i j * (p j t - p i t)) :
    AntitoneOn (maxValue p) (Icc a b) := by
  refine antitoneOn_maxValue_of_active_deriv_nonpos hc hd (fun i t ht hi => ?_)
  refine (hbound i t ht).trans (Finset.sum_nonpos (fun j _ => ?_))
  exact mul_nonpos_of_nonneg_of_nonpos (hr i j)
    (sub_nonpos.mpr ((piece_le_maxValue p t j).trans_eq hi.symm))

/-- Active derivatives give a descent edge for each nonnegative duration
of a flow with the prescribed piece derivatives. -/
theorem maxValue_flow_le_of_active_deriv_nonpos {X : Type*} (p d : I → X → ℝ)
    (flow : ℝ → X → X) (hzero : ∀ x, flow 0 x = x)
    (hd : ∀ i x t, HasDerivAt (fun s => p i (flow s x)) (d i (flow t x)) t)
    (hactive : ∀ i x, p i x = maxValue p x → d i x ≤ 0)
    (x : X) (t : ℝ) (ht : 0 ≤ t) : maxValue p (flow t x) ≤ maxValue p x := by
  have h := antitoneOn_maxValue_of_active_deriv_nonpos
    (p := fun i s => p i (flow s x)) (d := fun i s => d i (flow s x)) (a := 0) (b := t)
    (fun i s _ => (hd i x s).continuousAt.continuousWithinAt)
    (fun i s _ => (hd i x s).hasDerivWithinAt) (fun i s _ => hactive i (flow s x))
  have hstep := h (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩)
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩) ht
  change maxValue p (flow t x) ≤ maxValue p (flow 0 x) at hstep
  rwa [hzero] at hstep

/-- A global rate comparison supplies the active derivative bound. -/
theorem maxValue_flow_le_of_rate_bound {X : Type*} (p d : I → X → ℝ)
    (flow : ℝ → X → X) (hzero : ∀ x, flow 0 x = x)
    (hd : ∀ i x t, HasDerivAt (fun s => p i (flow s x)) (d i (flow t x)) t)
    (rate : I → I → ℝ) (hr : ∀ i j, 0 ≤ rate i j)
    (hbound : ∀ i x, d i x ≤ ∑ j, rate i j * (p j x - p i x))
    (x : X) (t : ℝ) (ht : 0 ≤ t) : maxValue p (flow t x) ≤ maxValue p x := by
  refine maxValue_flow_le_of_active_deriv_nonpos p d flow hzero hd (fun i y hi => ?_) x t ht
  refine (hbound i y).trans (Finset.sum_nonpos (fun j _ => ?_))
  exact mul_nonpos_of_nonneg_of_nonpos (hr i j)
    (sub_nonpos.mpr ((piece_le_maxValue p y j).trans_eq hi.symm))

end Max.RemeshingQuadraticEnvelope

/-- info: 'Max.RemeshingQuadraticEnvelope.maxValue_flow_le_of_rate_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.maxValue_flow_le_of_rate_bound
