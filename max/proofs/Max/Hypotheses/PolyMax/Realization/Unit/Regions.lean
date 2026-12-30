import Max.Hypotheses.PolyMax.Realization.Unit.Assembly
import Max.Hypotheses.PolyMax.Realization.Unit.Cap

/-! # Two limiting geometries with fixed unit strengths

The reciprocal centers can separate toward zero and infinity. At the
other endpoint both clusters and all sites can approach the same pole.
-/

namespace Max.Hypotheses.PolyMax.Realization.UnitCharges

open Inversion Filter Topology

set_option autoImplicit false
noncomputable section

variable {D N L M : ℕ} (σ : Split N L M)

/-- A configuration of the specified signs with a cluster near each
center. The placement can depend on the neighborhoods. -/
def Paired (σ : Split N L M) (D : ℕ) (a b : ℝ) : Prop :=
  ∀ U V : Set Space, U ∈ 𝓝 (a • e) → V ∈ 𝓝 (a⁻¹ • e) →
    ∃ p, Placement σ p ∧ (∀ i, b < p i 1) ∧
      Cluster p (signs σ) D U ∧ Cluster p (signs σ) D V

theorem separated (hl : D+1 < L) (hm : D+1 < M) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), Paired σ D a (-2) := by
  filter_upwards [fitted_zero hl, fitted_zero hm, self_mem_nhdsWithin,
    (gt_mem_nhds zero_lt_one : {x : ℝ | x < 1} ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds]
      with a first second ha h1 U V hu hv
  obtain ⟨p, placed, _, left, right⟩ := pair σ ha h1 first second hu hv
  refine ⟨p, placed, fun i => ?_, left, right⟩
  have h : |p i 1| ≤ 1 := by simpa [placed.unit] using PiLp.norm_apply_le (p i) 1
  linarith [(abs_le.mp h).1]

theorem concentrated (hl : D < L) (hm : D < M) {b : ℝ} (hb : b < 1) :
    ∀ᶠ a in 𝓝[<] (1 : ℝ), Paired σ D a b := by
  obtain ⟨c, hc, first⟩ := Weighted.realizable_one hl
  obtain ⟨d, hd, second⟩ := Weighted.realizable_one hm
  have pos : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < a :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [first, second, near_cap hb (lt_min hc hd), self_mem_nhdsWithin, pos]
    with a l m height h1 ha U V hu hv
  have lt : a < 1 := h1
  obtain ⟨p, placed, gap, left, right⟩ :=
    pair σ ha lt (Fitted.weaken l (min_le_left c d)) (Fitted.weaken m (min_le_right c d)) hu hv
  refine ⟨p, placed, fun i => ?_, left, right⟩
  have h := height _ _ (side_ne σ i) (J_unit ha lt (placed.unit i)) (gap i)
  rwa [J_involutive ha lt (p i)] at h

end
end Max.Hypotheses.PolyMax.Realization.UnitCharges
