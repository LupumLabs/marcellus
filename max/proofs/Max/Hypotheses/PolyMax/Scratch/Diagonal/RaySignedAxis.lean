import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayGaugeArea

/-! # A radial error computed from the actual signed first jet

For displacement u choose the least-squares multiple of F to subtract
from Ju. Divide its residual by the tail of a prescribed positive
length. A second term bounds the full operator on the displacement
ball. Both comparisons retain cancellations in the full signed sum.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedAxis

open RayCrossover
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

abbrev Matrix := Space →L[ℝ] Space

variable {F v u : Space} {d B : ℝ} {A : Matrix}

def rate (F v : Space) := ⟪v,F⟫ / ‖F‖^2

def residual (F v : Space) := v - rate F v • F

def bill (d : ℝ) (u F : Space) (A : Matrix) :=
  max 1 (max (‖A‖ * ‖u‖ / (4194304 * ‖F‖))
    (‖residual F (A u)‖ / (524288 * tail ‖u‖ d * ‖F‖)))

theorem positive (hu : u ≠ 0) (hd : 0 < d) : 0 < tail ‖u‖ d :=
  lt_min (div_pos (norm_pos_iff.mpr hu) hd) (div_pos hd (norm_pos_iff.mpr hu))

theorem best (hf : F ≠ 0) (v : Space) (k : ℝ) :
    ‖residual F v‖ ≤ ‖v - k • F‖ := by
  have nz := norm_ne_zero_iff.mpr hf
  have normal : ⟪residual F v,F⟫ = 0 := by
    rw [residual,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,rate]
    field_simp
    ring
  have diff : v - k • F = residual F v + (rate F v - k) • F := by
    rw [residual,sub_smul]
    abel
  rw [diff]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_smul_right,normal]
  linarith only [sq_nonneg ‖(rate F v-k) • F‖]

theorem enough (hf : F ≠ 0) (hu : u ≠ 0) (hd : 0 < d) (b : 1 ≤ B)
    (side : ‖A‖ * ‖u‖ ≤ 4194304 * (B * ‖F‖)) (k : ℝ)
    (low : ‖A u - k • F‖ ≤ 524288 * tail ‖u‖ d * (B * ‖F‖)) :
    bill d u F A ≤ B := by
  have fp := norm_pos_iff.mpr hf
  have tp := positive hu hd
  refine max_le b (max_le ((div_le_iff₀ (by positivity)).mpr ?_)
    ((div_le_iff₀ (by positivity)).mpr ?_))
  · exact side.trans_eq (by ring)
  exact (best hf _ k).trans (low.trans_eq (by ring))

theorem paid (hf : F ≠ 0) (hu : u ≠ 0) (hd : 0 < d) (A : Matrix) :
    let B := bill d u F A
    1 ≤ B ∧ ‖A‖ * ‖u‖ ≤ 4194304 * (B * ‖F‖) ∧
    ‖residual F (A u)‖ ≤ 524288 * tail ‖u‖ d * (B * ‖F‖) := by
  have fp := norm_pos_iff.mpr hf
  have tp := positive hu hd
  have a : ‖A‖ * ‖u‖ / (4194304 * ‖F‖) ≤ bill d u F A :=
    le_max_of_le_right (le_max_left ..)
  have b : ‖residual F (A u)‖ / (524288 * tail ‖u‖ d * ‖F‖) ≤ bill d u F A :=
    le_max_of_le_right (le_max_right ..)
  exact ⟨le_max_left ..,((div_le_iff₀ (by positivity)).mp a).trans_eq (by ring),
    ((div_le_iff₀ (by positivity)).mp b).trans_eq (by ring)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedAxis
