import Max.Hypotheses.PolyMax.Conditioned.WeakSite.Kernel
import Max.Hypotheses.PolyMax.Sheet.Coordinates

/-! # Two sources whose fields nearly cancel

Near cancellation fixes the ratio of the two distances and makes the two
displacements nearly parallel. Only the displacements from the two
sources enter. Their difference need not be the vector between two sites.
`Poised` does not compare the two strengths. `Balanced` adds a factor of
two between them.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Conditioned.WeakSite Sheet

set_option autoImplicit false
noncomputable section

/-- The ratio of the distances to the stronger and the weaker source at a zero. -/
def ratio (ca cb : ℝ) : ℝ := Real.sqrt (|ca| / |cb|)

/-- Whether the two strengths have the same sign. -/
def like (ca cb : ℝ) : Bool := decide (0 < ca * cb)

variable {ca cb ε : ℝ} {u v : Space}

theorem polarity_sq (s : Bool) : polarity s * polarity s = 1 := by
  cases s <;> norm_num [polarity]

theorem abs_polarity (s : Bool) : |polarity s| = 1 := by
  cases s <;> norm_num [polarity]

/-- The relative sign moves a signed strength onto the other one. -/
theorem like_mul (ha : ca ≠ 0) (hb : cb ≠ 0) :
    polarity (like ca cb) * cb * |ca| = ca * |cb| := by
  rcases lt_or_gt_of_ne ha with a | a <;> rcases lt_or_gt_of_ne hb with b | b
  · simp [like, polarity, mul_pos_of_neg_of_neg a b, abs_of_neg a, abs_of_neg b, mul_comm]
  · simp [like, polarity, (mul_neg_of_neg_of_pos a b).not_gt, abs_of_neg a, abs_of_pos b,
      mul_comm]
  · simp [like, polarity, (mul_neg_of_pos_of_neg a b).not_gt, abs_of_pos a, abs_of_neg b,
      mul_comm]
  · simp [like, polarity, mul_pos a b, abs_of_pos a, abs_of_pos b, mul_comm]

theorem ratio_sq (hb : cb ≠ 0) : ratio ca cb ^ 2 * |cb| = |ca| := by
  have pb := abs_pos.mpr hb
  rw [ratio, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ pb.ne']

theorem ratio_ge (hb : cb ≠ 0) (two : 2 * |cb| ≤ |ca|) : 7/5 ≤ ratio ca cb := by
  have pb := abs_pos.mpr hb
  rw [ratio, Real.le_sqrt' (by norm_num), le_div_iff₀ pb]
  linarith only [two, pb]

theorem ratio_one (hb : cb ≠ 0) (le : |cb| ≤ |ca|) : 1 ≤ ratio ca cb := by
  rw [ratio, Real.one_le_sqrt, le_div_iff₀ (abs_pos.mpr hb), one_mul]
  exact le

theorem ratio_pos (ha : ca ≠ 0) (hb : cb ≠ 0) : 0 < ratio ca cb :=
  Real.sqrt_pos.mpr (div_pos (abs_pos.mpr ha) (abs_pos.mpr hb))

/-- Two sources seen from one point with displacements u and v. The total
field is small compared to the field of the first source alone. The two
strengths are not compared. -/
structure Poised (ca cb : ℝ) (u v : Space) (ε : ℝ) : Prop where
  leading : ca ≠ 0
  active : cb ≠ 0
  left : u ≠ 0
  right : v ≠ 0
  nonneg : 0 ≤ ε
  small : ε ≤ 1/100
  cancel : ‖source ca u + source cb v‖ ≤ ε * (|ca| / ‖u‖^2)

namespace Poised

variable (h : Poised ca cb u v ε)

include h

/-- The two unsigned field strengths agree to the same relative precision. -/
theorem fields : |(|ca| / ‖u‖^2) - |cb| / ‖v‖^2| ≤ ε * (|ca| / ‖u‖^2) := by
  have t := abs_norm_sub_norm_le (source ca u) (-source cb v)
  rw [norm_neg, sub_neg_eq_add, norm_source _ h.left, norm_source _ h.right] at t
  exact t.trans h.cancel

/-- The displacements are antiparallel for like signs and parallel otherwise. -/
theorem aligned :
    ‖u + (polarity (like ca cb) * (‖u‖ / ‖v‖)) • v‖ ≤ 2 * ε * ‖u‖ := by
  have pa := norm_pos_iff.mpr h.left
  have pb := norm_pos_iff.mpr h.right
  have qa := abs_pos.mpr h.leading
  let σ := polarity (like ca cb)
  have lm : σ * cb * |ca| = ca * |cb| := like_mul h.leading h.active
  have unit : |σ| = 1 := abs_polarity _
  have sq : σ * σ = 1 := polarity_sq _
  let A := ca / ‖u‖^3
  let B := cb / ‖v‖^3
  have absA : |A| = |ca| / ‖u‖^3 := by
    rw [abs_div, abs_of_pos (pow_pos pa 3)]
  have split : A • (u + (σ * (‖u‖ / ‖v‖)) • v) =
      (source ca u + source cb v) - (B - A * σ * (‖u‖ / ‖v‖)) • v := by
    simp only [source, A, B]
    module
  have rest : |B - A * σ * (‖u‖ / ‖v‖)| * ‖v‖ = |(|ca| / ‖u‖^2) - |cb| / ‖v‖^2| := by
    have e : (B - A * σ * (‖u‖ / ‖v‖)) * ‖v‖ * σ * |ca| =
        ca * (|cb| / ‖v‖^2 - |ca| / ‖u‖^2) := by
      have e₁ : (B - A * σ * (‖u‖ / ‖v‖)) * ‖v‖ * σ * |ca| =
          σ * cb * |ca| / ‖v‖^2 - σ * σ * (ca * |ca|) / ‖u‖^2 := by
        simp only [A, B]
        field_simp
      rw [e₁, lm, sq]
      ring
    have n := congrArg abs e
    rw [abs_mul, abs_mul, abs_mul, unit, mul_one, abs_abs, abs_of_pos pb, abs_mul,
      mul_comm, abs_sub_comm (|cb| / ‖v‖^2)] at n
    exact mul_left_cancel₀ (abs_ne_zero.mpr h.leading) n
  have total : |A| * ‖u + (σ * (‖u‖ / ‖v‖)) • v‖ ≤ 2 * ε * (|ca| / ‖u‖^2) := by
    rw [← Real.norm_eq_abs, ← norm_smul, split]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, rest]
    linarith only [h.cancel, h.fields]
  rw [absA] at total
  have pw : 0 < |ca| / ‖u‖^3 := by positivity
  apply le_of_mul_le_mul_left _ pw
  apply total.trans_eq
  field_simp

end Poised

/-- Two sources seen from one point with displacements u and v. The total
field is small compared to the field of the stronger source alone. -/
structure Balanced (ca cb : ℝ) (u v : Space) (ε : ℝ) : Prop where
  strong : 2 * |cb| ≤ |ca|
  active : cb ≠ 0
  left : u ≠ 0
  right : v ≠ 0
  nonneg : 0 ≤ ε
  small : ε ≤ 1/100
  cancel : ‖source ca u + source cb v‖ ≤ ε * (|ca| / ‖u‖^2)

namespace Balanced

variable (h : Balanced ca cb u v ε)

include h

theorem leading : ca ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by linarith only [abs_pos.mpr h.active]) h.strong)

/-- The factor of two is dropped. -/
theorem poised : Poised ca cb u v ε :=
  ⟨h.leading, h.active, h.left, h.right, h.nonneg, h.small, h.cancel⟩

/-- The two unsigned field strengths agree to the same relative precision. -/
theorem fields : |(|ca| / ‖u‖^2) - |cb| / ‖v‖^2| ≤ ε * (|ca| / ‖u‖^2) :=
  h.poised.fields

private theorem cross : (1 - ε) * |ca| * ‖v‖^2 ≤ |cb| * ‖u‖^2 := by
  have pa := norm_pos_iff.mpr h.left
  have pb := norm_pos_iff.mpr h.right
  have lo : (1 - ε) * (|ca| / ‖u‖^2) ≤ |cb| / ‖v‖^2 := by
    linarith only [(abs_le.mp h.fields).2]
  rwa [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] at lo

/-- The stronger source is farther by a definite factor. -/
theorem radii : 7/5 * ‖v‖ ≤ ‖u‖ := by
  have pb := norm_pos_iff.mpr h.right
  have qb := abs_pos.mpr h.active
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ qb
  calc
    _ = 49/50 * (2 * |cb|) * ‖v‖^2 := by ring
    _ ≤ (1 - ε) * |ca| * ‖v‖^2 := by
      gcongr
      · linarith only [h.small]
      · linarith only [h.small]
      · exact h.strong
    _ ≤ _ := h.cross

/-- The inverse-cube weight of the stronger source is the smaller one. -/
theorem slopes : |ca| / ‖u‖^3 ≤ 3/4 * (|cb| / ‖v‖^3) := by
  have pa := norm_pos_iff.mpr h.left
  have pb := norm_pos_iff.mpr h.right
  have qb := abs_pos.mpr h.active
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have s₁ : (1 - ε) * |ca| * ‖v‖^2 * ‖v‖ ≤ |cb| * ‖u‖^2 * (5/7 * ‖u‖) :=
    mul_le_mul h.cross (by linarith only [h.radii]) pb.le (by positivity)
  have s₂ : 99/100 * (|ca| * ‖v‖^3) ≤ (1 - ε) * |ca| * ‖v‖^2 * ‖v‖ := by
    have : 99/100 * (|ca| * ‖v‖^2 * ‖v‖) ≤ (1 - ε) * (|ca| * ‖v‖^2 * ‖v‖) := by
      gcongr
      linarith only [h.small]
    linarith only [this]
  have pos : 0 ≤ |cb| * ‖u‖^3 := by positivity
  linarith only [s₁, s₂, pos]

/-- The difference of the displacements controls the larger one. -/
theorem reach : ‖u‖ ≤ 7/2 * ‖u - v‖ := by
  linarith only [norm_sub_norm_le u v, h.radii]

/-- The displacements are antiparallel for like signs and parallel otherwise. -/
theorem aligned :
    ‖u + (polarity (like ca cb) * (‖u‖ / ‖v‖)) • v‖ ≤ 2 * ε * ‖u‖ :=
  h.poised.aligned

end Balanced

end
end Max.Hypotheses.PolyMax.Annulus.Duo
