import Max.Hypotheses.Electrostatics.FourCapsProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Homeomorph.Lemmas

/-! # A change of sphere coordinates exchanging a source and the origin

The same projective map acts on sphere points and on interior source vectors.
The inverse uses the opposite parameter. The gap identity keeps the positive
denominators on both sides and therefore also applies to the constant source.
-/

namespace Max.Hypotheses.Electrostatics.FourCaps.Mixed

open Metric

set_option autoImplicit false
noncomputable section

def scale (b : Point) := Real.sqrt (1 - ‖b‖ ^ 2)

def den (b x : Point) := 1 + inner ℝ b x

def boost (b x : Point) : Point :=
  (den b x)⁻¹ • (scale b • x + (1 + inner ℝ b x / (1 + scale b)) • b)

variable {b x z : Point}

theorem scale_pos (hb : ‖b‖ < 1) : 0 < scale b :=
  Real.sqrt_pos.mpr (by nlinarith [norm_nonneg b])

theorem den_pos (hb : ‖b‖ < 1) (hx : ‖x‖ ≤ 1) : 0 < den b x := by
  have h := real_inner_le_norm (-b) x
  rw [inner_neg_left, norm_neg] at h
  unfold den
  nlinarith [norm_nonneg b]

private theorem unit {p : Point} (hp : p ∈ sphere 0 1) : ‖p‖ = 1 := by
  rwa [mem_sphere, dist_zero_right] at hp

theorem defect (hb : ‖b‖ < 1) (hx : ‖x‖ ≤ 1) :
    1 - ‖boost b x‖ ^ 2 = scale b ^ 2 * (1 - ‖x‖ ^ 2) / (den b x) ^ 2 := by
  have hd := den_pos hb hx
  have hp := scale_pos hb
  have e : ‖b‖ ^ 2 = 1 - scale b ^ 2 := by
    rw [scale, Real.sq_sqrt (by nlinarith [norm_nonneg b])]
    ring
  rw [boost, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), mul_pow,
    norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm b x]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, e]
  field_simp
  unfold den
  ring

theorem inside (hb : ‖b‖ < 1) (hx : ‖x‖ < 1) : ‖boost b x‖ < 1 := by
  have h : 0 < 1 - ‖boost b x‖ ^ 2 := by
    rw [defect hb hx.le]
    exact div_pos (mul_pos (pow_pos (scale_pos hb) _) (by nlinarith [norm_nonneg x]))
      (pow_pos (den_pos hb hx.le) _)
  nlinarith

theorem on_sphere (hb : ‖b‖ < 1) (hz : z ∈ sphere 0 1) : boost b z ∈ sphere 0 1 := by
  have h := defect hb (unit hz).le
  rw [unit hz, one_pow, sub_self, mul_zero, zero_div] at h
  rw [mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg (boost b z)]

theorem gap (hb : ‖b‖ < 1) (hx : ‖x‖ ≤ 1) (hz : z ∈ sphere 0 1) :
    den b z * (1 - inner ℝ x (boost b z)) =
      den (-b) x * (1 - inner ℝ (boost (-b) x) z) := by
  have hd := den_pos hb (unit hz).le
  have he := den_pos (b := -b) (by rwa [norm_neg]) hx
  have hs : scale (-b) = scale b := by simp [scale]
  simp only [boost, real_inner_smul_left, real_inner_smul_right, inner_add_right,
    inner_add_left, hs, inner_neg_left, real_inner_comm b x]
  field_simp
  simp only [den, inner_neg_left]
  ring

theorem inverse (hb : ‖b‖ < 1) (hz : z ∈ sphere 0 1) :
    boost b (boost (-b) z) = z := by
  have hm := on_sphere (b := -b) (by rwa [norm_neg]) hz
  have eq := gap hb (unit hz).le hm
  rw [real_inner_self_eq_norm_sq, unit hm, one_pow, sub_self, mul_zero] at eq
  have h := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (den_pos hb (unit hm).le).ne')
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, unit (on_sphere hb hm), unit hz, real_inner_comm, ← h]
  norm_num

theorem continuous (hb : ‖b‖ < 1) : ContinuousOn (boost b) (sphere 0 1) := by
  have hd : Continuous (den b) := by unfold den; fun_prop
  have hp := scale_pos hb
  unfold boost
  refine (hd.continuousOn.inv₀ fun _ hz => (den_pos hb (unit hz).le).ne').smul ?_
  fun_prop (disch := positivity)

theorem annihilate (hb : ‖b‖ < 1) : boost (-b) b = 0 := by
  have hp := scale_pos hb
  have h : 1 + inner ℝ (-b) b / (1 + scale (-b)) = scale (-b) := by
    have he : scale (-b) = scale b := by simp [scale]
    have hs : scale b ^ 2 = 1 - ‖b‖ ^ 2 :=
      Real.sq_sqrt (by nlinarith [norm_nonneg b])
    rw [he, inner_neg_left, real_inner_self_eq_norm_sq]
    field_simp
    linarith
  rw [boost, h, smul_neg, add_neg_cancel, smul_zero]

/-- The coordinate map restricts to any two corresponding subsets, including
levels and strict superlevels. -/
def transfer (hb : ‖b‖ < 1) {P Q : Point → Prop}
    (law : ∀ z ∈ sphere (0 : Point) 1, P (boost b z) ↔ Q z) :
    {x : Point // x ∈ sphere 0 1 ∧ P x} ≃ₜ {z : Point // z ∈ sphere 0 1 ∧ Q z} := by
  have hn : ‖-b‖ < 1 := by rwa [norm_neg]
  refine
    { toFun := fun x => ⟨boost (-b) x.val, on_sphere hn x.property.1,
        (law _ (on_sphere hn x.property.1)).mp (by rw [inverse hb x.property.1]; exact x.property.2)⟩
      invFun := fun z => ⟨boost b z.val, on_sphere hb z.property.1,
        (law _ z.property.1).mpr z.property.2⟩
      left_inv := fun x => Subtype.ext (inverse hb x.property.1)
      right_inv := fun z => Subtype.ext (by simpa using inverse hn z.property.1)
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact ((continuous hn).comp_continuous continuous_subtype_val
      (fun x => x.property.1)).subtype_mk _
  · exact ((continuous hb).comp_continuous continuous_subtype_val
      (fun z => z.property.1)).subtype_mk _

end
end Max.Hypotheses.Electrostatics.FourCaps.Mixed
