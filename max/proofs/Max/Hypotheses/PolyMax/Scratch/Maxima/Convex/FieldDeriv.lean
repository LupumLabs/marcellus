import Mathlib
import Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.CexField

/-! # The derivatives written out in `CexField.lean` are the derivatives

The checker's addition to certificate 2 of "(U) is false for m = 1" (verdict U-refuted-field of
`reports/ConvexCheck.txt`, section 1): `fea, feb` are the partial derivatives of `fe`, and
`feaa, feab, febb` those of `fea, feb`. With it certificate 2 is Lean up to the textbook identity
∂ᵢ∂ⱼ √e = (2 e eᵢⱼ - eᵢ eⱼ)/(4 e^{3/2}). Written by the checker of round two (fifteenth session,
`lean/FieldDeriv.lean` of `max.7QrDMqtq`; axioms of `d_fe_a`, `d_fea_a`, `d_feb_b`: propext,
Classical.choice, Quot.sound). The source file repeated the definitions `fxi, fe, fea, feb, feaa,
feab, febb` of `CexField.lean` character for character; here it imports `CexField` and uses
those definitions instead, so the derivatives are proved for the very functions of the
certificate. `#print axioms` dropped, long lines wrapped, statements and proofs otherwise
unchanged.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.FieldDeriv

open Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.CexField

macro "dfin" : tactic => `(tactic|
  first
  | ring1
  | (norm_num; ring1)
  | (field_simp; ring1)
  | (norm_num; field_simp; ring1)
  | (norm_num; field_simp; done)
  | (field_simp; done)
  | (simp; field_simp; ring1))

theorem dInv2 (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-2 * (t ^ 3)⁻¹) t := by
  have h := (hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)
  exact h.congr_deriv (by dfin)

theorem dInv3 (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => (s ^ 3)⁻¹) (-3 * (t ^ 4)⁻¹) t := by
  have h := (hasDerivAt_pow 3 t).inv (pow_ne_zero 3 ht)
  exact h.congr_deriv (by dfin)

/-- ∂fe/∂u_a = fea. -/
theorem d_fe_a (ua ub : ℝ) (ha : ua ≠ 0) : HasDerivAt (fun s => fe s ub) (fea ua ub) ua := by
  have h1 := dInv2 ua ha
  have h2 := ((h1.sub_const ((ub ^ 2)⁻¹)).div_const 4).add_const 1
  have h3 := h1.sub (h2.pow 2)
  have key : (fun s => fe s ub) =
      fun s : ℝ => (s ^ 2)⁻¹ - (((s ^ 2)⁻¹ - (ub ^ 2)⁻¹) / 4 + 1) ^ 2 := by
    funext s; simp only [fe, fxi]
  rw [key]
  exact h3.congr_deriv (by simp only [fea, fxi]; dfin)

/-- ∂fe/∂u_b = feb. -/
theorem d_fe_b (ua ub : ℝ) (hb : ub ≠ 0) : HasDerivAt (fun s => fe ua s) (feb ua ub) ub := by
  have h1 := dInv2 ub hb
  have h2 := ((h1.const_sub ((ua ^ 2)⁻¹)).div_const 4).add_const 1
  have h3 := (h2.pow 2).const_sub ((ua ^ 2)⁻¹)
  have key : (fun s => fe ua s) =
      fun s : ℝ => (ua ^ 2)⁻¹ - (((ua ^ 2)⁻¹ - (s ^ 2)⁻¹) / 4 + 1) ^ 2 := by
    funext s; simp only [fe, fxi]
  rw [key]
  exact h3.congr_deriv (by simp only [feb, fxi]; dfin)

/-- ∂fea/∂u_a = feaa. -/
theorem d_fea_a (ua ub : ℝ) (ha : ua ≠ 0) :
    HasDerivAt (fun s => fea s ub) (feaa ua ub) ua := by
  have h1 := dInv2 ua ha
  have h3' := dInv3 ua ha
  have h2 := ((((h1.sub_const ((ub ^ 2)⁻¹)).div_const 4).add_const 1).div_const 2).const_sub 1
  have h4 := h2.mul (h3'.const_mul (-2))
  have key : (fun s => fea s ub) =
      fun s : ℝ => (1 - (((s ^ 2)⁻¹ - (ub ^ 2)⁻¹) / 4 + 1) / 2) * (-2 * (s ^ 3)⁻¹) := by
    funext s; simp only [fea, fxi]
  rw [key]
  exact h4.congr_deriv (by simp only [feaa, fxi]; dfin)

/-- ∂fea/∂u_b = feab. -/
theorem d_fea_b (ua ub : ℝ) (hb : ub ≠ 0) :
    HasDerivAt (fun s => fea ua s) (feab ua ub) ub := by
  have h1 := dInv2 ub hb
  have h2 := (((((h1.const_sub ((ua ^ 2)⁻¹)).div_const 4).add_const 1).div_const 2).const_sub
    1).mul_const (-2 * (ua ^ 3)⁻¹)
  have key : (fun s => fea ua s) =
      fun s : ℝ => (1 - (((ua ^ 2)⁻¹ - (s ^ 2)⁻¹) / 4 + 1) / 2) * (-2 * (ua ^ 3)⁻¹) := by
    funext s; simp only [fea, fxi]
  rw [key]
  exact h2.congr_deriv (by simp only [feab]; dfin)

/-- ∂feb/∂u_a = feab (symmetry of the mixed derivative). -/
theorem d_feb_a (ua ub : ℝ) (ha : ua ≠ 0) :
    HasDerivAt (fun s => feb s ub) (feab ua ub) ua := by
  have h1 := dInv2 ua ha
  have h2 := ((((h1.sub_const ((ub ^ 2)⁻¹)).div_const 4).add_const 1).div_const 2).mul_const
    (-2 * (ub ^ 3)⁻¹)
  have key : (fun s => feb s ub) =
      fun s : ℝ => ((((s ^ 2)⁻¹ - (ub ^ 2)⁻¹) / 4 + 1) / 2) * (-2 * (ub ^ 3)⁻¹) := by
    funext s; simp only [feb, fxi]
  rw [key]
  exact h2.congr_deriv (by simp only [feab]; dfin)

/-- ∂feb/∂u_b = febb. -/
theorem d_feb_b (ua ub : ℝ) (hb : ub ≠ 0) :
    HasDerivAt (fun s => feb ua s) (febb ua ub) ub := by
  have h1 := dInv2 ub hb
  have h3' := dInv3 ub hb
  have h2 := ((((h1.const_sub ((ua ^ 2)⁻¹)).div_const 4).add_const 1).div_const 2)
  have h4 := h2.mul (h3'.const_mul (-2))
  have key : (fun s => feb ua s) =
      fun s : ℝ => ((((ua ^ 2)⁻¹ - (s ^ 2)⁻¹) / 4 + 1) / 2) * (-2 * (s ^ 3)⁻¹) := by
    funext s; simp only [feb, fxi]
  rw [key]
  exact h4.congr_deriv (by simp only [febb, fxi]; dfin)

end Max.Hypotheses.PolyMax.Scratch.Maxima.Convex.FieldDeriv
