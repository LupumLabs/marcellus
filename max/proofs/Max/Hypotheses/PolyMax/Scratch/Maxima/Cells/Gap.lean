import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Cone

/-! # Value comparisons from the quantitative certificate

Use the true tangent gap of the function with linear terms included. The comparison
between a nondegenerate maximum and a point with seminegative Hessian does not require
the second point to be critical. This is useful for varying the section.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Gap

open Chart TwoSided Cone

set_option autoImplicit false
noncomputable section

variable {κ : Type} [Fintype κ]

/-- Difference between the tangent function at z, evaluated at w, and the value at w. -/
def gap (f : Param → ℝ) (z w : Param) : ℝ :=
  f z + fderiv ℝ f z (w - z) - f w

/-- Negative semidefiniteness of the Hessian, with no first derivative condition. -/
def Semi (f : Param → ℝ) (z : Param) : Prop :=
  ∀ v, Local.hess f z v v ≤ 0

/-- The two kernel pairings, written as the sum over sources. -/
def lower (q a b c : κ → ℝ) (z w : Param) : ℝ :=
  ∑ i, q i * cert (a i) (b i) (c i) z.1 z.2 w.1 w.2

variable {z w : Param} {q a b c : κ → ℝ} {α β : ℝ}

theorem gap_eq (q : κ → ℝ) (α β : ℝ) (hz : Regular a b c z) (w : Param) :
    gap (value q a b c α β) z w =
      ∑ i, q i * (Wall.phi (a i) (b i) (c i) z.1 z.2
        + a i * (z.1⁻¹) ^ 3 * Wall.phi (a i) (b i) (c i) z.1 z.2 ^ 3 * (w.1 - z.1)
        + b i * (z.2⁻¹) ^ 3 * Wall.phi (a i) (b i) (c i) z.1 z.2 ^ 3 * (w.2 - z.2)
        - Wall.phi (a i) (b i) (c i) w.1 w.2) := by
  rw [gap, fderiv_value q α β hz]
  simp only [value, Cone.slope, atomSlope, Prod.fst_sub, Prod.snd_sub, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem quantitative (hq : ∀ i, 0 ≤ q i) (α β : ℝ) (hz : Regular a b c z)
    (hw : Regular a b c w) :
    lower q a b c z w ≤ gap (value q a b c α β) z w := by
  rw [gap_eq q α β hz]
  exact three_atom_quantitative q a b c hq hz.1 hz.2.1 hw.1 hw.2.1 hz.2.2 hw.2.2

theorem basic (hq : ∀ i, 0 ≤ q i) (hz : Regular a b c z) (hw : Regular a b c w)
    (sz : Semi (value q a b c α β) z) (sw : Semi (value q a b c α β) w) :
    0 ≤ gap (value q a b c α β) z w := by
  rw [gap_eq q α β hz]
  apply three_atom_certificate q a b c hq hz.1 hz.2.1 hw.1 hw.2.1 hz.2.2 hw.2.2
  · intro x y
    have hv := sz (x, y)
    rwa [hess_value q α β hz] at hv
  · intro x y
    have hv := sw (x, y)
    rwa [hess_value q α β hw] at hv

theorem at_max (hq : ∀ i, 0 ≤ q i) (hz : Regular a b c z) (hw : Regular a b c w)
    (mx : IsLocalMax (value q a b c α β) z) (sw : Semi (value q a b c α β) w) :
    value q a b c α β w ≤ value q a b c α β z := by
  have h := basic hq hz hw (Local.hess_nonpos (smooth q α β hz) mx) sw
  rwa [gap, mx.fderiv_eq_zero, zero_apply, add_zero, sub_nonneg] at h

/-- Strict domination on the entire seminegative region, even across components. -/
theorem strict (hq : ∀ i, 0 ≤ q i) (hz : Regular a b c z) (hw : Regular a b c w)
    (mx : Local.NondegenerateLocalMax (value q a b c α β) z)
    (sw : Semi (value q a b c α β) w) (ne : z ≠ w) :
    value q a b c α β w < value q a b c α β z := by
  suffices h : 0 < gap (value q a b c α β) z w by
    rwa [gap, mx.1.fderiv_eq_zero, zero_apply, add_zero, sub_pos] at h
  rw [gap_eq q α β hz]
  apply strict_certificate κ q a b c hq z.1 z.2 w.1 w.2 hz.1 hz.2.1 hw.1 hw.2.1
    ne hz.2.2 hw.2.2
  · intro x y hxy
    have hv := Local.hess_neg (smooth q α β hz) mx (x, y) hxy
    rwa [hess_value q α β hz] at hv
  · intro x y
    have hv := sw (x, y)
    rwa [hess_value q α β hw] at hv

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Gap
