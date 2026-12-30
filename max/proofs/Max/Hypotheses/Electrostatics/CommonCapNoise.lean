import Max.Hypotheses.Electrostatics.CommonCap

/-! # Exact common tolerance for the first two zonal rows -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.CommonCap

open Lean.Grind Std
open Lean.Grind.OrderedRing

set_option autoImplicit false

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
  {r b ε : R}

/-- Both Legendre rows use P_d(1) = 1. The stored second row is twice P₂. -/
structure Approximate (r b ε : R) (l : List (Atom R)) : Prop extends Supported r b l where
  linear : -ε ≤ moment first l ∧ moment first l ≤ ε
  quadratic : -(2*ε) ≤ moment second l ∧ moment second l ≤ 2*ε

/-- On the excluded side, both residuals can attain the same negative
value. Moving mass to intermediate radii cannot beat this threshold. -/
theorem tolerance_iff (hr : 0 < r) (hu : r ≤ 1) (hb : 0 ≤ b) (hg : 0 ≤ gap r b) :
    (∃ l, Approximate r b ε l) ↔ r*gap r b ≤ (4*(1+r*b)+r*gap r b)*ε := by
  have rb := mul_nonneg (show 0 ≤ r by grind) hb
  have t := mul_nonneg (show 0 ≤ r by grind) hg
  constructor
  · rintro ⟨l, h⟩
    have lower := residual_bound hr hb hg h.weights (fun a ha hw => by
      obtain ⟨hs, lo, hi⟩ := h.support a ha hw
      exact ⟨by grind, by grind, lo, hi⟩)
    rw [h.mass] at lower
    have := mul_le_mul_of_nonneg_left h.linear.1
      (show 0 ≤ 2*(1+r*b)+r*gap r b by grind)
    have := mul_le_mul_of_nonneg_left h.quadratic.1 (show 0 ≤ 1+r*b by grind)
    grind
  · intro budget
    let q := 4*r*b+r*gap r b
    let z := 4+q
    have hq : 0 ≤ q := by unfold q; grind
    have hz : 0 < z := by unfold z; grind
    have inv := Field.IsOrdered.inv_pos_iff.mpr hz
    have norm := Field.mul_inv_cancel (show z ≠ 0 by grind)
    have loss : 0 ≤ r*gap r b*z⁻¹ := mul_nonneg t (by grind)
    have fits : r*gap r b*z⁻¹ ≤ ε := by
      have := mul_le_mul_of_nonneg_right budget (show 0 ≤ z⁻¹ by grind)
      have scale : (4*(1+r*b)+r*gap r b)*z⁻¹ = 1 := by
        change (4+(4*r*b+r*gap r b))*z⁻¹ = 1 at norm
        grind
      have := congrArg (ε * ·) scale
      grind
    refine ⟨[⟨q*z⁻¹, 1, -1⟩, ⟨4*z⁻¹, r, b⟩], ?_⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · have := mul_nonneg hq (show 0 ≤ z⁻¹ by grind)
      simp only [List.mem_cons, List.not_mem_nil]
      grind
    · simp only [List.mem_cons, List.not_mem_nil]
      grind
    · change (4+q)*z⁻¹ = 1 at norm
      simp only [moment]
      grind
    · simp only [moment, first, q]
      grind
    · simp only [moment, second, q]
      unfold gap at *
      grind

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.CommonCap
