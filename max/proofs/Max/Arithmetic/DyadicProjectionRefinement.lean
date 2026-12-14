import Max.Arithmetic.DyadicProjection
import Max.Arithmetic.DyadicResidueRefinement

/-! From one accepted Rust projection to every integral six-column minor. -/

namespace Max.Arithmetic.DyadicProjectionRefinement

open Aeneas Aeneas.Std Result WP MaxArithClosureSource DyadicResidueRefinement

set_option autoImplicit false

/-- The verified object binds the same bases, depth and projection as the input.
The columns are arbitrary and need not have been available to the verifier. -/
theorem verify_dyadic_projection_sound {p : dyadic.DyadicProjection}
    {out : dyadic.VerifiedDyadicProjection}
    (h : dyadic.verify_dyadic_projection p = ok (CertVerdict.Accept out)) :
    out.projection = p ∧ 0 < p.s.val ∧ p.s.val ≤ 43 ∧
    ∃ depth, out.determinant_depth = ok depth ∧ depth.val = 5 * p.s.val ∧
      ∀ i j z, (2 : ℤ) ^ depth.val ∣
        DyadicProjection.grid p.a.val p.b.val p.c.val p.r.val p.k.val i j z := by
  rw [verify_spec] at h
  split_ifs at h with hz hover hv <;> cases h
  obtain ⟨d, hd, hdv⟩ := spec_imp_exists (U32.mul_spec (x := 5#u32) (y := p.s)
    (by simp [U32.max, U32.numBits]; omega))
  change d.val = 5 * p.s.val at hdv
  refine ⟨rfl, by omega, by omega, d, hd, hdv, ?_⟩
  rw [hdv]
  exact DyadicProjection.grid_dvd (by omega) hv.1 hv.2.1 hv.2.2

end Max.Arithmetic.DyadicProjectionRefinement
