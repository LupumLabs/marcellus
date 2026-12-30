import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentCalculus

/-! # Derivative data in the angular square construction

The t derivatives in the sign certificates are the actual first and second
derivatives of the two cubic divisors and four interpolation coefficients.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentCurves

open SegmentPoly SegmentCalculus

set_option autoImplicit false
noncomputable section

/-- Linear combination of two derivative triples. -/
def mix (n v : ℝ) (x y : Triple ℝ) : Triple ℝ :=
  ⟨n * x.val + v * y.val, n * x.d + v * y.d, n * x.e + v * y.e⟩

theorem smooth_mix {X Y : ℝ → Triple ℝ} (n v : ℝ) (a : Smooth X) (b : Smooth Y) :
    Smooth (fun t => mix n v (X t) (Y t)) :=
  ⟨fun t => ((a.val t).const_mul n).add ((b.val t).const_mul v),
    fun t => ((a.first t).const_mul n).add ((b.first t).const_mul v)⟩

theorem smooth_U (r : ℝ) : Smooth (U r) := by
  constructor
  · intro t
    have a := hasDerivAt_id' t
    have h := ((a.const_mul (2 * D r)).const_add (A r)).add
      ((a.fun_pow 2).const_mul (2 * D r))
    apply (h.add ((a.fun_pow 3).const_mul (B r))).congr_deriv
    norm_num [U]
    ring
  intro t
  have a := hasDerivAt_id' t
  apply (((a.const_mul (4 * D r)).const_add (2 * D r)).add
    ((a.fun_pow 2).const_mul (3 * B r))).congr_deriv
  norm_num [U]
  ring

theorem smooth_V (r : ℝ) : Smooth (V r) := by
  constructor
  · intro t
    have a := hasDerivAt_id' t
    have h := ((a.const_mul (J r)).const_add (C r)).add ((a.fun_pow 2).const_mul (B r))
    apply ((a.const_add 1).fun_mul h).congr_deriv
    norm_num [V]
    ring
  intro t
  have a := hasDerivAt_id' t
  apply (((a.const_mul (2 * (J r + B r))).const_add (C r + J r)).add
    ((a.fun_pow 2).const_mul (3 * B r))).congr_deriv
  norm_num [V]
  ring

theorem smooth_G (r : ℝ) : Smooth (G r) := by
  constructor
  · intro t
    have a := hasDerivAt_id' t
    have h := (a.fun_pow 3).add ((a.fun_pow 2).const_mul r)
    apply ((h.add (a.const_mul (r ^ 2))).add_const (r ^ 3)).congr_deriv
    norm_num [G]
    ring
  intro t
  have a := hasDerivAt_id' t
  apply ((((a.fun_pow 2).const_mul 3).add (a.const_mul (2*r))).add_const (r ^ 2)).congr_deriv
  norm_num [G]
  ring

theorem smooth_E (r : ℝ) : Smooth (E r) := by
  constructor
  · intro t
    have a := hasDerivAt_id' t
    have h := (a.add (a.fun_pow 2)).add (a.fun_pow 3)
    apply ((h.const_mul (1+r)).const_sub (r ^ 4 - r)).congr_deriv
    norm_num [E]
  intro t
  have a := hasDerivAt_id' t
  have h := ((a.const_mul 2).const_add 1).add ((a.fun_pow 2).const_mul 3)
  apply (h.const_mul (1+r)).neg.congr_deriv
  simp only [E, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem smooth_F (r : ℝ) : Smooth (F r) := by
  constructor
  · intro t
    apply ((((hasDerivAt_id' t).fun_pow 4).const_add (r ^ 4)).const_mul (1+r)).congr_deriv
    norm_num [F]
    ring
  intro t
  apply (((hasDerivAt_id' t).fun_pow 3).const_mul (4 * (1+r))).congr_deriv
  norm_num [F]
  ring

theorem smooth_L (r : ℝ) : Smooth (L r) :=
  ⟨fun t => (((smooth_G r).val t).const_mul (1+r)).const_sub (1+r^4),
    fun t => (((smooth_G r).first t).const_mul (1+r)).neg⟩

theorem smooth_M (r : ℝ) : Smooth (M r) := by
  constructor
  · intro t
    have a := ((hasDerivAt_id' t).const_add 1).const_mul (1+r)
    apply (a.fun_mul ((smooth_G r).val t)).neg.congr_deriv
    simp only [M]
    ring
  intro t
  have h := ((hasDerivAt_id' t).const_add 1).fun_mul ((smooth_G r).first t)
  apply ((((smooth_G r).val t).add h).const_mul (1+r)).neg.congr_deriv
  simp only [M]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentCurves
