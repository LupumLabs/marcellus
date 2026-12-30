import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanPoly
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentCurves

/-! # Differentiating the coupled rational cost

The numerator and denominator are built from products and sums of
derivative triples. The slope in the fifth power is antitone when the
curvature numerator is nonnegative.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanCalculus

open SegmentPoly SegmentCalculus SegmentCurves SpanPoly

set_option autoImplicit false
noncomputable section

variable {P R : ℝ → Triple ℝ} {s t : ℝ}

theorem sum_rule (a : Smooth P) (b : Smooth R) :
    Smooth (fun t => plus (P t) (R t)) :=
  ⟨fun t => (a.val t).add (b.val t),fun t => (a.first t).add (b.first t)⟩

theorem const_rule (k : ℝ) (a : Smooth P) : Smooth (fun t => scale k (P t)) :=
  ⟨fun t => (a.val t).const_mul k,fun t => (a.first t).const_mul k⟩

theorem product_rule (a : Smooth P) (b : Smooth R) :
    Smooth (fun t => prod (P t) (R t)) := by
  constructor
  · exact fun t => (a.val t).fun_mul (b.val t)
  intro t
  apply (((a.first t).fun_mul (b.val t)).add
    ((a.val t).fun_mul (b.first t))).congr_deriv
  simp only [prod]
  ring

theorem smooth_X (r : ℝ) : Smooth (X r) := const_rule _ (smooth_U r)

theorem smooth_Y (r : ℝ) : Smooth (Y r) := const_rule _ (smooth_V r)

theorem smooth_Z (r : ℝ) : Smooth (Z r) := by
  apply const_rule
  constructor
  · intro t
    have a := hasDerivAt_id' t
    have b := ((a.fun_pow 2).add (a.const_mul r)).add_const (r ^ 2)
    apply ((a.const_add 1).fun_mul b).congr_deriv
    norm_num
    ring
  intro t
  have a := hasDerivAt_id' t
  have b := ((a.fun_pow 2).const_mul 3).add (a.const_mul (2 * (1 + r)))
  apply ((b.add_const r).add_const (r ^ 2)).congr_deriv
  norm_num
  ring

theorem smooth_Q (r : ℝ) : Smooth (Q r) :=
  sum_rule (product_rule (smooth_X r) (smooth_Y r))
    (const_rule _ (product_rule (smooth_Z r) (smooth_Z r)))

theorem smooth_N (r : ℝ) (a : Smooth P) (b : Smooth R) :
    Smooth (fun t => N r t (P t) (R t) (P t) (R t)) :=
  sum_rule (sum_rule (product_rule (smooth_Y r) (product_rule a a))
    (product_rule (smooth_X r) (product_rule b b)))
    (product_rule (smooth_Z r) (sum_rule (product_rule a b) (product_rule b a)))

/-- Slope of the quotient R/P in the fifth power of t. -/
def slope (t : ℝ) (p x : Triple ℝ) :=
  (x.d * p.val - x.val * p.d) / (5 * t ^ 4 * p.val ^ 2)

theorem quotient_deriv (a : Smooth P) (b : Smooth R) (ht : 0 < t) (nz : 0 < (P t).val) :
    HasDerivAt (fun z => (R z).val / (P z).val) (5 * t ^ 4 * slope t (P t) (R t)) t := by
  apply ((b.val t).fun_div (a.val t) nz.ne').congr_deriv
  unfold slope
  field_simp

theorem slope_deriv (a : Smooth P) (b : Smooth R) (ht : 0 < t) (nz : 0 < (P t).val) :
    HasDerivAt (fun z => slope z (P z) (R z))
      (-curv t (P t) (R t) / (5 * t ^ 5 * (P t).val ^ 3)) t := by
  have u := (b.first t).fun_mul (a.val t)
  have v := (b.val t).fun_mul (a.first t)
  have c := (((hasDerivAt_id' t).fun_pow 4).const_mul 5).fun_mul ((a.val t).fun_pow 2)
  apply ((u.sub v).fun_div c (show 5 * t ^ 4 * (P t).val ^ 2 ≠ 0 by positivity)).congr_deriv
  simp only [Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,curv]
  field_simp
  ring

theorem support (a : Smooth P) (b : Smooth R) (p : ∀ t > 0, 0 < (P t).val)
    (q : ∀ t > 0, 0 ≤ curv t (P t) (R t)) (hs : 0 < s) :
    Support (fun t => (R t).val / (P t).val) s := by
  apply tangent (g := fun t => slope t (P t) (R t))
    (k := fun t => -curv t (P t) (R t) / (5 * t ^ 5 * (P t).val ^ 3)) _ _ _ hs
  · exact fun t ht => quotient_deriv a b ht (p t ht)
  · exact fun t ht => slope_deriv a b ht (p t ht)
  intro t ht
  have := p t ht
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (q t ht)) (by positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanCalculus
