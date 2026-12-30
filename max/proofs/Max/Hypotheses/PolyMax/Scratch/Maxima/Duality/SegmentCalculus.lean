import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentPoly
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-! # Fifth-power supports for a sum of rational squares

The slope of a function of t with respect to t⁵ is its derivative divided
by 5t⁴. A nonpositive derivative of this slope gives a supporting line at
every positive t, by Cauchy's mean value theorem.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentCalculus

open SegmentPoly Set

set_option autoImplicit false
noncomputable section

/-- The three entries are the function and its first and second derivatives. -/
structure Smooth (X : ℝ → Triple ℝ) : Prop where
  val : ∀ t : ℝ, HasDerivAt (fun z => (X z).val) (X t).d t
  first : ∀ t : ℝ, HasDerivAt (fun z => (X z).d) (X t).e t

/-- One square divided by a positive factor. -/
def square (p x : Triple ℝ) := x.val ^ 2 / p.val

/-- Slope in the fifth power of the variable. -/
def slope (t : ℝ) (p x : Triple ℝ) :=
  (2 * x.val * x.d * p.val - x.val ^ 2 * p.d) / (5 * t ^ 4 * p.val ^ 2)

variable {P X Q Y : ℝ → Triple ℝ} {t s : ℝ}

theorem square_deriv (hp : Smooth P) (hx : Smooth X) (ht : 0 < t) (nz : 0 < (P t).val) :
    HasDerivAt (fun z => square (P z) (X z)) (5 * t ^ 4 * slope t (P t) (X t)) t := by
  apply (((hx.val t).fun_pow 2).fun_div (hp.val t) nz.ne').congr_deriv
  unfold slope
  norm_num
  field_simp

theorem slope_deriv (hp : Smooth P) (hx : Smooth X) (ht : 0 < t) (nz : 0 < (P t).val) :
    HasDerivAt (fun z => slope z (P z) (X z))
      (-form t (P t) (X t) (X t) / (5 * t ^ 5 * (P t).val ^ 3)) t := by
  have a := (((hx.val t).const_mul 2).fun_mul (hx.first t)).fun_mul (hp.val t)
  have b := ((hx.val t).fun_pow 2).fun_mul (hp.first t)
  have c := (((hasDerivAt_id' t).fun_pow 4).const_mul 5).fun_mul ((hp.val t).fun_pow 2)
  apply ((a.sub b).fun_div c (show 5 * t ^ 4 * (P t).val ^ 2 ≠ 0 by positivity)).congr_deriv
  simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, form]
  field_simp
  ring

/-- A global supporting line in the fifth power at s. -/
def Support (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ m : ℝ, ∀ t > 0, f t ≤ f s + m * (t ^ 5 - s ^ 5)

private theorem secant {f g : ℝ → ℝ}
    (df : ∀ t > 0, HasDerivAt f (5 * t ^ 4 * g t) t) (hs : 0 < s) (h : s < t) :
    ∃ z ∈ Ioo s t, f t - f s = g z * (t ^ 5 - s ^ 5) := by
  have c : ContinuousOn f (Icc s t) :=
    fun z hz => (df z (hs.trans_le hz.1)).continuousAt.continuousWithinAt
  have d (z : ℝ) : HasDerivAt (fun w : ℝ => w ^ 5) (5 * z ^ 4) z := by
    simpa using (hasDerivAt_id' z).fun_pow 5
  obtain ⟨z,hz,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (fun z => 5 * z ^ 4 * g z)
    h c (fun z hz => df z (hs.trans hz.1)) (fun z => z ^ 5) (fun z => 5 * z ^ 4)
    (by fun_prop) (fun z _ => d z)
  have p := hs.trans hz.1
  refine ⟨z,hz,mul_right_cancel₀ (show 5 * z ^ 4 ≠ 0 by positivity) ?_⟩
  linear_combination -e

theorem tangent {f g k : ℝ → ℝ}
    (df : ∀ t > 0, HasDerivAt f (5 * t ^ 4 * g t) t)
    (dg : ∀ t > 0, HasDerivAt g (k t) t) (neg : ∀ t > 0, k t ≤ 0)
    (hs : 0 < s) : Support f s := by
  have anti : AntitoneOn g (Ioi 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => neg t (interior_subset ht))
  refine ⟨g s,?_⟩
  intro t ht
  rcases lt_trichotomy s t with h | h | h
  · obtain ⟨z,hz,e⟩ := secant df hs h
    have le := anti (show s ∈ Ioi 0 from hs) (show z ∈ Ioi 0 from hs.trans hz.1) hz.1.le
    have p := pow_lt_pow_left₀ h hs.le (by decide : 5 ≠ 0)
    linarith only [e,mul_le_mul_of_nonneg_right le (sub_nonneg.mpr p.le)]
  · rw [h,sub_self,mul_zero,add_zero]
  obtain ⟨z,hz,e⟩ := secant df ht h
  have le := anti (show z ∈ Ioi 0 from ht.trans hz.1) (show s ∈ Ioi 0 from hs) hz.2.le
  have p := pow_lt_pow_left₀ h ht.le (by decide : 5 ≠ 0)
  linarith only [e,mul_le_mul_of_nonneg_right le (sub_nonneg.mpr p.le)]

/-- The two terms are tested together. Neither is required to be concave alone. -/
theorem support (hp : Smooth P) (hx : Smooth X) (hq : Smooth Q) (hy : Smooth Y)
    (a : ∀ t > 0, 0 < (P t).val) (b : ∀ t > 0, 0 < (Q t).val)
    (curv : ∀ t > 0,
      0 ≤ form t (P t) (X t) (X t) * (Q t).val ^ 3 +
        form t (Q t) (Y t) (Y t) * (P t).val ^ 3)
    (hs : 0 < s) : Support (fun t => square (P t) (X t) + square (Q t) (Y t)) s := by
  apply tangent (g := fun t => slope t (P t) (X t) + slope t (Q t) (Y t))
    (k := fun t => -form t (P t) (X t) (X t) / (5 * t ^ 5 * (P t).val ^ 3) +
      -form t (Q t) (Y t) (Y t) / (5 * t ^ 5 * (Q t).val ^ 3)) _ _ _ hs
  · intro t ht
    rw [mul_add]
    exact (square_deriv hp hx ht (a t ht)).add (square_deriv hq hy ht (b t ht))
  · intro t ht
    exact (slope_deriv hp hx ht (a t ht)).add (slope_deriv hq hy ht (b t ht))
  intro t ht
  have u := a t ht
  have v := b t ht
  field_simp
  linarith only [curv t ht]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentCalculus
