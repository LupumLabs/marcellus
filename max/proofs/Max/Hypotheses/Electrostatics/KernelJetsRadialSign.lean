import Max.Hypotheses.Electrostatics.KernelJetsRadialRule

/-! # A finite sign test for the five contacts

On the outer meridian, two double roots fix the quartic up to scale.
Off the meridian use a quadratic in the longitude deficit. On the inner
belt compare each value with the edge at the same horizontal harmonic,
extending the edge quadratic beyond its physical interval.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.OcticProfile

open JetControl Cubic
set_option autoImplicit false
noncomputable section

/-- Power coefficients in squared height. -/
structure HeightQuartic where
  b₀ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  b₃ : ℝ
  b₄ : ℝ

namespace HeightQuartic

def eval (p : HeightQuartic) (t : ℝ) : ℝ := p.b₀ + p.b₁*t + p.b₂*t^2 + p.b₃*t^3 + p.b₄*t^4

def slope (p : HeightQuartic) (t : ℝ) : ℝ := p.b₁ + 2*p.b₂*t + 3*p.b₃*t^2 + 4*p.b₄*t^3

theorem factor {p : HeightQuartic} {x y : ℝ} (xy : x < y)
    (hx : p.eval x = 0) (dx : p.slope x = 0) (hy : p.eval y = 0) (dy : p.slope y = 0)
    (t : ℝ) : p.eval t = p.b₄ * (x-t)^2 * (y-t)^2 := by
  let A := p.b₂ + (2*x+y)*p.b₃ + (3*x^2+2*x*y+y^2)*p.b₄
  let B := p.b₃ + 2*(x+y)*p.b₄
  have h (z : ℝ) : p.eval z =
      p.b₄ * (x-z)^2 * (y-z)^2 + (z-x)^2 * (A + B*(z-y)) := by
    unfold eval slope at *
    unfold A B
    linear_combination hx + (z-x)*dx
  have ne := (sq_pos_of_ne_zero (sub_ne_zero.mpr xy.ne')).ne'
  have hA : A = 0 := by
    rw [h] at hy
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, add_zero] at hy
    exact (mul_eq_zero.mp hy).resolve_left ne
  have hB : B = 0 := by
    apply (mul_eq_zero.mp (show (y-x)^2 * B = 0 from ?_)).resolve_left ne
    unfold A B at *
    unfold slope at dx dy
    linear_combination dy - dx - 2*(y-x)*hA
  rw [h, hA, hB]
  ring

end HeightQuartic

/-- Meridian at unit radius. -/
def axisHeight (c : OcticProfile) : HeightQuartic :=
  ⟨c.value 1 0 1,
   3/2*c.z₂ - 30/8*c.z₄ - 2*c.horizontal + 105/16*c.z₆ + 13*c.sixFour -
      1260/128*c.z₈ - 28*c.eightFour - 4*c.eightEight,
   35/8*c.z₄ + c.horizontal - 315/16*c.z₆ - 23*c.sixFour + 6930/128*c.z₈ + 118*c.eightFour +
      6*c.eightEight,
   231/16*c.z₆ + 11*c.sixFour - 12012/128*c.z₈ - 156*c.eightFour - 4*c.eightEight,
   6435/128*c.z₈ + 65*c.eightFour + c.eightEight⟩

theorem axisHeight_eval (c : OcticProfile) (t : ℝ) :
    c.axisHeight.eval t = c.value 1 t ((1-t)^2) := by
  unfold HeightQuartic.eval axisHeight value P₂ symFour symSix symEight P₈
  ring

/-- Angular derivative in R, including the shell multipliers. -/
def angular (c : OcticProfile) (q t a : ℝ) : ℝ :=
  q^2*c.horizontal + q^3*c.sixFour*(11*t-1) +
    q^4*(c.eightFour*(65*t^2-26*t+1) + 4*c.eightEight*a)

theorem angular_expansion (c : OcticProfile) (q t a b : ℝ) :
    c.value q t a = c.value q t b + c.angular q t b * (a-b) +
      2*q^4*c.eightEight*(a-b)^2 := by
  unfold value angular symFour symSix symEight
  ring

/-- Angular derivative at the meridian. -/
def H (c : OcticProfile) (t : ℝ) := c.angular 1 t ((1-t)^2)

/-- Algebraic conditions on the outer profile. -/
structure OuterSign (c : OcticProfile) (s x y u : ℝ) : Prop where
  pos : 0 < x
  order : x < y
  belt : x < s
  lead : 0 < c.axisHeight.b₄
  convex : 0 < c.eightEight
  left : c.value 1 x ((1-x)^2) = 0
  leftSlope : c.axisHeight.slope x = 0
  right : c.value 1 y ((1-y)^2) = 0
  rightSlope : c.axisHeight.slope y = 0
  equator : c.value 1 0 u = 0
  stationary : c.angular 1 0 u = 0
  curvature : 0 ≤ 65*c.eightFour + 4*c.eightEight
  hx : c.H x < 0
  hs : c.H s < 0
  initial : 0 < -(x+y)*c.H 0 - x*y*(11*c.sixFour - 26*c.eightFour - 8*c.eightEight)

variable {c : OcticProfile} {q s x y u v t a : ℝ}

namespace OuterSign

theorem meridian (h : c.OuterSign s x y u) (t : ℝ) :
    c.value 1 t ((1-t)^2) = c.axisHeight.b₄ * (x-t)^2 * (y-t)^2 := by
  rw [← axisHeight_eval]
  exact HeightQuartic.factor h.order (by rw [axisHeight_eval, h.left]) h.leftSlope
    (by rw [axisHeight_eval, h.right]) h.rightSlope t

theorem equatorial (h : c.OuterSign s x y u) (a : ℝ) :
    c.value 1 0 a = 2*c.eightEight*(a-u)^2 := by
  rw [angular_expansion c 1 0 a u, h.equator, h.stationary]
  ring

private theorem negative (h : c.OuterSign s x y u) (lo : x ≤ t) (hi : t ≤ s) :
    c.H t < 0 := by
  have ident : (s-x)*c.H t = (s-t)*c.H x + (t-x)*c.H s -
      (s-x)*(s-t)*(t-x)*(65*c.eightFour+4*c.eightEight) := by
    unfold H angular
    ring
  rcases hi.eq_or_lt with rfl | lt
  · exact h.hs
  apply neg_of_mul_neg_right _ (sub_nonneg.mpr h.belt.le)
  rw [ident]
  have := h.curvature
  have := sub_nonneg.mpr lo
  have := sub_pos.mpr lt
  have := sub_pos.mpr h.belt
  exact sub_neg.mpr (lt_of_lt_of_le (add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg (by positivity) h.hx)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.hs.le)) (by positivity))

/-- After removing t the comparison is affine. Its two endpoint signs suffice. -/
private theorem majorant (h : c.OuterSign s x y u) (lo : 0 < t) (hi : t < x) :
    0 < c.H 0*(x-t)*(y-t) - x*y*c.H t := by
  let m := -(x+y)*c.H 0 - x*y*(11*c.sixFour-26*c.eightFour-8*c.eightEight)
  have ident : x*(c.H 0*(x-t)*(y-t) - x*y*c.H t) =
      t*((x-t)*m + t*y*(-c.H x)) := by
    unfold m H angular
    ring
  apply pos_of_mul_pos_right _ h.pos.le
  rw [ident]
  have hm : 0 < m := h.initial
  have := h.pos.trans h.order
  have := neg_pos.mpr h.hx
  have := sub_pos.mpr hi
  positivity

private theorem strict (h : c.OuterSign s x y u)
    (lo : 0 < t) (hi : t ≤ s) (ha : a < (1-t)^2) : 0 < c.value 1 t a := by
  let d := (1-t)^2-a
  have hd : 0 < d := sub_pos.mpr ha
  have he := h.convex
  have formula : c.value 1 t a = c.axisHeight.b₄ * (x-t)^2 * (y-t)^2 -
      c.H t * d + 2*c.eightEight*d^2 := by
    rw [angular_expansion c 1 t a ((1-t)^2), h.meridian]
    unfold H d
    ring
  rw [formula]
  rcases lt_or_ge t x with hx | hx
  · have atZero : c.axisHeight.b₄ * (x*y)^2 = 2*c.eightEight*(1-u)^2 := by
      have e := h.meridian 0
      rw [h.equatorial] at e
      simpa [mul_pow, mul_assoc] using e.symm
    have slope : c.H 0 = 4*c.eightEight*(1-u) := by
      have e := h.stationary
      unfold H angular at *
      linear_combination e
    have hxy := mul_pos h.pos (h.pos.trans h.order)
    have bound := h.majorant lo hx
    apply pos_of_mul_pos_right _ (sq_nonneg (x*y))
    calc
      _ = 2*c.eightEight*((1-u)*(x-t)*(y-t) - x*y*d)^2 +
          x*y*d*(c.H 0*(x-t)*(y-t) - x*y*c.H t) := by
        rw [slope]
        linear_combination (x-t)^2*(y-t)^2*atZero
      _ > 0 := add_pos_of_nonneg_of_pos (by positivity) (mul_pos (mul_pos hxy hd) bound)
  · have := h.lead
    have neg := mul_neg_of_neg_of_pos (h.negative hx hi) hd
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (neg.le.trans (by positivity))) (by positivity)

theorem outer (h : c.OuterSign s x y u) (ht : 0 ≤ t) (ha : a ≤ (1-t)^2)
    (site : a = (1-t)^2 ∨ t ≤ s) :
    0 ≤ c.value 1 t a ∧
      (c.value 1 t a = 0 → (t = x ∨ t = y) ∧ a = (1-t)^2 ∨ t = 0 ∧ a = u) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [h.meridian]
    have hk := h.lead
    refine ⟨by positivity, fun hz => Or.inl ⟨?_, rfl⟩⟩
    simp only [mul_eq_zero, hk.ne', false_or, sq_eq_zero_iff, sub_eq_zero] at hz
    exact hz.imp Eq.symm Eq.symm
  rcases ht.eq_or_lt with h0 | ht
  · subst t
    rw [h.equatorial]
    have he := h.convex
    refine ⟨by positivity, fun hz => Or.inr ⟨rfl, ?_⟩⟩
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hz).resolve_left (by positivity)))
  have pos := h.strict ht (site.resolve_left ha.ne) ha
  exact ⟨pos.le, fun hz => (pos.ne' hz).elim⟩

end OuterSign

/-- Squared-height polynomial at fixed R, including the inner radial factors. -/
def fixedHeight (c : OcticProfile) (q a : ℝ) : HeightQuartic :=
  ⟨c.value q 0 a,
   q*(3/2*c.z₂) - q^2*(30/8*c.z₄) + q^3*(105/16*c.z₆ + 11*c.sixFour*a) +
     q^4*(-1260/128*c.z₈ - 26*c.eightFour*a + 4*c.eightEight),
   q^2*(35/8*c.z₄) - q^3*(315/16*c.z₆) +
     q^4*(6930/128*c.z₈ + 65*c.eightFour*a - 6*c.eightEight),
   q^3*(231/16*c.z₆) + q^4*(-12012/128*c.z₈ + 4*c.eightEight),
   q^4*(6435/128*c.z₈ - c.eightEight)⟩

theorem fixedHeight_eval (c : OcticProfile) (q a t : ℝ) :
    (c.fixedHeight q a).eval t = c.value q t a := by
  unfold HeightQuartic.eval fixedHeight value P₂ symFour symSix symEight P₈
  ring

namespace HeightQuartic

/-- Partial sums at s of the coefficients obtained by synthetic division
of p(t) - p(s) by s - t. -/
def EdgeTest (p : HeightQuartic) (s : ℝ) : Prop :=
  let D := -p.b₄
  let C := s*D - p.b₃
  let B := s*C - p.b₂
  let A := s*B - p.b₁
  0 < A ∧ 0 < A+s*B ∧ 0 < A+s*B+s^2*C ∧ 0 < A+s*B+s^2*C+s^3*D

theorem EdgeTest.above {p : HeightQuartic} (h : p.EdgeTest s) (lo : 0 ≤ t) (hi : t < s) :
    p.eval s < p.eval t := by
  let D := -p.b₄
  let C := s*D - p.b₃
  let B := s*C - p.b₂
  let A := s*B - p.b₁
  have sums : 0 < A ∧ 0 < A+s*B ∧ 0 < A+s*B+s^2*C ∧ 0 < A+s*B+s^2*C+s^3*D := h
  obtain ⟨h₀, h₁, h₂, h₃⟩ := sums
  have hs := lo.trans_lt hi
  have gap := sub_pos.mpr hi
  apply sub_pos.mp
  rw [show p.eval t - p.eval s = (s-t)*(A+t*B+t^2*C+t^3*D) by
    unfold eval A B C D
    ring]
  apply mul_pos gap
  apply pos_of_mul_pos_right _ (pow_nonneg hs.le 3)
  calc
    _ = s^2*(s-t)*A + s*t*(s-t)*(A+s*B) + t^2*(s-t)*(A+s*B+s^2*C) +
        t^3*(A+s*B+s^2*C+s^3*D) := by ring
    _ > 0 := by positivity

end HeightQuartic

/-- The inner quadratic vanishes at its vertex on the edge. For smaller
heights the difference from the edge is affine in R. -/
structure InnerSign (c : OcticProfile) (q s v : ℝ) : Prop where
  radius : 0 < q
  pole : c.value q 1 0 = 0
  edge : c.value q s v = 0
  stationary : c.angular q s v = 0
  minus : (c.fixedHeight q (-1)).EdgeTest s
  plus : (c.fixedHeight q 1).EdgeTest s

namespace InnerSign

theorem edge_value (h : c.InnerSign q s v) (a : ℝ) :
    c.value q s a = 2*q^4*c.eightEight*(a-v)^2 := by
  rw [angular_expansion c q s a v, h.edge, h.stationary]
  ring

theorem above (h : c.InnerSign q s v) (lo : 0 ≤ t) (hi : t < s)
    (ha : -1 ≤ a) (hb : a ≤ 1) : c.value q s a < c.value q t a := by
  have hm := h.minus.above lo hi
  have hp := h.plus.above lo hi
  simp only [fixedHeight_eval] at hm hp
  rcases hb.eq_or_lt with rfl | hb
  · exact hp
  have formula : 2*(c.value q t a - c.value q s a) =
      (1-a)*(c.value q t (-1) - c.value q s (-1)) +
      (1+a)*(c.value q t 1 - c.value q s 1) := by
    unfold value symFour symSix symEight
    ring
  have p := mul_pos (sub_pos.mpr hb) (sub_pos.mpr hm)
  have n := mul_nonneg (show 0 ≤ 1+a by linarith only [ha]) (sub_nonneg.mpr hp.le)
  linarith only [formula, p, n]

theorem inner (h : c.InnerSign q s v) (he : 0 < c.eightEight)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (lo : -(1-t)^2 ≤ a) (hi : a ≤ (1-t)^2)
    (site : t = 1 ∨ t ≤ s) :
    0 ≤ c.value q t a ∧ (c.value q t a = 0 → t = 1 ∧ a = 0 ∨ t = s ∧ a = v) := by
  rcases site with rfl | hs
  · norm_num at lo hi
    rw [le_antisymm hi lo, h.pole]
    exact ⟨le_rfl, fun _ => Or.inl ⟨rfl, rfl⟩⟩
  have hq := h.radius
  rcases hs.eq_or_lt with rfl | hs
  · rw [h.edge_value]
    refine ⟨by positivity, fun hz => Or.inr ⟨rfl, ?_⟩⟩
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hz).resolve_left (by positivity)))
  have bound : (1-t)^2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ht') (by linarith only [ht])
  have pos : 0 < c.value q t a := by
    apply lt_of_le_of_lt _ (h.above ht hs ((neg_le_neg bound).trans lo) (hi.trans bound))
    rw [h.edge_value]
    positivity
  exact ⟨pos.le, fun hz => (pos.ne' hz).elim⟩

end InnerSign

/-- The two finite sign tests exclude all sites outside the five contacts. -/
theorem contacts_of_sign (outer : c.OuterSign s x y u) (inner : c.InnerSign q s v) :
    c.Contacts q s x y u v := by
  intro t a ht ht' lo hi
  exact ⟨outer.outer ht hi, inner.inner outer.convex ht ht' lo hi⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.OcticProfile
