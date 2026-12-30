import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-! # A uniformly usable plane for a harmonic quartic

An aligned unit peak leaves three tangent lines on which the odd
coefficients vanish. On each resulting plane write the restriction as
y⁴ + 6 C y² z² + E z⁴. Trace forces the totals of C and E to be
−3/2 and 9/8. The elementary peak tests at (0,1) and (1,1) suffice
to keep both E and E−9C² away from zero on at least one plane.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticChoice

set_option autoImplicit false

/-- Minimal coefficient bounds inherited from a unit peak. -/
structure Bounds (c e : ℝ) : Prop where
  axial : |e| ≤ 1
  diagonal : |1 + 6*c + e| ≤ 4

theorem Bounds.first {c e : ℝ} (h : Bounds c e) : |c| ≤ 1 := by
  obtain ⟨a,b⟩ := abs_le.mp h.axial
  obtain ⟨d,f⟩ := abs_le.mp h.diagonal
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The two denominators needed to eliminate all fifth powers. -/
structure Good (c e : ℝ) : Prop where
  bounds : Bounds c e
  left : 1/16 ≤ |e|
  right : 1/16 ≤ |e - 9*c^2|

private theorem pay {c e : ℝ} (h : Bounds c e) (bad : ¬ Good c e)
    (large : 1/16 ≤ |e|) : -(1/6) ≤ c + 2*e/9 := by
  have small : |e - 9*c^2| < 1/16 := lt_of_not_ge fun big => bad ⟨h,large,big⟩
  linarith only [(abs_lt.mp small).1,sq_nonneg (c+1/4)]

private theorem discount {c e : ℝ} (h : Bounds c e) (small : |e| < 1/16) :
    -(7/8) ≤ c + 2*e/9 := by
  linarith only [(abs_le.mp h.diagonal).1,(abs_lt.mp small).1]

theorem choose {a b c d e f : ℝ} (x : Bounds a d) (y : Bounds b e) (z : Bounds c f)
    (mid : a + b + c = -(3/2)) (tip : d + e + f = 9/8) :
    Good a d ∨ Good b e ∨ Good c f := by
  by_contra bad
  have hx := pay x (fun h => bad (.inl h))
  have hy := pay y (fun h => bad (.inr (.inl h)))
  have hz := pay z (fun h => bad (.inr (.inr h)))
  have ld : d ≤ 1 := (abs_le.mp x.axial).2
  have le : e ≤ 1 := (abs_le.mp y.axial).2
  have lf : f ≤ 1 := (abs_le.mp z.axial).2
  rcases lt_or_ge |d| (1/16) with sd|bd
  · have up := (abs_lt.mp sd).2
    have be : 1/16 ≤ |e| := le_trans (by linarith only [tip,up,lf]) (le_abs_self _)
    have bf : 1/16 ≤ |f| := le_trans (by linarith only [tip,up,le]) (le_abs_self _)
    linarith only [discount x sd,hy be,hz bf,mid,tip]
  rcases lt_or_ge |e| (1/16) with se|be
  · have up := (abs_lt.mp se).2
    have bf : 1/16 ≤ |f| := le_trans (by linarith only [tip,up,ld]) (le_abs_self _)
    linarith only [hx bd,discount y se,hz bf,mid,tip]
  rcases lt_or_ge |f| (1/16) with sf|bf
  · linarith only [hx bd,hy be,discount z sf,mid,tip]
  linarith only [hx bd,hy be,hz bf,mid,tip]

end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchQuarticChoice
