import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinJet

/-! # Scalar calculation at a turn with reversal time held fixed

At a point on the graph only the time derivative survives. At a turn
the second derivative of the prefactor also drops out. The calculation
uses the same fixed time at neighboring points.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinProduct

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {D T f : ℝ → ℝ} {v : ℝ}

theorem first (a : f =ᶠ[𝓝 v] fun x => D x * (T v - T x))
    (d : ContDiffAt ℝ 2 D v) (t : ContDiffAt ℝ 2 T v) :
    deriv f v = -(D v * deriv T v) := by
  have u := (d.differentiableAt (by norm_num)).hasDerivAt
  have b := (t.differentiableAt (by norm_num)).hasDerivAt
  rw [((u.fun_mul (b.const_sub (T v))).congr_of_eventuallyEq a).deriv]
  ring

theorem second (a : f =ᶠ[𝓝 v] fun x => D x * (T v - T x))
    (d : ContDiffAt ℝ 2 D v) (t : ContDiffAt ℝ 2 T v) (flat : deriv T v = 0) :
    deriv (deriv f) v = -(D v * deriv (deriv T) v) := by
  have u := (d.differentiableAt (by norm_num)).hasDerivAt
  have b := (t.differentiableAt (by norm_num)).hasDerivAt
  have du := ((d.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have db := ((t.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have e := (du.fun_mul (b.const_sub (T v))).fun_add (u.fun_mul db.neg)
  have h : deriv f =ᶠ[𝓝 v] fun x => deriv D x * (T v-T x) + D x * -deriv T x := by
    filter_upwards [a.eventuallyEq_nhds,d.eventually (by norm_num),t.eventually (by norm_num)]
      with x hx dx tx
    have l := (dx.differentiableAt (by norm_num)).hasDerivAt
    have r := (tx.differentiableAt (by norm_num)).hasDerivAt
    exact ((l.fun_mul (r.const_sub (T v))).congr_of_eventuallyEq hx).deriv
  rw [(e.congr_of_eventuallyEq h).deriv]
  simp [flat]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinProduct
