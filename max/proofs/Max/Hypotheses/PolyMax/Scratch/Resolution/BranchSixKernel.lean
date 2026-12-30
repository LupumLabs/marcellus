import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcCount

/-! # A signed second difference of three positive radii

The source radii squared are 1+t, 1−t and 1. At axial observation
height z the common reference denominator is sqrt(1+z²). Factoring
the scalar field exactly at order two keeps every square root real
and positive throughout the interval |t|<1.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixKernel

open Filter Topology

set_option autoImplicit false
noncomputable section

def r (z t : ℝ) := Real.sqrt (1+z^2+t)

def K (z t : ℝ) := 1 / r z t ^ 3

def slope (z : ℝ) := 3 / (2*r z 0^5)

def rest (z t : ℝ) :=
  let x := r z 0
  let y := r z t
  (3*y^3+6*x*y^2+4*x^2*y+2*x^3) / (2*x^5*y^3*(x+y)^2)

def value (A B z t : ℝ) :=
  (1+A*t)*K z t + (1-A*t)*K z (-t) + (-2+B*t^2)*K z 0

def lead (A B z t : ℝ) :=
  (1+A*t)*rest z t + (1-A*t)*rest z (-t) - 2*A*slope z + B*K z 0

theorem positive {t : ℝ} (z : ℝ) (h : -1<t) : 0 < r z t :=
  Real.sqrt_pos.mpr (by linarith [sq_nonneg z])

theorem square {t : ℝ} (z : ℝ) (h : -1<t) : r z t^2 = 1+z^2+t :=
  Real.sq_sqrt (by linarith [sq_nonneg z])

private theorem algebra {x y : ℝ} (xp : 0<x) (yp : 0<y) :
    1 / y^3 = 1 / x^3 - 3/(2*x^5) * (y^2-x^2) + (y^2-x^2)^2 *
      ((3*y^3+6*x*y^2+4*x^2*y+2*x^3) / (2*x^5*y^3*(x+y)^2)) := by
  have pos : 0 < x+y := by positivity
  field_simp
  ring

theorem expand {t : ℝ} (z : ℝ) (h : -1<t) :
    K z t = K z 0 - slope z*t + t^2*rest z t := by
  have hw := algebra (positive z (by norm_num : (-1:ℝ)<0)) (positive z h)
  rw [show r z t^2 - r z 0^2 = t by rw [square z h,square z (by norm_num)]; ring] at hw
  exact hw

theorem exact_value {t : ℝ} (A B z : ℝ) (h : |t|<1) :
    value A B z t = t^2 * lead A B z t := by
  rw [value,expand z (abs_lt.mp h).1,expand z (show -1< -t by linarith [(abs_lt.mp h).2]),lead]
  ring

theorem constant (A B z : ℝ) :
    lead A B z 0 = (15/4-3*A*(1+z^2)+B*(1+z^2)^2) / r z 0^7 := by
  have rp := positive z (by norm_num : (-1:ℝ)<0)
  have sq : r z 0^2 = 1+z^2 := by rw [square z (by norm_num),add_zero]
  rw [lead,neg_zero,← sq]
  unfold rest slope K
  dsimp
  have pp : 0<r z 0+r z 0 := by positivity
  field_simp
  ring

theorem continuous (A B z : ℝ) : ContinuousAt (lead A B z) 0 := by
  have rp := positive z (by norm_num : (-1:ℝ)<0)
  have ct : Continuous (r z) := by unfold r; fun_prop
  have near : ContinuousAt (rest z) 0 := by
    unfold rest
    dsimp
    fun_prop (disch := positivity)
  have rev : ContinuousAt (fun t => rest z (-t)) 0 :=
    (show ContinuousAt (rest z) (-(0:ℝ)) by rwa [neg_zero]).comp (f := fun t : ℝ => -t)
      (continuousAt_id.neg)
  unfold lead
  fun_prop

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixKernel
