import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusMatrix
import Max.Hypotheses.PolyMax.Diagonal.Secant

/-! # Clearing one shared radial profile

Write r(z) for one representative distance function on the sample.
Every site whose distances are a positive constant times r uses the
same denominator r(z)³(r(z)+r(w)). On multiplication, the secant mean
has column cost four and the divided difference has cost two.
The denominator stays strictly positive at equal radii.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFactor

open Diagonal.Secant HeightApolloniusSpace HeightApolloniusCost HeightApolloniusRadii

set_option autoImplicit false
noncomputable section

def factor (r s : ℝ) := r^3*(r+s)

variable {r s c : ℝ} {I J : Type*} {p : I → Space} {x : J → Space} {i : I}

theorem positive (hr : 0 < r) (hs : 0 < s) : 0 < factor r s :=
  mul_pos (pow_pos hr _) (add_pos hr hs)

theorem first (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) :
    factor r s * mean (c*r) (c*s) = (1/(2*c^3*s^3)) * ((r^3+s^3)*(r+s)) := by
  rw [factor,mean]
  field_simp
  ring

theorem second (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) :
    factor r s * slope (c*r) (c*s) = (1/(2*c^5*s^3)) * (r^2+s*r+s^2) := by
  rw [factor,slope]
  field_simp

theorem base (i : I) (s : ℝ) :
    Cost p x 4 (fun z => factor (dist (x z) (p i)) s) := by
  have h := radius (p := p) (x := x) i
  have v := times (power h 3) (plus h (fixed s))
  simpa only [factor,show 3*1+1 = 4 by decide] using v

theorem average (pos : ∀ z, 0 < dist (x z) (p i)) (hs : 0 < s) (hc : 0 < c) :
    Cost p x 4 (fun z => factor (dist (x z) (p i)) s * mean (c*dist (x z) (p i)) (c*s)) := by
  have h := radius (x := x) (p := p) i
  have u := scale (1/(2*c^3*s^3)) (times (plus (power h 3) (fixed (s^3))) (plus h (fixed s)))
  have v := HeightApolloniusCost.change u (fun z => (first (pos z) hs hc).symm)
  simpa only [show 3*1+1 = 4 by decide] using v

theorem radial (pos : ∀ z, 0 < dist (x z) (p i)) (hs : 0 < s) (hc : 0 < c) :
    Cost p x 2 (fun z => factor (dist (x z) (p i)) s * slope (c*dist (x z) (p i)) (c*s)) := by
  have h := radius (x := x) (p := p) i
  exact change (scale (1/(2*c^5*s^3)) (plus (plus (power h 2) (enlarge (scale s h) (by decide)))
    (fixed (s^2)))) (fun z => (second (pos z) hs hc).symm)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFactor
