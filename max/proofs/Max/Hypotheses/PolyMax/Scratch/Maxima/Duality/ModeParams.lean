import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeRay

/-! # Recovering bipolar coordinates

These formulas use exactly the two source distances. When both are rational
the ratio and both trigonometric coordinates are rational. No choice of the
sign of the sine and no exclusion of collinear inputs is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeParams

open Jet DependGrid ModeCanonical ModeRay

set_option autoImplicit false
noncomputable section

variable {p : V} {r s : ℝ}

def ray (p : V) (r s : ℝ) : Ray :=
  ⟨r / s, (r ^ 2 - p.1) / (r * s), p.2 / (r * s)⟩

theorem denominator (hr : 0 < r) (hs : 0 < s) (d : s ^ 2 = r ^ 2 - 2 * p.1 + 1) :
    (ray p r s).D = 1 / s ^ 2 := by
  simp only [Ray.D,ray]
  field_simp
  linear_combination d

theorem valid (hr : 0 < r) (hs : 0 < s) (f : r ^ 2 = p.1 ^ 2 + p.2 ^ 2)
    (g : s ^ 2 = r ^ 2 - 2 * p.1 + 1) : (ray p r s).Valid := by
  refine ⟨div_pos hr hs,?_,by rw [denominator hr hs g]; positivity⟩
  simp only [ray]
  field_simp
  rw [g]
  linear_combination -f

theorem position (hr : 0 < r) (hs : 0 < s) (g : s ^ 2 = r ^ 2 - 2 * p.1 + 1) :
    (ray p r s).point = p := by
  rw [Ray.point, denominator hr hs g]
  ext <;> simp [Ray.left,ray] <;> field_simp
  ring

def params (p : V) : Ray := ray p (radius p) (radius (p - e))

theorem recover (hp : p ≠ 0) (he : p ≠ e) :
    (params p).Valid ∧ (params p).point = p := by
  have hr := radius_pos hp
  have hs := radius_pos (sub_ne_zero.mpr he)
  have g : radius (p-e) ^ 2 = radius p ^ 2 - 2 * p.1 + 1 := by
    rw [radius_sq,radius_sq]
    simp [e]
    ring
  exact ⟨valid hr hs (radius_sq p) g,position hr hs g⟩

theorem rational (h : Good 0 e p) : (params p).Rat := by
  have a : radius p ∈ K := by simpa using h.2.1
  have b := h.2.2
  have c := K.mul_mem a b
  exact ⟨K.div_mem a b, K.div_mem (K.sub_mem (K.pow_mem a 2) h.1.1) c,
    K.div_mem h.1.2 c⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeParams
