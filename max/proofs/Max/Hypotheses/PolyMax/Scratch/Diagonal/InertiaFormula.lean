import Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaCircle

/-! # The two angular Cauchy coefficients

The product of the radial mean and slope has no mixed denominator.
In the remaining term, reduce the squared lengths using the circle
equation and split off a multiple of (r+s)². The surviving part of
the determinant has opposite signs on the two reflection characters.
All identities also cover coincident radii.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaFormula

open InertiaCircle
set_option autoImplicit false
noncomputable section

def m (q : Fin 2 → ℝ) (a c : Branch) := q 0 * Secant.mean (rad a) (rad c) + q 1

def angle (a c : Branch) := 2*y a c ^ 2 - x a c ^ 2

def theta (r s : ℝ) := 2 - 3/4 * (r-s)^2

def product (r s : ℝ) :=
  (r^2+r*s+s^2)*(r^2-r*s+s^2)*(1/(4*r^6))*(1/s^6)

def radial (r s A : ℝ) :=
  (r+s)*(1/(2*r^3))*(1/s^3)*A - (r+s)*(1/(2*r^2))*(1/s^2)*theta r s

def core (a c : Branch) :=
  (1 + 2/(rad a * rad c) -
    2 * ordinate a * ordinate c / (rad a ^ 2 * rad c ^ 2))/(rad a + rad c)

def correction (q : Fin 2 → ℝ) (a c : Branch) :=
  (m q a c)^3 - (m q a c)^2 * (3*q 1/4) * len (x a c-2) (y a c) +
    (q 0)^2 * product (rad a) (rad c) *
      (3*q 1*y a c ^ 2 - (m q a c + q 1)*len (x a c) (y a c)) +
    q 0 * (q 1)^2 * radial (rad a) (rad c) (angle a c)

theorem product_eq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Secant.mean r s * Secant.slope r s = product r s := by
  unfold Secant.mean Secant.slope product
  field_simp
  ring

theorem angle_eq (a c : Branch) :
    angle a c = (rad a + rad c)^2 * theta (rad a) (rad c) -
      4 * rad a * rad c - 2 * rad a ^ 2 * rad c ^ 2 + 4 * ordinate a * ordinate c := by
  unfold angle x y theta
  linear_combination 2 * ord_sq a + 2 * ord_sq c

theorem radial_eq (a c : Branch) :
    Secant.slope (rad a) (rad c) * angle a c =
      radial (rad a) (rad c) (angle a c) + core a c := by
  have hr := rad_pos a
  have hs := rad_pos c
  rw [angle_eq]
  unfold Secant.slope radial core
  field_simp
  ring

theorem split (a b u v z w : ℝ) :
    det (a*u+b) (a*v) (3*b/4) z w =
      (a*u+b)^3 - (a*u+b)^2 * (3*b/4) * len (z-2) w +
        a^2 * (u*v) * (3*b*w^2 - (a*u+b+b)*len z w) +
        a*b^2 * (v*(2*w^2-z^2)) := by
  unfold det len
  ring

theorem decompose (q : Fin 2 → ℝ) (a c : Branch) :
    Roots.kernel p q (sample a) (sample c) =
      correction q a c + q 0 * (q 1)^2 * core a c := by
  rw [physical,split,product_eq (rad_pos a) (rad_pos c),← angle,radial_eq]
  unfold correction m
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaFormula
