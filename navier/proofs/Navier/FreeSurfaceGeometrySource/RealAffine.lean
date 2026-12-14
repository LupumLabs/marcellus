import Navier.FreeSurfaceGeometrySource.SlopeBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Real affine lines through the exact graph. Contact coordinates are real;
no word encoding, direction normalisation or rounded contact is introduced. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.RealAffine

open free_surface.geometry Arithmetic Set
open Navier.FreeSurface.PhaseSource (arrayWord)

noncomputable section

/-- Explicit Euclidean horizontal length, independent of the product max norm. -/
def horizontalNorm (x y : ℝ) : ℝ := Real.sqrt (x^2+y^2)

theorem horizontalNorm_nonnegative (x y : ℝ) : 0 ≤ horizontalNorm x y := Real.sqrt_nonneg _

theorem abs_first_le_horizontalNorm (x y : ℝ) : |x| ≤ horizontalNorm x y := by
  have square := Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
  apply (sq_le_sq₀ (abs_nonneg x) (horizontalNorm_nonnegative x y)).mp
  unfold horizontalNorm
  nlinarith only [square, sq_abs x, sq_nonneg y]

theorem abs_second_le_horizontalNorm (x y : ℝ) : |y| ≤ horizontalNorm x y := by
  simpa only [horizontalNorm, add_comm] using abs_first_le_horizontalNorm y x

theorem horizontalNorm_mul (a x y : ℝ) :
    horizontalNorm (a*x) (a*y) = |a| * horizontalNorm x y := by
  unfold horizontalNorm
  rw [show (a*x)^2+(a*y)^2 = a^2*(x^2+y^2) by ring, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

theorem directional_slope_bound {graph : Graph} (sound : AdmissionGraph.Sound graph)
    (x y dx dy : ℝ) :
    |Meaning.slope graph 0 x y*dx+Meaning.slope graph 1 x y*dy| ≤
      ((graph.slope.val : ℝ)/scale)*horizontalNorm dx dy := by
  have slopeBound := (le_div_iff₀ scale_pos).mpr (SlopeBounds.slope_l1_bound sound x y)
  calc
    |Meaning.slope graph 0 x y*dx+Meaning.slope graph 1 x y*dy| ≤
        |Meaning.slope graph 0 x y| * |dx|+|Meaning.slope graph 1 x y| * |dy| := by
      simpa only [abs_mul] using abs_add_le (Meaning.slope graph 0 x y*dx) (Meaning.slope graph 1 x y*dy)
    _ ≤ |Meaning.slope graph 0 x y| * horizontalNorm dx dy+
        |Meaning.slope graph 1 x y| * horizontalNorm dx dy :=
      add_le_add (mul_le_mul_of_nonneg_left (abs_first_le_horizontalNorm dx dy) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (abs_second_le_horizontalNorm dx dy) (abs_nonneg _))
    _ = (|Meaning.slope graph 0 x y|+|Meaning.slope graph 1 x y|)*horizontalNorm dx dy := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right slopeBound (horizontalNorm_nonnegative dx dy)

theorem mode_height_deriv (graph : Graph) (mode : Fin 3) (x y dx dy t : ℝ) :
    HasDerivAt (fun s => Meaning.modeHeight graph mode (x+dx*s) (y+dy*s))
      (Meaning.modeSlope graph mode 0 (x+dx*t) (y+dy*t)*dx+
        Meaning.modeSlope graph mode 1 (x+dx*t) (y+dy*t)*dy) t := by
  have firstCoordinate := ((hasDerivAt_id t).const_mul dx).const_add x
  have secondCoordinate := ((hasDerivAt_id t).const_mul dy).const_add y
  have phase := ((firstCoordinate.const_mul (Meaning.wavenumber graph)).const_mul
      ((arrayWord (Meaning.wave mode) 0).val : ℝ)).add
    ((secondCoordinate.const_mul (Meaning.wavenumber graph)).const_mul
      ((arrayWord (Meaning.wave mode) 1).val : ℝ))
  have first := (phase.cos.const_mul (Real.sqrt 2)).const_mul (Meaning.coefficient graph mode 0)
  have next := (phase.sin.const_mul (Real.sqrt 2)).const_mul (Meaning.coefficient graph mode 1)
  convert first.add next using 1 <;>
    first | rfl | (simp only [Meaning.modeSlope, Meaning.angle, Pi.add_apply, id_eq, mul_one]; ring)

theorem height_deriv (graph : Graph) (x y dx dy t : ℝ) :
    HasDerivAt (fun s => Meaning.height graph (x+dx*s) (y+dy*s))
      (Meaning.slope graph 0 (x+dx*t) (y+dy*t)*dx+
        Meaning.slope graph 1 (x+dx*t) (y+dy*t)*dy) t := by
  have first := mode_height_deriv graph 0 x y dx dy t
  have next := mode_height_deriv graph 1 x y dx dy t
  have last := mode_height_deriv graph 2 x y dx dy t
  convert (first.add next).add last using 1 <;> first | rfl | (simp only [Meaning.slope]; ring)

theorem height_variation_along {graph : Graph} (sound : AdmissionGraph.Sound graph)
    (x y dx dy center parameter : ℝ) :
    |Meaning.height graph (x+dx*parameter) (y+dy*parameter)-
      Meaning.height graph (x+dx*center) (y+dy*center)| ≤
      ((graph.slope.val : ℝ)/scale)*horizontalNorm dx dy*|parameter-center| := by
  have included := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => Meaning.height graph (x+dx*s) (y+dy*s))
    (f' := fun s => Meaning.slope graph 0 (x+dx*s) (y+dy*s)*dx+
      Meaning.slope graph 1 (x+dx*s) (y+dy*s)*dy)
    (s := Set.univ) (x := center) (y := parameter)
    (fun s _ => (height_deriv graph x y dx dy s).hasDerivWithinAt)
    (fun s _ => by simpa only [Real.norm_eq_abs] using directional_slope_bound sound (x+dx*s) (y+dy*s) dx dy)
    convex_univ (mem_univ center) (mem_univ parameter)
  simpa only [Real.norm_eq_abs] using included

theorem height_lipschitz {graph : Graph} (sound : AdmissionGraph.Sound graph) (x y x' y' : ℝ) :
    |Meaning.height graph x' y'-Meaning.height graph x y| ≤
      ((graph.slope.val : ℝ)/scale)*horizontalNorm (x'-x) (y'-y) := by
  have bound := height_variation_along sound x y (x'-x) (y'-y) 0 1
  simpa only [mul_one, mul_zero, add_zero, sub_zero, abs_one,
    show x+(x'-x) = x' by ring, show y+(y'-y) = y' by ring] using bound

#print axioms directional_slope_bound
#print axioms mode_height_deriv
#print axioms height_deriv
#print axioms height_variation_along
#print axioms height_lipschitz

end
end Navier.FreeSurfaceGeometrySource.RealAffine
