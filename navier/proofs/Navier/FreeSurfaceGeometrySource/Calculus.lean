import Navier.FreeSurfaceGeometrySource.Meaning
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Derivatives of the exact native-word graph along the original, possibly
nonunit ray. All frequencies include the actual direction and k0 words. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Calculus

open free_surface.geometry Arithmetic
open Navier.FreeSurface.PhaseSource (arrayWord)

noncomputable section

def omega (graph : Graph) (words : RayWords) (mode : Fin 3) : ℝ :=
  Meaning.wavenumber graph*
    (((arrayWord (Meaning.wave mode) 0).val : ℝ)*Meaning.direction words 0+
      ((arrayWord (Meaning.wave mode) 1).val : ℝ)*Meaning.direction words 1)

def modeAlong (graph : Graph) (words : RayWords) (mode : Fin 3) (t : ℝ) : ℝ :=
  Meaning.modeHeight graph mode (Meaning.position words t 0) (Meaning.position words t 1)

def angularAlong (graph : Graph) (words : RayWords) (mode : Fin 3) (t : ℝ) : ℝ :=
  Meaning.coefficient graph mode 1*
      (Real.sqrt 2*Real.cos (Meaning.angle graph mode (Meaning.position words t 0) (Meaning.position words t 1)))-
    Meaning.coefficient graph mode 0*
      (Real.sqrt 2*Real.sin (Meaning.angle graph mode (Meaning.position words t 0) (Meaning.position words t 1)))

def slopeAlong (graph : Graph) (words : RayWords) (axis : Fin 2) (t : ℝ) : ℝ :=
  Meaning.slope graph axis (Meaning.position words t 0) (Meaning.position words t 1)

def second (graph : Graph) (words : RayWords) (t : ℝ) : ℝ :=
  modeAlong graph words 0 t*(omega graph words 0)^2+
    modeAlong graph words 1 t*(omega graph words 1)^2+
    modeAlong graph words 2 t*(omega graph words 2)^2

def gradientChange (graph : Graph) (words : RayWords) (axis : Fin 2) (t : ℝ) : ℝ :=
  -(modeAlong graph words 0 t*omega graph words 0*Meaning.wavenumber graph*
      ((arrayWord (Meaning.wave 0) axis).val : ℝ)+
    modeAlong graph words 1 t*omega graph words 1*Meaning.wavenumber graph*
      ((arrayWord (Meaning.wave 1) axis).val : ℝ)+
    modeAlong graph words 2 t*omega graph words 2*Meaning.wavenumber graph*
      ((arrayWord (Meaning.wave 2) axis).val : ℝ))

theorem position_deriv (words : RayWords) (axis : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => Meaning.position words s axis) (Meaning.direction words axis) t := by
  simpa [Meaning.position] using ((hasDerivAt_id t).const_mul (Meaning.direction words axis)).const_add
    (Meaning.origin words axis)

theorem angle_deriv (graph : Graph) (words : RayWords) (mode : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => Meaning.angle graph mode
        (Meaning.position words s 0) (Meaning.position words s 1))
      (omega graph words mode) t := by
  have first := ((position_deriv words 0 t).const_mul (Meaning.wavenumber graph)).const_mul
    ((arrayWord (Meaning.wave mode) 0).val : ℝ)
  have next := ((position_deriv words 1 t).const_mul (Meaning.wavenumber graph)).const_mul
    ((arrayWord (Meaning.wave mode) 1).val : ℝ)
  convert first.add next using 1 <;> first | rfl | (simp only [omega]; ring)

theorem mode_deriv (graph : Graph) (words : RayWords) (mode : Fin 3) (t : ℝ) :
    HasDerivAt (modeAlong graph words mode) (angularAlong graph words mode t*omega graph words mode) t := by
  have phase := angle_deriv graph words mode t
  have first := (phase.cos.const_mul (Real.sqrt 2)).const_mul (Meaning.coefficient graph mode 0)
  have next := (phase.sin.const_mul (Real.sqrt 2)).const_mul (Meaning.coefficient graph mode 1)
  convert first.add next using 1 <;> first | rfl | (simp only [angularAlong]; ring)

theorem angular_deriv (graph : Graph) (words : RayWords) (mode : Fin 3) (t : ℝ) :
    HasDerivAt (angularAlong graph words mode) (-modeAlong graph words mode t*omega graph words mode) t := by
  have phase := angle_deriv graph words mode t
  have first := (phase.cos.const_mul (Real.sqrt 2)).const_mul (Meaning.coefficient graph mode 1)
  have next := (phase.sin.const_mul (Real.sqrt 2)).const_mul (Meaning.coefficient graph mode 0)
  convert first.sub next using 1 <;> first | rfl | (simp only [modeAlong, Meaning.modeHeight]; ring)

theorem clearance_deriv (graph : Graph) (words : RayWords) (t : ℝ) :
    HasDerivAt (Meaning.clearance graph words) (Meaning.derivative graph words t) t := by
  have height := ((mode_deriv graph words 0 t).add (mode_deriv graph words 1 t)).add
    (mode_deriv graph words 2 t)
  convert (position_deriv words 2 t).sub height using 1 <;>
    first | rfl | (simp only [Meaning.derivative, Meaning.slope, angularAlong, Meaning.modeSlope, omega]; ring)

theorem derivative_deriv (graph : Graph) (words : RayWords) (t : ℝ) :
    HasDerivAt (Meaning.derivative graph words) (second graph words t) t := by
  have first := (angular_deriv graph words 0 t).mul_const (omega graph words 0)
  have next := (angular_deriv graph words 1 t).mul_const (omega graph words 1)
  have last := (angular_deriv graph words 2 t).mul_const (omega graph words 2)
  have height := (first.add next).add last
  convert (hasDerivAt_const t (Meaning.direction words 2)).sub height using 1 <;>
    first
    | rfl
    | (funext s; simp only [Pi.sub_apply, Pi.add_apply, Meaning.derivative, Meaning.slope, Meaning.modeSlope, angularAlong, omega]; ring)
    | (simp only [second]; ring)

theorem slope_deriv (graph : Graph) (words : RayWords) (axis : Fin 2) (t : ℝ) :
    HasDerivAt (slopeAlong graph words axis) (gradientChange graph words axis t) t := by
  have first := ((angular_deriv graph words 0 t).mul_const (Meaning.wavenumber graph)).mul_const
    ((arrayWord (Meaning.wave 0) axis).val : ℝ)
  have next := ((angular_deriv graph words 1 t).mul_const (Meaning.wavenumber graph)).mul_const
    ((arrayWord (Meaning.wave 1) axis).val : ℝ)
  have last := ((angular_deriv graph words 2 t).mul_const (Meaning.wavenumber graph)).mul_const
    ((arrayWord (Meaning.wave 2) axis).val : ℝ)
  convert (first.add next).add last using 1 <;>
    first | rfl | (simp only [gradientChange]; ring)

theorem clearance_contDiff (graph : Graph) (words : RayWords) :
    ContDiff ℝ 2 (Meaning.clearance graph words) := by
  unfold Meaning.clearance Meaning.height Meaning.modeHeight Meaning.angle Meaning.position
  fun_prop

#print axioms clearance_deriv
#print axioms derivative_deriv
#print axioms slope_deriv
#print axioms clearance_contDiff

end
end Navier.FreeSurfaceGeometrySource.Calculus
