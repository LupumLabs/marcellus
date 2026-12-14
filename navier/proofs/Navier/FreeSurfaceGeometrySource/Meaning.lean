import Navier.FreeSurfaceGeometrySource.Arrays
import Navier.FreeSurfaceGeometrySource.Decoder

/-! Exact original-word meaning of this three-mode graph and unnormalised ray.
No continuum, time-evolution, optical or GPU correspondence is included here. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.Meaning

open free_surface.geometry Arithmetic
open Navier.FreeSurface.PhaseSource (arrayWord)

noncomputable section

def coefficient (graph : Graph) (mode : Fin 3) (phase : Fin 2) : ℝ :=
  DecodeWords.wordValue (arrayWord (Arrays.at3 graph.words.height mode) phase)

def wavenumber (graph : Graph) : ℝ := DecodeWords.wordValue graph.words.k0

def wave (mode : Fin 3) : Array I32 2#usize := Arrays.at3 free_surface.response.WAVES mode

def angle (graph : Graph) (mode : Fin 3) (x y : ℝ) : ℝ :=
  ((arrayWord (wave mode) 0).val : ℝ)*(wavenumber graph*x)+
    ((arrayWord (wave mode) 1).val : ℝ)*(wavenumber graph*y)

def modeHeight (graph : Graph) (mode : Fin 3) (x y : ℝ) : ℝ :=
  coefficient graph mode 0*(Real.sqrt 2*Real.cos (angle graph mode x y))+
    coefficient graph mode 1*(Real.sqrt 2*Real.sin (angle graph mode x y))

def amplitude (graph : Graph) (mode : Fin 3) : ℝ :=
  Real.sqrt (2*((coefficient graph mode 0)^2+(coefficient graph mode 1)^2))

def modeSlope (graph : Graph) (mode : Fin 3) (axis : Fin 2) (x y : ℝ) : ℝ :=
  (coefficient graph mode 1*(Real.sqrt 2*Real.cos (angle graph mode x y))-
    coefficient graph mode 0*(Real.sqrt 2*Real.sin (angle graph mode x y)))*
      wavenumber graph*((arrayWord (wave mode) axis).val : ℝ)

def height (graph : Graph) (x y : ℝ) : ℝ :=
  modeHeight graph 0 x y+modeHeight graph 1 x y+modeHeight graph 2 x y

def slope (graph : Graph) (axis : Fin 2) (x y : ℝ) : ℝ :=
  modeSlope graph 0 axis x y+modeSlope graph 1 axis x y+modeSlope graph 2 axis x y

def origin (words : RayWords) (axis : Fin 3) : ℝ :=
  DecodeWords.wordValue (Arrays.at3 words.origin axis)

def direction (words : RayWords) (axis : Fin 3) : ℝ :=
  DecodeWords.wordValue (Arrays.at3 words.direction axis)

def position (words : RayWords) (parameter : ℝ) (axis : Fin 3) : ℝ :=
  origin words axis+direction words axis*parameter

def clearance (graph : Graph) (words : RayWords) (parameter : ℝ) : ℝ :=
  position words parameter 2-height graph (position words parameter 0) (position words parameter 1)

def derivative (graph : Graph) (words : RayWords) (parameter : ℝ) : ℝ :=
  direction words 2-
    (slope graph 0 (position words parameter 0) (position words parameter 1)*direction words 0+
      slope graph 1 (position words parameter 0) (position words parameter 1)*direction words 1)

def normal (graph : Graph) (words : RayWords) (parameter : ℝ) (axis : Fin 3) : ℝ :=
  let first := slope graph 0 (position words parameter 0) (position words parameter 1)
  let second := slope graph 1 (position words parameter 0) (position words parameter 1)
  let denominator := Real.sqrt (1+first*first+second*second)
  if axis.val = 0 then -first/denominator
  else if axis.val = 1 then -second/denominator else 1/denominator

structure GraphDecoded (graph : Graph) : Prop where
  coefficient_finite : ∀ mode phase,
    Words.exponent (arrayWord (Arrays.at3 graph.words.height mode) phase) < 2047
  coefficients : ∀ mode phase,
    Contains (arrayWord (Arrays.at3 graph.coefficients mode) phase) (coefficient graph mode phase)
  k0_finite : Words.exponent graph.words.k0 < 2047
  k0 : Contains graph.k0 (wavenumber graph)

structure RayDecoded (ray : Ray) (words : RayWords) : Prop where
  origin_finite : ∀ axis, Words.exponent (Arrays.at3 words.origin axis) < 2047
  direction_finite : ∀ axis, Words.exponent (Arrays.at3 words.direction axis) < 2047
  origin : ∀ axis, Contains (Arrays.at3 ray.origin axis) (Meaning.origin words axis)
  direction : ∀ axis, Contains (Arrays.at3 ray.direction axis) (Meaning.direction words axis)
  cutoff_finite : Words.exponent words.cutoff < 2047
  cutoff : DecodeWords.wordValue words.cutoff = (ray.cutoff.val : ℝ)/scale

end
end Navier.FreeSurfaceGeometrySource.Meaning
