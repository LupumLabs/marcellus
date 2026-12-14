import Mhd.NativeCt.NativeCtPhase
import Mhd.NativeCt.CompatibleInductionBand

/-!
# Native constrained-transport stencils on a staggered Fourier mode

The background and the three axis spacings are spatially constant. A magnetic
amplitude enters the native stencil as an integrated face flux. The current is
an edge field and the mechanical loads are face fields. The factors of area,
edge length, and volume below are the ones in the native integer numerators.
-/

namespace Mhd.NativeCtModeStencil

noncomputable section

open Mhd.NativeCt Mhd.NativeCtPhase Mhd.CompatibleInductionBand
open Mhd.HallAdjoint.Periodic (Wraps)
open scoped Matrix

abbrev Vec := Fin 3 → ℂ

def angle (k h : Fin 3 → ℝ) (i : Fin 3) : ℝ := k i * h i

def volume (h : Fin 3 → ℝ) : ℝ := h 0 * h 1 * h 2

def area (h : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![h 1 * h 2, h 2 * h 0, h 0 * h 1]

def spacingTriple (h : Fin 3 → ℝ) : TripleOf ℂ := (h 0, h 1, h 2)

def guideTriple (G : ℂ) (v : Fin 3 → ℝ) : TripleOf ℂ := (G * v 0, G * v 1, G * v 2)

def dVec (k h : Fin 3 → ℝ) : Vec := fun i ↦ differenceSymbol k h i

def couplingVec (k h v : Fin 3 → ℝ) : Vec := fun i ↦ edgeCouplingSymbol k h v i

variable {Site : Type*} {w : Wraps Site} {θ k h : Fin 3 → ℝ}

/-- Integrated flux from a face amplitude and a constant magnetic unit. -/
def fluxMode (c : Character w θ) (h : Fin 3 → ℝ) (S : ℂ) (b : Vec) : FieldOf ℂ Site :=
  faceMode c (fun i ↦ (area h i : ℂ) * S * b i)

/-- Integrated circulation from an edge amplitude. -/
def lineMode (c : Character w θ) (h : Fin 3 → ℝ) (S : ℂ) (e : Vec) : FieldOf ℂ Site :=
  edgeMode c (fun i ↦ (h i : ℂ) * S * e i)

/-- The numerator of the oriented edge current includes the cell volume. -/
def currentMode (c : Character w θ) (h : Fin 3 → ℝ) (S : ℂ) (j : Vec) : FieldOf ℂ Site :=
  edgeMode c (fun i ↦ (area h i : ℂ) * (volume h : ℂ) * S * j i)

private def wave (c : Character w θ) (a : ℂ) (s : Site) : ℂ := a * c.anchor s

private theorem edge_components (c : Character w θ) (a : Vec) :
    edgeMode c a = NativeCt.Field.ofComponents
      (wave c (half (θ 0) * a 0)) (wave c (half (θ 1) * a 1))
      (wave c (half (θ 2) * a 2)) := rfl

private theorem face_components (c : Character w θ) (a : Vec) :
    faceMode c a = NativeCt.Field.ofComponents
      (wave c (half (θ 1) * half (θ 2) * a 0))
      (wave c (half (θ 2) * half (θ 0) * a 1))
      (wave c (half (θ 0) * half (θ 1) * a 2)) := rfl

private theorem cell_component (c : Character w θ) (p : ℂ) :
    cellMode c p = wave c (half (θ 0) * half (θ 1) * half (θ 2) * p) := rfl

private def step (w : Wraps Site) : Fin 3 → Equiv.Perm Site := ![w.x, w.y, w.z]

private theorem step_x (w : Wraps Site) : step w 0 = w.x := rfl
private theorem step_y (w : Wraps Site) : step w 1 = w.y := rfl
private theorem step_z (w : Wraps Site) : step w 2 = w.z := rfl

private theorem shift (c : Character w θ) (i : Fin 3) (s : Site) :
    c.anchor (step w i s) = half (θ i) ^ 2 * c.anchor s := by
  fin_cases i
  · exact c.shift_x s
  · exact c.shift_y s
  · exact c.shift_z s

private theorem shift_symm (c : Character w θ) (i : Fin 3) (s : Site) :
    c.anchor ((step w i).symm s) = half (-(θ i)) ^ 2 * c.anchor s := by
  fin_cases i
  · exact c.shift_x_symm s
  · exact c.shift_y_symm s
  · exact c.shift_z_symm s

private theorem half_neg_inverse (q : ℝ) : half (-q) = (half q)⁻¹ := by
  calc
    half (-q) = (half (-q) * half q) / half q := by field_simp [half_ne q]
    _ = _ := by rw [half_neg_mul, one_div]

private theorem sine_difference (hh : ∀ i, h i ≠ 0) (i : Fin 3) :
    2 * (Real.sin (angle k h i / 2) : ℂ) = (h i : ℂ) * dVec k h i := by
  simp only [angle, dVec, differenceSymbol, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr (hh i)]

private theorem d_wave (c : Character w (angle k h)) (hh : ∀ i, h i ≠ 0)
    (i : Fin 3) (a : ℂ) :
    NativeCt.d (step w i) (wave c a) =
      wave c (Complex.I * (h i : ℂ) * dVec k h i * half (angle k h i) * a) := by
  funext s
  simp only [NativeCt.d, wave, shift]
  have hx := half_forward_sub (angle k h i)
  rw [show 2 * Complex.I * (Real.sin (angle k h i / 2) : ℂ) =
    Complex.I * (2 * (Real.sin (angle k h i / 2) : ℂ)) by ring, sine_difference hh] at hx
  linear_combination a * c.anchor s * hx

private theorem dT_wave (c : Character w (angle k h)) (hh : ∀ i, h i ≠ 0)
    (i : Fin 3) (a : ℂ) :
    NativeCt.dT (step w i) (wave c a) =
      wave c (-Complex.I * (h i : ℂ) * dVec k h i * (half (angle k h i))⁻¹ * a) := by
  funext s
  simp only [NativeCt.dT, NativeCt.d, wave, shift_symm]
  have hx := half_backward_sub (angle k h i)
  rw [show 2 * Complex.I * (Real.sin (angle k h i / 2) : ℂ) =
    Complex.I * (2 * (Real.sin (angle k h i / 2) : ℂ)) by ring, sine_difference hh] at hx
  rw [← half_neg_inverse]
  linear_combination a * c.anchor s * hx

private theorem sumBackward_wave (c : Character w θ) (i : Fin 3) (a : ℂ) :
    sumBackward (step w i) (wave c a) =
      wave c (2 * (Real.cos (θ i / 2) : ℂ) * (half (θ i))⁻¹ * a) := by
  funext s
  simp only [sumBackward, wave, shift_symm, ← half_neg_inverse]
  linear_combination a * c.anchor s * half_backward_add (θ i)

private theorem sumForward_wave (c : Character w θ) (i : Fin 3) (a : ℂ) :
    sumForward (step w i) (wave c a) =
      wave c (2 * (Real.cos (θ i / 2) : ℂ) * half (θ i) * a) := by
  funext s
  simp only [sumForward, wave, shift]
  linear_combination a * c.anchor s * half_forward_add (θ i)

private theorem dT_d_wave (c : Character w (angle k h)) (hh : ∀ i, h i ≠ 0)
    (i : Fin 3) (a : ℂ) :
    dT (step w i) (NativeCt.d (step w i) (wave c a)) =
      wave c (-((h i : ℂ) ^ 2 * (centeredDifferenceSymbol k h i : ℂ)) * a) := by
  rw [d_wave c hh, dT_wave c hh, centered_difference_eq_neg_sq k h i (hh i)]
  congr 1
  simp only [Complex.ofReal_neg, Complex.ofReal_pow]
  calc
    _ = -Complex.I ^ 2 * (h i : ℂ) ^ 2 * dVec k h i ^ 2 * a := by
      field_simp [half_ne]
    _ = _ := by rw [Complex.I_sq]; simp only [dVec]; ring

private theorem scale_wave (c : Character w θ) (t a : ℂ) :
    scale t (wave c a) = wave c (t * a) := by
  funext s
  simp only [scale, wave, mul_assoc]

private theorem coupling_factor (k h v : Fin 3 → ℝ) (i : Fin 3) :
    couplingVec k h v i = (v i : ℂ) * (Real.cos (angle k h i / 2) : ℂ) :=
  Complex.ofReal_mul _ _

private theorem cross_x (a b : Vec) : (a ⨯₃ b) 0 = a 1 * b 2 - a 2 * b 1 := rfl
private theorem cross_y (a b : Vec) : (a ⨯₃ b) 1 = a 2 * b 0 - a 0 * b 2 := rfl
private theorem cross_z (a b : Vec) : (a ⨯₃ b) 2 = a 0 * b 1 - a 1 * b 0 := rfl

private theorem area_x (h : Fin 3 → ℝ) : area h 0 = h 1 * h 2 := rfl
private theorem area_y (h : Fin 3 → ℝ) : area h 1 = h 2 * h 0 := rfl
private theorem area_z (h : Fin 3 → ℝ) : area h 2 = h 0 * h 1 := rfl

-- After the shift identities are applied, each orientation has only products
-- of constant amplitudes and half phases at the original site.
local macro "site_components" : tactic => `(tactic|
  (funext s
   simp only [NativeCt.Field.ofComponents, wave, scale, Pi.sub_apply, Pi.add_apply,
     Pi.neg_apply, Prod.mk.injEq, spacingTriple, guideTriple, NativeCt.faceArea,
     area_x, area_y, area_z, volume, Complex.ofReal_mul, cross_x, cross_y, cross_z,
     coupling_factor, Pi.smul_apply, smul_eq_mul]
   repeat' apply And.intro))

/-- The forward incidence maps an integrated edge circulation to a face curl. -/
theorem curl_lineMode (c : Character w (angle k h)) (hh : ∀ i, h i ≠ 0) (S : ℂ) (e : Vec) :
    curl w (lineMode c h S e) = fluxMode c h S (Complex.I • (dVec k h ⨯₃ e)) := by
  simp only [curl, lineMode, fluxMode, edge_components, face_components,
    NativeCt.Field.x_ofComponents, NativeCt.Field.y_ofComponents, NativeCt.Field.z_ofComponents]
  simp only [← step_x, ← step_y, ← step_z, d_wave c hh]
  site_components <;> ring

/-- The native double average samples each transverse velocity component from
the two faces meeting an edge. -/
theorem motion_mode (c : Character w (angle k h)) (G : ℂ) (v : Fin 3 → ℝ) (u : Vec) :
    motion w (spacingTriple h) (guideTriple G v) (faceMode c u) =
      lineMode c h (2 * G) (u ⨯₃ couplingVec k h v) := by
  simp only [motion, motionComponent, lineMode, face_components, edge_components,
    NativeCt.Field.x_ofComponents, NativeCt.Field.y_ofComponents, NativeCt.Field.z_ofComponents]
  simp only [← step_x, ← step_y, ← step_z, sumBackward_wave]
  site_components <;> field_simp [half_ne]

theorem motionalRate_mode (c : Character w (angle k h)) (hh : ∀ i, h i ≠ 0)
    (G : ℂ) (v : Fin 3 → ℝ) (u : Vec) :
    motionalRate w (spacingTriple h) (guideTriple G v) (faceMode c u) =
      fluxMode c h (2 * G) (Complex.I • (dVec k h ⨯₃ (u ⨯₃ couplingVec k h v))) := by
  rw [motionalRate, motion_mode, curl_lineMode c hh]

/-- The transpose curl uses incoming faces and returns a positively oriented
edge current, with a plus sign on the imaginary curl. -/
theorem current_mode (c : Character w (angle k h)) (hh : ∀ i, h i ≠ 0) (S : ℂ) (b : Vec) :
    current w (spacingTriple h) (fluxMode c h S b) =
      currentMode c h S (Complex.I • (dVec k h ⨯₃ b)) := by
  simp only [current, curlT, hodge, axisScale, fluxMode, currentMode, face_components,
    edge_components, NativeCt.Field.x_ofComponents, NativeCt.Field.y_ofComponents,
    NativeCt.Field.z_ofComponents, scale_wave]
  simp only [← step_x, ← step_y, ← step_z, dT_wave c hh]
  site_components <;> field_simp [half_ne] <;> ring

private theorem hodge_currentMode (c : Character w θ) (h : Fin 3 → ℝ) (S : ℂ) (j : Vec) :
    hodge (spacingTriple h) (currentMode c h S j) =
      lineMode c h ((volume h : ℂ) ^ 2 * S) j := by
  simp only [hodge, axisScale, lineMode, currentMode, edge_components,
    NativeCt.Field.x_ofComponents, NativeCt.Field.y_ofComponents, NativeCt.Field.z_ofComponents]
  site_components <;> ring

private theorem neg_fluxMode (c : Character w θ) (h : Fin 3 → ℝ) (S : ℂ) (b : Vec) :
    -fluxMode c h S b = fluxMode c h S (-b) := by
  funext s
  simp only [fluxMode, face_components, NativeCt.Field.ofComponents, wave, Pi.neg_apply,
    Prod.neg_mk, mul_neg, neg_mul]

theorem resistiveRate_mode (c : Character w (angle k h)) (hh : ∀ i, h i ≠ 0)
    (S : ℂ) (b : Vec) :
    resistiveRate w (spacingTriple h) (current w (spacingTriple h) (fluxMode c h S b)) =
      fluxMode c h ((volume h : ℂ) ^ 2 * S) (dVec k h ⨯₃ (dVec k h ⨯₃ b)) := by
  rw [resistiveRate, current_mode c hh, hodge_currentMode, curl_lineMode c hh, neg_fluxMode]
  congr 1
  rw [map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- The native signed transpose averages the incident edges forward to each face. -/
theorem lorentz_currentMode (c : Character w (angle k h)) (S G : ℂ) (v : Fin 3 → ℝ) (j : Vec) :
    lorentz w (spacingTriple h) (guideTriple G v) (currentMode c h S j) =
      faceMode c ((2 * (volume h : ℂ) ^ 2 * S * G) • (j ⨯₃ couplingVec k h v)) := by
  simp only [lorentz, lorentzComponent, currentMode, face_components, edge_components,
    NativeCt.Field.x_ofComponents, NativeCt.Field.y_ofComponents, NativeCt.Field.z_ofComponents]
  simp only [← step_x, ← step_y, ← step_z, sumForward_wave]
  site_components <;> ring

theorem lorentz_mode (c : Character w (angle k h)) (hh : ∀ i, h i ≠ 0)
    (S G : ℂ) (v : Fin 3 → ℝ) (b : Vec) :
    lorentz w (spacingTriple h) (guideTriple G v)
        (current w (spacingTriple h) (fluxMode c h S b)) =
      faceMode c ((2 * (volume h : ℂ) ^ 2 * S * G) •
        (Complex.I • ((dVec k h ⨯₃ b) ⨯₃ couplingVec k h v))) := by
  rw [current_mode c hh, lorentz_currentMode, map_smul, LinearMap.smul_apply]

theorem velocityDivergence_mode (c : Character w (angle k h)) (hh : ∀ i, h i ≠ 0) (u : Vec) :
    velocityDivergence w (spacingTriple h) (faceMode c u) =
      cellMode c ((volume h : ℂ) * Complex.I * dotProduct (dVec k h) u) := by
  simp only [velocityDivergence, NativeCt.div, axisScale, face_components, cell_component,
    NativeCt.Field.x_ofComponents, NativeCt.Field.y_ofComponents, NativeCt.Field.z_ofComponents,
    scale_wave]
  simp only [← step_x, ← step_y, ← step_z, d_wave c hh, dotProduct, Fin.sum_univ_three]
  site_components
  ring

/-- The face-area multiplication in the native divergence is precisely the
conversion from a physical face value to flux. -/
theorem fluxMode_eq_axisScale (c : Character w θ) (h : Fin 3 → ℝ) (S : ℂ) (b : Vec) :
    fluxMode c h S b =
      axisScale (NativeCt.faceArea (spacingTriple h)) (faceMode c (S • b)) := by
  simp only [fluxMode, face_components, axisScale, NativeCt.Field.x_ofComponents,
    NativeCt.Field.y_ofComponents, NativeCt.Field.z_ofComponents]
  site_components <;> ring

theorem div_fluxMode (c : Character w (angle k h)) (hh : ∀ i, h i ≠ 0) (S : ℂ) (b : Vec) :
    NativeCt.div w (fluxMode c h S b) =
      cellMode c ((volume h : ℂ) * S * Complex.I * dotProduct (dVec k h) b) := by
  rw [fluxMode_eq_axisScale]
  change velocityDivergence w (spacingTriple h) (faceMode c (S • b)) = _
  rw [velocityDivergence_mode c hh, dotProduct_smul, smul_eq_mul]
  congr 1
  ring

theorem pressureForce_mode (c : Character w (angle k h)) (hh : ∀ i, h i ≠ 0) (p : ℂ) :
    pressureForce w (spacingTriple h) (cellMode c p) =
      faceMode c (((volume h : ℂ) * -Complex.I * p) • dVec k h) := by
  simp only [pressureForce, axisScale, cell_component, face_components,
    NativeCt.Field.x_ofComponents, NativeCt.Field.y_ofComponents, NativeCt.Field.z_ofComponents]
  simp only [← step_x, ← step_y, ← step_z, dT_wave c hh]
  site_components <;> field_simp [half_ne]

theorem viscousForce_mode (c : Character w (angle k h)) (hh : ∀ i, h i ≠ 0) (u : Vec) :
    viscousForce w (spacingTriple h) (faceMode c u) =
      faceMode c (((volume h : ℂ) ^ 2 * (↑(∑ i, centeredDifferenceSymbol k h i) : ℂ)) • u) := by
  simp only [viscousForce, viscousComponent, face_components, NativeCt.Field.x_ofComponents,
    NativeCt.Field.y_ofComponents, NativeCt.Field.z_ofComponents]
  simp only [← step_x, ← step_y, ← step_z, dT_d_wave c hh, Fin.sum_univ_three,
    Complex.ofReal_add]
  site_components <;> ring

end

end Mhd.NativeCtModeStencil
