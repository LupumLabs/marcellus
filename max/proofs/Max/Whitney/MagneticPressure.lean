import Max.BackwardEuler.CenteredStencil
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Pressure response before the fluid projection

The electric incidence is tail minus head. Thus `E = -h G`, and the motional voltage
in the convention `i = W (E φ - T u)` is `T = -h` times the motional field of
`CenteredStencil`. The return `Tᵀ` is `+h` times the centered Lorentz return.
Here `W_a = h σ_a` is a scalar conductance on each represented face. Conductances
are translation invariant within each face orientation. This includes constant
conductivity and scalar fields taking different values at the three staggered face sites.

The modal calculation treats a nonzero x mode and a field along z. The stencil
symbols are `c = cos(q_x/2)` and `d = 2 sin(q_x/2)/h`. The inverse acts on the
full-space pressure load `G p` before the fluid projection. The scalar returned
after the solve is `Gᵀ u = -div u`.
-/

namespace Max.MagneticPressure

open Matrix ModalDamping
open scoped Matrix

noncomputable section

private def xVector {K : Type*} [Zero K] (x : K) : Vec3 K := ![x, 0, 0]

private def zField (b : ℝ) : Vec3 ℝ := ![0, 0, b]

private def xFactors (c : ℝ) : Vec3 ℝ := ![c, 1, 1]

/-- Physical-amplitude voltage transfer on the x mode. -/
def transfer (h b c : ℝ) (u : Vec3 ℂ) : Vec3 ℂ :=
  -(h : ℂ) • motional (complexify (xFactors c)) (complexify (zField b)) u

def transferTranspose (h b c : ℝ) (i : Vec3 ℂ) : Vec3 ℂ :=
  (h : ℂ) • motional (complexify (xFactors c)) (complexify (zField b)) i

theorem transfer_components (h b c : ℝ) (u : Vec3 ℂ) :
    transfer h b c u = ![-(h * b * c : ℝ) * u 1, (h * b * c : ℝ) * u 0, 0] := by
  rw [transfer, motional_eq_cross]
  ext a
  fin_cases a <;>
    simp [effectiveField, diagonalScale, diagonalAdjugate, xFactors, zField, complexify,
      cross_apply, Matrix.cons_val, smul_eq_mul] <;> ring

theorem transferTranspose_eq_neg (h b c : ℝ) (i : Vec3 ℂ) :
    transferTranspose h b c i = -transfer h b c i := by
  simp [transfer, transferTranspose]

/-- The real stencil transpose, extended complex-linearly to the modal coordinates. -/
theorem transfer_pairing (h b c : ℝ) (u i : Vec3 ℂ) :
    u ⬝ᵥ transferTranspose h b c i = transfer h b c u ⬝ᵥ i := by
  rw [transferTranspose, transfer, dotProduct_smul, smul_dotProduct, return_pairing]
  simp

def pressureGradient (d : ℝ) (p : ℂ) : Vec3 ℂ := xVector (Complex.I * (d : ℂ) * p)

def modalDivergence (d : ℝ) (u : Vec3 ℂ) : ℂ := Complex.I * (d : ℂ) * u 0

def electricDrop (h d : ℝ) (p : ℂ) : Vec3 ℂ := -(h : ℂ) • pressureGradient d p

def electricOutflow (h d : ℝ) (i : Vec3 ℂ) : ℂ := (h : ℂ) * modalDivergence d i

theorem pressureGradient_adjoint (d : ℝ) (p : ℂ) (u : Vec3 ℂ) :
    (star (pressureGradient d p)) ⬝ᵥ u = star p * (-modalDivergence d u) := by
  simp [pressureGradient, modalDivergence, xVector, vec3_dotProduct, Matrix.cons_val]
  ring

/-- The positive centered Laplacian, also used on each native face lattice in `M`. -/
def positiveLaplacian (h : ℝ) (p : CenteredStencil.CellSamples) : CenteredStencil.CellSamples :=
  -CenteredStencil.divergence h (CenteredStencil.gradient h p)

/-- The physical mass is `ρ h³` and viscosity uses the positive centered Laplacian. -/
def sampledInertia (h rho t nu : ℝ) (u : CenteredStencil.FaceSamples) : CenteredStencil.FaceSamples :=
  fun a n => (rho * h ^ 3 : ℝ) * (u a n + (t * nu : ℝ) * positiveLaplacian h (u a) n)

/-- Momentum before enforcing the fluid constraint, with the Lorentz impulse on the left. -/
def sampledMomentum (h rho t nu b : ℝ) (u i : CenteredStencil.FaceSamples) :
    CenteredStencil.FaceSamples :=
  sampledInertia h rho t nu u - (t : ℂ) • ((h : ℂ) • CenteredStencil.lorentzReturn (zField b) i)

/-- Backward-Euler mass-viscous eigenvalue on a modified MAC wavevector of length `|d|`. -/
def inertia (h rho t nu d : ℝ) : ℝ := rho * h ^ 3 * (1 + t * nu * d ^ 2)

/-- The sampled current on all represented faces, in amperes. -/
def sampledCurrent (h b : ℝ) (sigma : Vec3 ℝ) (u : CenteredStencil.FaceSamples)
    (phi : CenteredStencil.CellSamples) : CenteredStencil.FaceSamples :=
  fun a n => (h * sigma a : ℝ) * (-(h : ℂ) * CenteredStencil.gradient h phi a n +
    (h : ℂ) * CenteredStencil.motionalField (zField b) u a n)

/-- The signed face law with integrated current and `W_a = h σ_a`. -/
def current (h b c d : ℝ) (sigma : Vec3 ℝ) (u : Vec3 ℂ) (phi : ℂ) : Vec3 ℂ :=
  fun a => (h * sigma a : ℝ) * (electricDrop h d phi a - transfer h b c u a)

section StencilSymbols

open CenteredStencil

variable (mode : Mode) (hy : mode.halfShift 1 = 1) (hz : mode.halfShift 2 = 1)

include hy hz

private theorem mode_factors : mode.factors = xFactors (mode.factors 0) := by
  ext a
  fin_cases a <;> simp [Mode.factors, xFactors, hy, hz, Matrix.cons_val]

private theorem mode_derivative (h : ℝ) :
    mode.derivative h = xVector (mode.derivative h 0) := by
  ext a
  fin_cases a <;> simp [Mode.derivative, xVector, hy, hz, Matrix.cons_val]

theorem transfer_symbol (h b : ℝ) (u : Vec3 ℂ) :
    -(h : ℂ) • motionalField (zField b) (mode.faceSample u) =
      mode.faceSample (transfer h b (mode.factors 0) u) := by
  rw [mode.motional_symbol]
  conv_lhs => rw [mode_factors mode hy hz]
  ext a n
  simp only [Mode.faceSample, transfer, Pi.smul_apply, smul_eq_mul]
  ring

theorem return_symbol (h b : ℝ) (i : Vec3 ℂ) :
    (h : ℂ) • lorentzReturn (zField b) (mode.faceSample i) =
      mode.faceSample (transferTranspose h b (mode.factors 0) i) := by
  rw [lorentzReturn_eq_motionalField, mode.motional_symbol]
  conv_lhs => rw [mode_factors mode hy hz]
  ext a n
  simp only [Mode.faceSample, transferTranspose, Pi.smul_apply, smul_eq_mul]
  ring

theorem pressureGradient_symbol (h : ℝ) (p : ℂ) :
    gradient h (mode.cellSample p) =
      mode.faceSample (pressureGradient (mode.derivative h 0) p) := by
  rw [mode.gradient_symbol, mode_derivative mode hy hz h]
  congr 1
  ext a
  fin_cases a <;> simp [pressureGradient, xVector, Matrix.cons_val]

theorem modalDivergence_symbol (h : ℝ) (u : Vec3 ℂ) :
    divergence h (mode.faceSample u) = mode.cellSample (modalDivergence (mode.derivative h 0) u) := by
  rw [mode.divergence_symbol, mode_derivative mode hy hz h]
  simp [modalDivergence, complexify, xVector, Matrix.cons_val, vec3_dotProduct, mul_assoc]

theorem laplacian_symbol (h : ℝ) (p : ℂ) :
    positiveLaplacian h (mode.cellSample p) =
      mode.cellSample ((mode.derivative h 0 ^ 2 : ℝ) * p) := by
  rw [positiveLaplacian, pressureGradient_symbol mode hy hz, modalDivergence_symbol mode hy hz]
  funext n
  simp only [Mode.cellSample, Pi.neg_apply, pressureGradient, modalDivergence, xVector,
    Matrix.cons_val_zero, Complex.ofReal_pow]
  linear_combination -(mode.cellPhase n * (mode.derivative h 0 : ℂ) ^ 2 * p) * Complex.I_sq

theorem inertia_symbol (h rho t nu : ℝ) (u : Vec3 ℂ) :
    sampledInertia h rho t nu (mode.faceSample u) =
      (inertia h rho t nu (mode.derivative h 0) : ℂ) • mode.faceSample u := by
  funext a n
  have hFace : mode.faceSample u a = mode.cellSample (mode.halfShift a * u a) := by
    funext n
    simp only [Mode.faceSample, Mode.cellSample]
    ring
  rw [sampledInertia, hFace, laplacian_symbol mode hy hz]
  simp [Mode.cellSample, Mode.faceSample, inertia, Pi.smul_apply, smul_eq_mul]
  ring

theorem sampledCurrent_symbol (h b : ℝ) (sigma : Vec3 ℝ) (u : Vec3 ℂ) (phi : ℂ) :
    sampledCurrent h b sigma (mode.faceSample u) (mode.cellSample phi) =
      mode.faceSample (current h b (mode.factors 0) (mode.derivative h 0) sigma u phi) := by
  unfold sampledCurrent
  rw [pressureGradient_symbol mode hy hz]
  funext a n
  have ht := congrFun (congrFun (transfer_symbol mode hy hz h b u) a) n
  change -(h : ℂ) * motionalField (zField b) (mode.faceSample u) a n = _ at ht
  rw [show (h : ℂ) * motionalField (zField b) (mode.faceSample u) a n =
      -mode.faceSample (transfer h b (mode.factors 0) u) a n by rw [← ht, neg_mul, neg_neg]]
  simp only [Mode.faceSample, current, electricDrop, Pi.smul_apply, smul_eq_mul]
  ring

theorem sampledMomentum_symbol (h rho t nu b : ℝ) (u i : Vec3 ℂ) :
    sampledMomentum h rho t nu b (mode.faceSample u) (mode.faceSample i) =
      mode.faceSample ((inertia h rho t nu (mode.derivative h 0) : ℂ) • u -
        (t : ℂ) • transferTranspose h b (mode.factors 0) i) := by
  rw [sampledMomentum, inertia_symbol mode hy hz, return_symbol mode hy hz]
  funext a n
  simp only [Mode.faceSample, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end StencilSymbols

/-- A nonzero x wavevector forces its x-face current to vanish. The y component is the
transverse motional current, with a coefficient proportional to the x midpoint factor. -/
theorem current_of_continuity (h b c d : ℝ) (sigma : Vec3 ℝ) (u : Vec3 ℂ) (phi : ℂ)
    (hh : h ≠ 0) (hd : d ≠ 0)
    (hc : electricOutflow h d (current h b c d sigma u phi) = 0) :
    current h b c d sigma u phi = ![0, -(h ^ 2 * sigma 1 * b * c : ℝ) * u 0, 0] := by
  have hx : current h b c d sigma u phi 0 = 0 := by
    simpa [electricOutflow, modalDivergence, hh, hd, Complex.I_ne_zero, mul_eq_zero] using hc
  ext a
  fin_cases a
  · simpa using hx
  · simp [current, electricDrop, pressureGradient, xVector, transfer_components, smul_eq_mul]
    ring
  · simp [current, electricDrop, pressureGradient, xVector, transfer_components, smul_eq_mul]

/-- The potential cancels exactly the x voltage. There is a unique such modal potential
when the x conductance is nonzero. -/
theorem potential_iff (h b c d : ℝ) (sigma : Vec3 ℝ) (u : Vec3 ℂ) (phi : ℂ)
    (hh : h ≠ 0) (hd : d ≠ 0) (hx : sigma 0 ≠ 0) :
    electricOutflow h d (current h b c d sigma u phi) = 0 ↔
      phi = (b * c : ℝ) * u 1 / (Complex.I * (d : ℂ)) := by
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hx' : (sigma 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hden : Complex.I * (d : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hd'
  rw [eq_div_iff hden]
  simp only [electricOutflow, modalDivergence, current, electricDrop, pressureGradient,
    xVector, transfer_components, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Complex.ofReal_mul, mul_eq_zero, hh', hd', hx',
    Complex.I_ne_zero, false_or, or_false]
  rw [show -(h : ℂ) * (Complex.I * (d : ℂ) * phi) - -((h : ℂ) * b * c) * u 1 =
    -(h : ℂ) * (phi * (Complex.I * (d : ℂ)) - (b : ℂ) * c * u 1) by ring]
  simp [hh', sub_eq_zero]

def dragCoefficient (h b c sigmaY : ℝ) : ℝ := sigmaY * h ^ 3 * b ^ 2 * c ^ 2

/-- `D u = -Tᵀ i` after the exact electric solve, prior to any pressure projection. -/
theorem reducedDrag (h b c d : ℝ) (sigma : Vec3 ℝ) (u : Vec3 ℂ) (phi : ℂ)
    (hh : h ≠ 0) (hd : d ≠ 0)
    (hc : electricOutflow h d (current h b c d sigma u phi) = 0) :
    -transferTranspose h b c (current h b c d sigma u phi) =
      xVector ((dragCoefficient h b c (sigma 1) : ℂ) * u 0) := by
  rw [current_of_continuity h b c d sigma u phi hh hd hc, transferTranspose_eq_neg, neg_neg,
    transfer_components]
  ext a
  fin_cases a <;> simp [xVector, dragCoefficient, Matrix.cons_val]
  all_goals ring

/-- On the whole native solenoidal plane of this nonzero mode the exact magnetic drag vanishes. -/
theorem solenoidal_drag_zero (h b c d : ℝ) (sigma : Vec3 ℝ) (u : Vec3 ℂ) (phi : ℂ)
    (hh : h ≠ 0) (hd : d ≠ 0) (hu : modalDivergence d u = 0)
    (hc : electricOutflow h d (current h b c d sigma u phi) = 0) :
    -transferTranspose h b c (current h b c d sigma u phi) = 0 := by
  have hx : u 0 = 0 := by
    simpa [modalDivergence, hd, Complex.I_ne_zero, mul_eq_zero] using hu
  rw [reducedDrag h b c d sigma u phi hh hd hc, hx, mul_zero]
  ext a
  fin_cases a <;> simp [xVector]

theorem nonzero_solenoidal_witness (h b c d : ℝ) (sigma : Vec3 ℝ)
    (hh : h ≠ 0) (hd : d ≠ 0) (hx : sigma 0 ≠ 0) :
    ∃ (u : Vec3 ℂ) (phi : ℂ), u ≠ 0 ∧ modalDivergence d u = 0 ∧
      electricOutflow h d (current h b c d sigma u phi) = 0 ∧
      -transferTranspose h b c (current h b c d sigma u phi) = 0 := by
  let u : Vec3 ℂ := ![0, 1, 0]
  let phi := (b * c : ℝ) * u 1 / (Complex.I * (d : ℂ))
  have hu : modalDivergence d u = 0 := by simp [modalDivergence, u]
  have hc := (potential_iff h b c d sigma u phi hh hd hx).mpr rfl
  refine ⟨u, phi, ?_, hu, hc, solenoidal_drag_zero h b c d sigma u phi hh hd hu hc⟩
  intro hz
  exact one_ne_zero (congrFun hz 1)

/-- `μ` is the mass-viscous eigenvalue and `γ` the electrically reduced drag eigenvalue
on the pressure-gradient line. The other two components see only `μ`. -/
def reducedVelocity (mu t gamma : ℝ) (u : Vec3 ℂ) : Vec3 ℂ :=
  (mu : ℂ) • u + xVector ((t * gamma : ℝ) * u 0)

def pressureVelocity (mu t gamma d : ℝ) (p : ℂ) : Vec3 ℂ :=
  xVector (Complex.I * (d : ℂ) * p / (mu + t * gamma : ℝ))

/-- This is the velocity block solve with the pressure gradient as its right-hand side. -/
theorem reduced_solve_iff (mu t gamma d : ℝ) (p : ℂ) (u : Vec3 ℂ)
    (hm : mu ≠ 0) (hv : mu + t * gamma ≠ 0) :
    reducedVelocity mu t gamma u = pressureGradient d p ↔ u = pressureVelocity mu t gamma d p := by
  have hm' : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hv' : ((mu + t * gamma : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  rw [funext_iff, funext_iff]
  refine forall_congr' fun a => ?_
  fin_cases a
  · change (mu : ℂ) * u 0 + (t * gamma : ℝ) * u 0 = Complex.I * (d : ℂ) * p ↔
      u 0 = Complex.I * (d : ℂ) * p / (mu + t * gamma : ℝ)
    rw [eq_div_iff hv']
    have eq : (mu : ℂ) * u 0 + (t * gamma : ℝ) * u 0 = u 0 * (mu + t * gamma : ℝ) := by
      push_cast
      ring
    rw [eq]
  · simp [reducedVelocity, pressureGradient, pressureVelocity, xVector, hm']
  · simp [reducedVelocity, pressureGradient, pressureVelocity, xVector, hm']

/-- Apply the negative divergence to the actual pre-incompressibility velocity response. -/
def pressureSchur (mu t gamma d : ℝ) : ℝ :=
  (-modalDivergence d (pressureVelocity mu t gamma d 1)).re

theorem pressureSchur_value (mu t gamma d : ℝ) :
    pressureSchur mu t gamma d = d ^ 2 / (mu + t * gamma) := by
  have h : -modalDivergence d (pressureVelocity mu t gamma d 1) =
      ((d ^ 2 / (mu + t * gamma) : ℝ) : ℂ) := by
    simp only [modalDivergence, pressureVelocity, xVector, Matrix.cons_val_zero, mul_one,
      Complex.ofReal_div, Complex.ofReal_pow]
    rw [← mul_div_assoc, neg_div', show -(Complex.I * (d : ℂ) * (Complex.I * (d : ℂ))) = (d : ℂ) ^ 2 by
      linear_combination -(d : ℂ) ^ 2 * Complex.I_sq]
  rw [pressureSchur, h, Complex.ofReal_re]

theorem pressureSchur_ratio (h rho t nu b c d sigmaY : ℝ)
    (hh : 0 < h) (hr : 0 < rho) (ht : 0 ≤ t) (hn : 0 ≤ nu) (hs : 0 ≤ sigmaY) (hd : d ≠ 0) :
    let mu := inertia h rho t nu d
    pressureSchur mu t (dragCoefficient h b c sigmaY) d / pressureSchur mu t 0 d =
      1 / (1 + (t * sigmaY * b ^ 2 / rho) * c ^ 2 / (1 + t * nu * d ^ 2)) := by
  dsimp only
  have hm : 0 < inertia h rho t nu d := by unfold inertia; positivity
  have hg : 0 ≤ dragCoefficient h b c sigmaY := by unfold dragCoefficient; positivity
  have hv : 0 < inertia h rho t nu d + t * dragCoefficient h b c sigmaY := by positivity
  have hf : 0 < 1 + t * nu * d ^ 2 := by positivity
  have hw : 0 < 1 + (t * sigmaY * b ^ 2 / rho) * c ^ 2 / (1 + t * nu * d ^ 2) := by positivity
  rw [pressureSchur_value, pressureSchur_value, mul_zero, add_zero]
  field_simp [hm.ne', hv.ne', hf.ne', hw.ne', hh.ne', hr.ne', hd]
  unfold inertia dragCoefficient
  ring

/-- A nonzero Nyquist mode has vanishing midpoint transfer, so it sees the zero-field
pressure response even when the field is stiff. At the zero mode the gradient vanishes. -/
theorem pressureSchur_nyquist (mu t h b d sigmaY : ℝ) :
    pressureSchur mu t (dragCoefficient h b 0 sigmaY) d = pressureSchur mu t 0 d := by
  simp [dragCoefficient]

/-- For an x-only mode the Nyquist half shift sets the x midpoint factor to zero. -/
theorem pressureSchur_nyquist_mode (mode : CenteredStencil.Mode) (mu t h b sigmaY : ℝ)
    (hn : mode.halfShift 0 = Complex.I ∨ mode.halfShift 0 = -Complex.I) :
    pressureSchur mu t (dragCoefficient h b (mode.factors 0) sigmaY) (mode.derivative h 0) =
      pressureSchur mu t 0 (mode.derivative h 0) := by
  have hc : mode.factors 0 = 0 := by
    rcases hn with hn | hn <;> simp [CenteredStencil.Mode.factors, hn]
  rw [hc, pressureSchur_nyquist]

theorem pressureSchur_zero_mode (mu t gamma : ℝ) : pressureSchur mu t gamma 0 = 0 := by
  simp [pressureSchur_value]

section SampledPressure

open CenteredStencil

/-- The two sampled rows when applying the joint inverse to a pressure-gradient load.
`sigma` supplies one spatially constant scalar sample value per face orientation. -/
def SolvesModalPressureLoad (mode : Mode) (h rho t nu b : ℝ) (sigma : Vec3 ℝ)
    (p : ℂ) (u : Vec3 ℂ) (phi : ℂ) : Prop :=
  let i := sampledCurrent h b sigma (mode.faceSample u) (mode.cellSample phi)
  divergence h i = 0 ∧
    sampledMomentum h rho t nu b (mode.faceSample u) i = gradient h (mode.cellSample p)

private theorem faceSample_injective (mode : Mode) : Function.Injective mode.faceSample := by
  intro u v h
  simpa only [mode.faceAmplitude_faceSample] using congrArg mode.faceAmplitude h

private theorem cellSample_zero_iff (mode : Mode) (p : ℂ) : mode.cellSample p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    simpa [Mode.cellSample] using congrFun hp 0
  · rintro rfl
    funext n
    simp [Mode.cellSample]

/-- The actual sampled rows determine a unique velocity and potential on the nonzero x
mode, with only the pressure gradient supplied as the load. -/
theorem sampled_pressure_solve_iff (mode : Mode) (hy : mode.halfShift 1 = 1)
    (hz : mode.halfShift 2 = 1) (h rho t nu b : ℝ) (sigma : Vec3 ℝ)
    (p : ℂ) (u : Vec3 ℂ) (phi : ℂ) (hh : h ≠ 0) (hd : mode.derivative h 0 ≠ 0)
    (hs : sigma 0 ≠ 0)
    (hm : inertia h rho t nu (mode.derivative h 0) ≠ 0)
    (hv : inertia h rho t nu (mode.derivative h 0) +
      t * dragCoefficient h b (mode.factors 0) (sigma 1) ≠ 0) :
    SolvesModalPressureLoad mode h rho t nu b sigma p u phi ↔
      u = pressureVelocity (inertia h rho t nu (mode.derivative h 0)) t
        (dragCoefficient h b (mode.factors 0) (sigma 1)) (mode.derivative h 0) p ∧ phi = 0 := by
  let d := mode.derivative h 0
  let c := mode.factors 0
  let mu := inertia h rho t nu d
  let gamma := dragCoefficient h b c (sigma 1)
  let i := current h b c d sigma u phi
  have he : modalDivergence d i = 0 ↔ electricOutflow h d i = 0 := by
    simp [electricOutflow, hh, mul_eq_zero]
  have ht : ∀ hc : electricOutflow h d i = 0,
      (mu : ℂ) • u - (t : ℂ) • transferTranspose h b c i = pressureGradient d p ↔
        u = pressureVelocity mu t gamma d p := by
    intro hc
    have hdrag := reducedDrag h b c d sigma u phi hh hd hc
    have hvel : (mu : ℂ) • u - (t : ℂ) • transferTranspose h b c i = reducedVelocity mu t gamma u := by
      rw [sub_eq_add_neg, ← smul_neg, hdrag]
      funext a
      fin_cases a <;> simp [reducedVelocity, xVector, smul_eq_mul, gamma]
      all_goals ring
    rw [hvel, reduced_solve_iff mu t gamma d p u hm hv]
  simp only [SolvesModalPressureLoad]
  rw [sampledCurrent_symbol mode hy hz, modalDivergence_symbol mode hy hz,
    sampledMomentum_symbol mode hy hz, pressureGradient_symbol mode hy hz, cellSample_zero_iff,
    (faceSample_injective mode).eq_iff]
  change (modalDivergence d i = 0 ∧
    (mu : ℂ) • u - (t : ℂ) • transferTranspose h b c i = pressureGradient d p) ↔ _
  rw [he]
  have hphi := potential_iff h b c d sigma u phi hh hd hs
  constructor
  · rintro ⟨hcharge, hmom⟩
    have hu := (ht hcharge).mp hmom
    have hp := hphi.mp hcharge
    rw [hu] at hp
    exact ⟨hu, by simpa [pressureVelocity, xVector] using hp⟩
  · rintro ⟨hu, hp⟩
    have hcharge : electricOutflow h d i = 0 := hphi.mpr (by simp [hu, hp, pressureVelocity, xVector])
    exact ⟨hcharge, (ht hcharge).mpr hu⟩

private theorem modalSchur_action (mu t gamma d : ℝ) (p : ℂ) :
    -modalDivergence d (pressureVelocity mu t gamma d p) = (pressureSchur mu t gamma d : ℂ) * p := by
  rw [pressureSchur_value]
  simp only [modalDivergence, pressureVelocity, xVector, Matrix.cons_val_zero,
    Complex.ofReal_div, Complex.ofReal_pow]
  rw [← mul_div_assoc, neg_div', show -(Complex.I * (d : ℂ) * (Complex.I * (d : ℂ) * p)) =
    (d : ℂ) ^ 2 * p by linear_combination -(d : ℂ) ^ 2 * p * Complex.I_sq]
  ring

/-- Take negative divergence of any solution of the two sampled rows on this mode. -/
theorem sampled_pressureSchur_apply (mode : Mode) (hy : mode.halfShift 1 = 1)
    (hz : mode.halfShift 2 = 1) (h rho t nu b : ℝ) (sigma : Vec3 ℝ)
    (p : ℂ) (u : Vec3 ℂ) (phi : ℂ) (hh : h ≠ 0) (hd : mode.derivative h 0 ≠ 0)
    (hs : sigma 0 ≠ 0)
    (hm : inertia h rho t nu (mode.derivative h 0) ≠ 0)
    (hv : inertia h rho t nu (mode.derivative h 0) +
      t * dragCoefficient h b (mode.factors 0) (sigma 1) ≠ 0)
    (hsolve : SolvesModalPressureLoad mode h rho t nu b sigma p u phi) :
    -divergence h (mode.faceSample u) = mode.cellSample
      ((pressureSchur (inertia h rho t nu (mode.derivative h 0)) t
        (dragCoefficient h b (mode.factors 0) (sigma 1)) (mode.derivative h 0) : ℂ) * p) := by
  obtain ⟨rfl, _⟩ := (sampled_pressure_solve_iff mode hy hz h rho t nu b sigma p u phi hh hd hs hm hv).mp hsolve
  rw [modalDivergence_symbol mode hy hz, ← modalSchur_action]
  funext n
  simp [Mode.cellSample]

/-- For physical positive parameters, compare the sampled responses to the same unit
pressure amplitude with and without the field. The origin has unit cell phase. -/
theorem sampled_pressureSchur_ratio (mode : Mode) (hy : mode.halfShift 1 = 1)
    (hz : mode.halfShift 2 = 1) (h rho t nu b : ℝ) (sigma : Vec3 ℝ)
    (u u₀ : Vec3 ℂ) (phi phi₀ : ℂ) (hh : 0 < h) (hr : 0 < rho) (ht : 0 ≤ t) (hn : 0 ≤ nu)
    (hs : ∀ a, 0 < sigma a) (hd : mode.derivative h 0 ≠ 0)
    (hfield : SolvesModalPressureLoad mode h rho t nu b sigma 1 u phi)
    (hzero : SolvesModalPressureLoad mode h rho t nu 0 sigma 1 u₀ phi₀) :
    ((-divergence h (mode.faceSample u)) 0).re / ((-divergence h (mode.faceSample u₀)) 0).re =
      1 / (1 + (t * sigma 1 * b ^ 2 / rho) * (mode.factors 0) ^ 2 /
        (1 + t * nu * (mode.derivative h 0) ^ 2)) := by
  have hm : 0 < inertia h rho t nu (mode.derivative h 0) := by unfold inertia; positivity
  have hsy := (hs 1).le
  have hg : 0 ≤ dragCoefficient h b (mode.factors 0) (sigma 1) := by unfold dragCoefficient; positivity
  have hv : 0 < inertia h rho t nu (mode.derivative h 0) +
      t * dragCoefficient h b (mode.factors 0) (sigma 1) := by positivity
  have hv₀ : inertia h rho t nu (mode.derivative h 0) +
      t * dragCoefficient h 0 (mode.factors 0) (sigma 1) ≠ 0 := by simpa [dragCoefficient] using hm.ne'
  rw [sampled_pressureSchur_apply mode hy hz h rho t nu b sigma 1 u phi hh.ne' hd (hs 0).ne' hm.ne' hv.ne' hfield,
    sampled_pressureSchur_apply mode hy hz h rho t nu 0 sigma 1 u₀ phi₀ hh.ne' hd (hs 0).ne' hm.ne' hv₀ hzero]
  simpa [Mode.cellSample, dragCoefficient] using
    pressureSchur_ratio h rho t nu b (mode.factors 0) (mode.derivative h 0) (sigma 1) hh hr ht hn hsy hd

/-- At Nyquist the midpoint factors kill the current, while the pressure gradient and
pressure response to a nonzero load remain nonzero. The latter is the zero-field response. -/
theorem sampled_pressureSchur_nyquist (mode : Mode) (hy : mode.halfShift 1 = 1)
    (hz : mode.halfShift 2 = 1) (h rho t nu b : ℝ) (sigma : Vec3 ℝ)
    (p : ℂ) (u u₀ : Vec3 ℂ) (phi phi₀ : ℂ) (hh : h ≠ 0) (hs : sigma 0 ≠ 0)
    (hm : inertia h rho t nu (mode.derivative h 0) ≠ 0)
    (hny : mode.halfShift 0 = Complex.I ∨ mode.halfShift 0 = -Complex.I)
    (hsolve : SolvesModalPressureLoad mode h rho t nu b sigma p u phi)
    (hzero : SolvesModalPressureLoad mode h rho t nu 0 sigma p u₀ phi₀) :
    sampledCurrent h b sigma (mode.faceSample u) (mode.cellSample phi) = 0 ∧
      -divergence h (mode.faceSample u) = -divergence h (mode.faceSample u₀) ∧
      (p ≠ 0 → gradient h (mode.cellSample p) ≠ 0 ∧ -divergence h (mode.faceSample u) ≠ 0) := by
  have hc : mode.factors 0 = 0 := by
    rcases hny with hny | hny <;> simp [Mode.factors, hny]
  have hd : mode.derivative h 0 ≠ 0 := by
    rcases hny with hny | hny <;> simp [Mode.derivative, hny, hh]
  have hv : inertia h rho t nu (mode.derivative h 0) +
      t * dragCoefficient h b (mode.factors 0) (sigma 1) ≠ 0 := by simpa [dragCoefficient, hc] using hm
  obtain ⟨_, hp⟩ := (sampled_pressure_solve_iff mode hy hz h rho t nu b sigma p u phi hh hd hs hm hv).mp hsolve
  have haction := sampled_pressureSchur_apply mode hy hz h rho t nu b sigma p u phi hh hd hs hm hv hsolve
  rw [pressureSchur_nyquist_mode mode _ t h b (sigma 1) hny] at haction
  have hgamma₀ : dragCoefficient h 0 (mode.factors 0) (sigma 1) = 0 := by simp [dragCoefficient]
  have hv₀ : inertia h rho t nu (mode.derivative h 0) +
      t * dragCoefficient h 0 (mode.factors 0) (sigma 1) ≠ 0 := by simpa [hgamma₀] using hm
  have haction₀ := sampled_pressureSchur_apply mode hy hz h rho t nu 0 sigma p u₀ phi₀ hh hd hs hm hv₀ hzero
  rw [hgamma₀] at haction₀
  refine ⟨?_, haction.trans haction₀.symm, ?_⟩
  · rw [sampledCurrent_symbol mode hy hz, hp, hc]
    funext a n
    fin_cases a <;> simp [Mode.faceSample, current, electricDrop, pressureGradient, xVector, transfer_components]
  · intro hp
    constructor
    · rw [pressureGradient_symbol mode hy hz]
      intro hz'
      have hh' : mode.faceSample (pressureGradient (mode.derivative h 0) p) = mode.faceSample 0 := by
        rw [hz']
        funext a n
        simp [Mode.faceSample]
      have hzero := congrFun ((faceSample_injective mode) hh') 0
      simp [pressureGradient, xVector, Complex.I_ne_zero, hd, hp, mul_eq_zero] at hzero
    · rw [haction, ne_eq, cellSample_zero_iff, pressureSchur_value]
      simp [hd, hm, hp, mul_eq_zero]

/-- The constant pressure mode gives zero gradient and every velocity mean has zero divergence. -/
theorem sampled_pressure_zero_wavevector (mode : Mode) (hy : mode.halfShift 1 = 1)
    (hz : mode.halfShift 2 = 1) (h : ℝ) (hd : mode.derivative h 0 = 0) (p : ℂ) (u : Vec3 ℂ) :
    gradient h (mode.cellSample p) = 0 ∧ divergence h (mode.faceSample u) = 0 := by
  rw [pressureGradient_symbol mode hy hz, modalDivergence_symbol mode hy hz, hd]
  constructor
  · funext a n
    fin_cases a <;> simp [Mode.faceSample, pressureGradient, xVector]
  · funext n
    simp [Mode.cellSample, modalDivergence]

end SampledPressure

section ThreeCell

open CenteredStencil

/-- A three-cell x row, repeated with any transverse periods. -/
abbrev Row := ZMod 3 → ℂ

def liftRow (p : Row) : CellSamples := fun n => p (n 0 : ZMod 3)

def liftFaces (u : Vec3 Row) : FaceSamples := fun a => liftRow (u a)

private theorem liftRow_step (p : Row) (n : Index) (a : Fin 3) (s : ℤ) :
    liftRow p (n + step a s) = p ((n 0 : ZMod 3) + if (0 : Fin 3) = a then (s : ZMod 3) else 0) := by
  by_cases ha : (0 : Fin 3) = a <;> simp [liftRow, step, ha]

theorem liftRow_x_period (p : Row) (n : Index) : liftRow p (n + step 0 3) = liftRow p n := by
  rw [liftRow_step]
  simp [liftRow, show (3 : ZMod 3) = 0 by decide]

theorem liftRow_transverse (p : Row) (n : Index) (a : Fin 3) (s : ℤ) (ha : a ≠ 0) :
    liftRow p (n + step a s) = liftRow p n := by
  rw [liftRow_step]
  simp [liftRow, Ne.symm ha]

def rowForward (h : ℝ) (p : Row) : Row := fun j => (p (j + 1) - p j) / (h : ℂ)

def rowBackward (h : ℝ) (u : Row) : Row := fun j => (u j - u (j - 1)) / (h : ℂ)

def incomingAverage (u : Row) : Row := fun j => (u j + u (j - 1)) / 2

def outgoingAverage (u : Row) : Row := fun j => (u j + u (j + 1)) / 2

def MeanFree (u : Row) : Prop := u 0 + u 1 + u 2 = 0

private theorem zmod_three_shifts :
    (0 : ZMod 3) - 1 = 2 ∧ (1 : ZMod 3) - 1 = 0 ∧ (2 : ZMod 3) - 1 = 1 ∧
      (0 : ZMod 3) + 1 = 1 ∧ (1 : ZMod 3) + 1 = 2 ∧ (2 : ZMod 3) + 1 = 0 := by
  decide

theorem row_gradient_symbol (h : ℝ) (p : Row) :
    gradient h (liftRow p) = liftFaces (xVector (rowForward h p)) := by
  funext a n
  fin_cases a <;> simp [gradient, liftFaces, liftRow, step, rowForward, xVector]

theorem row_divergence_symbol (h : ℝ) (u : Vec3 Row) :
    divergence h (liftFaces u) = liftRow (rowBackward h (u 0)) := by
  funext n
  simp [divergence, Fin.sum_univ_three, liftFaces, liftRow, step, rowBackward, sub_eq_add_neg]

/-- The x return uses the outgoing midpoint, whereas the y motional field of a
longitudinal velocity uses the incoming midpoint. Transverse shifts leave a row unchanged. -/
theorem row_motional_symbol (b : ℝ) (u : Vec3 Row) :
    motionalField (zField b) (liftFaces u) =
      liftFaces ![(b : ℂ) • outgoingAverage (u 1), -(b : ℂ) • incomingAverage (u 0), 0] := by
  funext a n
  fin_cases a <;>
    simp [motionalField, reconstructAtFace, cellToFace, faceToCell, liftFaces, step,
      liftRow, outgoingAverage, incomingAverage, zField, complexify, cross_apply, Matrix.cons_val,
      smul_eq_mul, sub_eq_add_neg]
  all_goals ring

theorem row_forward_meanFree (h : ℝ) (p : Row) : MeanFree (rowForward h p) := by
  obtain ⟨_, _, _, h0, h1, h2⟩ := zmod_three_shifts
  simp only [MeanFree, rowForward, h0, h1, h2]
  ring

private theorem row_index_cases (j : ZMod 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem row_midpoint_roundTrip (u : Row) (hu : MeanFree u) :
    outgoingAverage (incomingAverage u) = (1 / 4 : ℂ) • u := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := zmod_three_shifts
  unfold MeanFree at hu
  funext j
  rcases row_index_cases j with rfl | rfl | rfl <;>
    simp only [incomingAverage, outgoingAverage, Pi.smul_apply, smul_eq_mul, h0, h1, h2, h3, h4, h5] <;>
    linear_combination hu / 4

/-- On the longitudinal slice the zero potential is already an exact electric solve.
The current runs entirely along y and the paired Lorentz return gives positive x drag. -/
theorem row_longitudinal_drag (h b : ℝ) (sigma : Vec3 ℝ) (u : Row) (hu : MeanFree u) :
    let velocity := liftFaces (xVector u)
    let i := sampledCurrent h b sigma velocity 0
    divergence h i = 0 ∧
      -(h : ℂ) • lorentzReturn (zField b) i =
        liftFaces (xVector (((sigma 1 * h ^ 3 * b ^ 2 / 4 : ℝ) : ℂ) • u)) := by
  dsimp only
  have hCurrent : sampledCurrent h b sigma (liftFaces (xVector u)) 0 =
      liftFaces ![0, ((-(h ^ 2 * sigma 1 * b) : ℝ) : ℂ) • incomingAverage u, 0] := by
    unfold sampledCurrent
    conv_lhs => ext a n; rw [row_motional_symbol]
    funext a n
    fin_cases a <;> simp [gradient, xVector, liftFaces, liftRow, outgoingAverage, incomingAverage]
    all_goals ring
  rw [hCurrent, row_divergence_symbol, lorentzReturn_eq_motionalField, row_motional_symbol]
  constructor
  · funext n
    simp [liftRow, rowBackward]
  · have hAverage (k : ℂ) : outgoingAverage (k • incomingAverage u) =
        k • outgoingAverage (incomingAverage u) := by
      funext j
      simp [outgoingAverage, Pi.smul_apply, smul_eq_mul]
      ring
    funext a n
    fin_cases a
    · change -(h : ℂ) * ((b : ℂ) *
          outgoingAverage (((-(h ^ 2 * sigma 1 * b) : ℝ) : ℂ) • incomingAverage u) (n 0 : ZMod 3)) =
        (sigma 1 * h ^ 3 * b ^ 2 / 4 : ℝ) * u (n 0 : ZMod 3)
      rw [hAverage, row_midpoint_roundTrip u hu]
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat, Complex.ofReal_neg]
      ring
    · simp [xVector, liftFaces, liftRow, incomingAverage]
    · simp [xVector, liftFaces, liftRow]

private theorem row_backward_forward (h : ℝ) (p : Row) (hh : h ≠ 0) (hp : MeanFree p) :
    -rowBackward h (rowForward h p) = ((3 / h ^ 2 : ℝ) : ℂ) • p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := zmod_three_shifts
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  unfold MeanFree at hp
  funext j
  rcases row_index_cases j with rfl | rfl | rfl <;>
    simp only [Pi.neg_apply, rowBackward, rowForward, Pi.smul_apply, smul_eq_mul, h0, h1, h2,
      h3, h4, h5, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] <;>
    field_simp [hh'] <;> linear_combination -hp

theorem row_laplacian_symbol (h : ℝ) (p : Row) (hh : h ≠ 0) (hp : MeanFree p) :
    positiveLaplacian h (liftRow p) = liftRow (((3 / h ^ 2 : ℝ) : ℂ) • p) := by
  rw [positiveLaplacian, row_gradient_symbol, row_divergence_symbol]
  exact congrArg liftRow (row_backward_forward h p hh hp)

def rowInertia (h rho t nu : ℝ) : ℝ := rho * h ^ 3 * (1 + t * nu * (3 / h ^ 2))

def rowDrag (h b sigmaY : ℝ) : ℝ := sigmaY * h ^ 3 * b ^ 2 / 4

theorem row_inertia_symbol (h rho t nu : ℝ) (u : Row) (hh : h ≠ 0) (hu : MeanFree u) :
    sampledInertia h rho t nu (liftFaces (xVector u)) =
      liftFaces (xVector ((rowInertia h rho t nu : ℂ) • u)) := by
  funext a n
  fin_cases a
  · change (rho * h ^ 3 : ℝ) * (liftRow u n + (t * nu : ℝ) * positiveLaplacian h (liftRow u) n) =
      (rowInertia h rho t nu : ℂ) * liftRow u n
    rw [row_laplacian_symbol h u hh hu]
    simp [liftRow, rowInertia, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [sampledInertia, xVector, liftFaces, liftRow, positiveLaplacian, divergence, gradient]
  · simp [sampledInertia, xVector, liftFaces, liftRow, positiveLaplacian, divergence, gradient]

private theorem meanFree_smul (s : ℂ) (u : Row) (hu : MeanFree u) : MeanFree (s • u) := by
  simp only [MeanFree, Pi.smul_apply, smul_eq_mul, ← mul_add] at hu ⊢
  rw [hu, mul_zero]

def rowPressureVelocity (h rho t nu b sigmaY : ℝ) (p : Row) : Row :=
  ((rowInertia h rho t nu + t * rowDrag h b sigmaY : ℝ) : ℂ)⁻¹ • rowForward h p

/-- These sampled fields solve the electric and momentum rows for the gradient load.
This inverse application precedes enforcement of the independent pressure constraint. -/
theorem row_pressure_velocity_solves (h rho t nu b : ℝ) (sigma : Vec3 ℝ) (p : Row)
    (hh : h ≠ 0) (hv : rowInertia h rho t nu + t * rowDrag h b (sigma 1) ≠ 0) :
    let u := liftFaces (xVector (rowPressureVelocity h rho t nu b (sigma 1) p))
    let i := sampledCurrent h b sigma u 0
    divergence h i = 0 ∧ sampledMomentum h rho t nu b u i = gradient h (liftRow p) := by
  dsimp only
  let v := rowPressureVelocity h rho t nu b (sigma 1) p
  have hm : MeanFree v := meanFree_smul _ _ (row_forward_meanFree h p)
  obtain ⟨hi, hf⟩ := row_longitudinal_drag h b sigma v hm
  change divergence h (sampledCurrent h b sigma (liftFaces (xVector v)) 0) = 0 ∧ _
  refine ⟨hi, ?_⟩
  change sampledMomentum h rho t nu b (liftFaces (xVector v))
    (sampledCurrent h b sigma (liftFaces (xVector v)) 0) = _
  rw [sampledMomentum, sub_eq_add_neg, ← smul_neg, ← neg_smul, hf,
    row_inertia_symbol h rho t nu v hh hm, row_gradient_symbol]
  funext a n
  fin_cases a
  · have hv' : ((rowInertia h rho t nu + t * rowDrag h b (sigma 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hv
    change (rowInertia h rho t nu : ℂ) * liftRow v n +
      (t : ℂ) * ((rowDrag h b (sigma 1) : ℂ) * liftRow v n) = liftRow (rowForward h p) n
    rw [← mul_assoc, ← add_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    change ((rowInertia h rho t nu + t * rowDrag h b (sigma 1) : ℝ) : ℂ) *
      (((rowInertia h rho t nu + t * rowDrag h b (sigma 1) : ℝ) : ℂ)⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hv', one_mul]
    rfl
  · simp [xVector, liftFaces, liftRow]
  · simp [xVector, liftFaces, liftRow]

def rowPressureSchur (h rho t nu b sigmaY : ℝ) (p : Row) : CellSamples :=
  -divergence h (liftFaces (xVector (rowPressureVelocity h rho t nu b sigmaY p)))

def rowSchurEigenvalue (h rho t nu b sigmaY : ℝ) : ℝ :=
  (3 / h ^ 2) / (rowInertia h rho t nu + t * rowDrag h b sigmaY)

theorem row_pressureSchur_apply (h rho t nu b sigmaY : ℝ) (p : Row) (hh : h ≠ 0)
    (hp : MeanFree p) : rowPressureSchur h rho t nu b sigmaY p =
      liftRow ((rowSchurEigenvalue h rho t nu b sigmaY : ℂ) • p) := by
  rw [rowPressureSchur, row_divergence_symbol]
  have he := row_backward_forward h p hh hp
  funext n
  let j : ZMod 3 := n 0
  have hj := congrFun he j
  simp only [rowBackward, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hj
  simp only [rowPressureVelocity, rowSchurEigenvalue, liftRow, Pi.neg_apply, rowBackward,
    xVector, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, Complex.ofReal_div]
  calc
    _ = -((rowForward h p j - rowForward h p (j - 1)) / (h : ℂ)) *
        ((rowInertia h rho t nu + t * rowDrag h b sigmaY : ℝ) : ℂ)⁻¹ := by ring
    _ = _ := by rw [hj, Complex.ofReal_div]; ring

theorem row_pressureSchur_ratio (h rho t nu b sigmaY : ℝ)
    (hh : 0 < h) (hr : 0 < rho) (ht : 0 ≤ t) (hn : 0 ≤ nu) (hs : 0 ≤ sigmaY) :
    rowSchurEigenvalue h rho t nu b sigmaY / rowSchurEigenvalue h rho t nu 0 sigmaY =
      rowInertia h rho t nu / (rowInertia h rho t nu + t * rowDrag h b sigmaY) := by
  have hm : 0 < rowInertia h rho t nu := by unfold rowInertia; positivity
  have hd : 0 ≤ rowDrag h b sigmaY := by unfold rowDrag; positivity
  have hv : 0 < rowInertia h rho t nu + t * rowDrag h b sigmaY := by positivity
  have hz : rowDrag h 0 sigmaY = 0 := by simp [rowDrag]
  unfold rowSchurEigenvalue
  rw [hz, mul_zero, add_zero]
  field_simp [hh.ne', hm.ne', hv.ne']

/-- An explicit mean-free pressure with longitudinal face gradient `(1, -1, 0)`. -/
def witnessPressure (h : ℝ) : Row := ![-(h / 3 : ℝ), (2 * h / 3 : ℝ), -(h / 3 : ℝ)]

theorem witness_gradient (h : ℝ) (hh : h ≠ 0) :
    MeanFree (witnessPressure h) ∧ rowForward h (witnessPressure h) = ![1, -1, 0] ∧
      rowForward h (witnessPressure h) ≠ 0 := by
  obtain ⟨_, _, _, h0, h1, h2⟩ := zmod_three_shifts
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hg : rowForward h (witnessPressure h) = ![1, -1, 0] := by
    funext j
    rcases row_index_cases j with rfl | rfl | rfl <;>
      simp [rowForward, witnessPressure, h0, h1, h2, Matrix.cons_val]
    all_goals field_simp [hh']
    all_goals ring
  refine ⟨?_, hg, ?_⟩
  · simp [MeanFree, witnessPressure, Matrix.cons_val]; ring
  · rw [hg]
    intro hz
    have hz0 := congrFun hz 0
    exact one_ne_zero hz0

/-- The two contrast-matched examples have the same maximum on x faces and the same
minimum on z faces. The y conductance is the parameter that affects the pressure solve. -/
def contrastWeights (kappa wy : ℝ) : Vec3 ℝ := ![kappa, wy, 1]

theorem contrastWeights_range (kappa wy : ℝ) (hy : 1 ≤ wy) (hk : wy ≤ kappa) :
    contrastWeights kappa wy 0 = kappa ∧ contrastWeights kappa wy 2 = 1 ∧
      ∀ a, 1 ≤ contrastWeights kappa wy a ∧ contrastWeights kappa wy a ≤ kappa := by
  refine ⟨rfl, rfl, fun a => ?_⟩
  fin_cases a <;> simp [contrastWeights, Matrix.cons_val, hy, hk, hy.trans hk]

/-- Doubled cell coordinates put the three staggered face orientations on disjoint
parity classes of the same scalar sampling lattice. -/
def faceSite (n : Index) (a : Fin 3) : Index := fun j => 2 * n j + step a 1 j

def sampledScalar (h : ℝ) (w : Vec3 ℝ) (site : Index) : ℝ :=
  if site 0 % 2 = 1 then w 0 / h else if site 1 % 2 = 1 then w 1 / h else w 2 / h

theorem scalar_face_conductance (h : ℝ) (w : Vec3 ℝ) (hh : h ≠ 0) (n : Index) (a : Fin 3) :
    h * sampledScalar h w (faceSite n a) = w a := by
  have even (k : ℤ) : (2 * k) % 2 = 0 := by omega
  have odd (k : ℤ) : (2 * k + 1) % 2 = 1 := by omega
  fin_cases a <;> simp [sampledScalar, faceSite, step, even, odd]
  all_goals field_simp [hh]

/-- In conductance units the longitudinal drag eigenvalue is `h² W_y B²/4`. -/
theorem conductance_pressure_ratio (h rho t nu b wy : ℝ)
    (hh : 0 < h) (hr : 0 < rho) (ht : 0 ≤ t) (hn : 0 ≤ nu) (hw : 0 ≤ wy) :
    rowSchurEigenvalue h rho t nu b (wy / h) / rowSchurEigenvalue h rho t nu 0 (wy / h) =
      rowInertia h rho t nu / (rowInertia h rho t nu + t * h ^ 2 * wy * b ^ 2 / 4) := by
  rw [row_pressureSchur_ratio h rho t nu b (wy / h) hh hr ht hn (div_nonneg hw hh.le)]
  have hd : t * rowDrag h b (wy / h) = t * h ^ 2 * wy * b ^ 2 / 4 := by
    unfold rowDrag
    field_simp [hh.ne']
  rw [hd]

/-- With unit spacing, density, step, and field and zero viscosity, face conductances
`(κ,1,1)` and `(κ,κ,1)` give these two pressure ratios at the same scalar contrast. -/
theorem equal_contrast_distinct_ratios (kappa : ℝ) (hk : 1 ≤ kappa) :
    rowSchurEigenvalue 1 1 1 0 1 (contrastWeights kappa 1 1) /
        rowSchurEigenvalue 1 1 1 0 0 (contrastWeights kappa 1 1) = 4 / 5 ∧
    rowSchurEigenvalue 1 1 1 0 1 (contrastWeights kappa kappa 1) /
        rowSchurEigenvalue 1 1 1 0 0 (contrastWeights kappa kappa 1) = 1 / (1 + kappa / 4) := by
  change (rowSchurEigenvalue 1 1 1 0 1 1 / rowSchurEigenvalue 1 1 1 0 0 1 = 4 / 5) ∧
    rowSchurEigenvalue 1 1 1 0 1 kappa / rowSchurEigenvalue 1 1 1 0 0 kappa = 1 / (1 + kappa / 4)
  constructor
  · rw [row_pressureSchur_ratio 1 1 1 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num [rowInertia, rowDrag]
  · rw [row_pressureSchur_ratio 1 1 1 0 1 kappa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith)]
    norm_num [rowInertia, rowDrag]

theorem equal_contrast_strict_gap (kappa : ℝ) (hk : 1 < kappa) :
    rowSchurEigenvalue 1 1 1 0 1 (contrastWeights kappa kappa 1) /
        rowSchurEigenvalue 1 1 1 0 0 (contrastWeights kappa kappa 1) <
      rowSchurEigenvalue 1 1 1 0 1 (contrastWeights kappa 1 1) /
        rowSchurEigenvalue 1 1 1 0 0 (contrastWeights kappa 1 1) := by
  obtain ⟨hl, hh⟩ := equal_contrast_distinct_ratios kappa hk.le
  rw [hl, hh]
  have h : 0 < kappa := zero_lt_one.trans hk
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

theorem contrast_pressure_ratio_arbitrarily_small (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ kappa : ℝ, 1 ≤ kappa ∧
      rowSchurEigenvalue 1 1 1 0 1 (contrastWeights kappa 1 1) /
        rowSchurEigenvalue 1 1 1 0 0 (contrastWeights kappa 1 1) = 4 / 5 ∧
      rowSchurEigenvalue 1 1 1 0 1 (contrastWeights kappa kappa 1) /
        rowSchurEigenvalue 1 1 1 0 0 (contrastWeights kappa kappa 1) < epsilon := by
  let kappa := 1 + 4 / epsilon
  have hk : 1 ≤ kappa := by dsimp [kappa]; linarith [div_pos (show 0 < (4 : ℝ) by norm_num) he]
  obtain ⟨hl, hh⟩ := equal_contrast_distinct_ratios kappa hk
  refine ⟨kappa, hk, hl, hh ▸ ?_⟩
  apply (div_lt_iff₀ (by dsimp [kappa]; positivity)).mpr
  dsimp [kappa]
  field_simp [he.ne']
  nlinarith

/-- Even uniform conductivity loses every positive lower comparison factor for the
zero-field pressure model as the imposed field grows. -/
theorem stiff_field_pressure_ratio_eventually (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ b : ℝ, cutoff ≤ b →
      rowSchurEigenvalue 1 1 1 0 b 1 / rowSchurEigenvalue 1 1 1 0 0 1 < epsilon := by
  have hp : 0 < 4 / epsilon := by positivity
  let cutoff := Real.sqrt (4 / epsilon)
  have hc : 0 < cutoff := Real.sqrt_pos_of_pos hp
  refine ⟨cutoff, hc, fun b hb => ?_⟩
  have hB : 0 < b := hc.trans_le hb
  have hs : 4 / epsilon ≤ b ^ 2 := by
    rw [← Real.sq_sqrt hp.le]
    exact pow_le_pow_left₀ hc.le hb _
  rw [row_pressureSchur_ratio 1 1 1 0 b 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num [rowInertia, rowDrag]
  rw [← one_div]
  apply (div_lt_iff₀ (by positivity)).mpr
  calc
    1 < epsilon * (1 + (4 / epsilon) / 4) := by
      field_simp [he.ne']
      nlinarith
    _ ≤ epsilon * (1 + b ^ 2 / 4) := by gcongr

theorem stiff_field_pressure_ratio_arbitrarily_small (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ b : ℝ, 0 < b ∧
      rowSchurEigenvalue 1 1 1 0 b 1 / rowSchurEigenvalue 1 1 1 0 0 1 < epsilon := by
  obtain ⟨b, hb, h⟩ := stiff_field_pressure_ratio_eventually epsilon he
  exact ⟨b, hb, h b le_rfl⟩

end ThreeCell

section Pullback

variable {Joint Pressure : Type*} [Fintype Joint] [Fintype Pressure]

/-- The pressure form induced by a fixed joint inverse approximation `C`. -/
def pressurePullback (B : Matrix Pressure Joint ℝ) (C : Matrix Joint Joint ℝ) :
    Matrix Pressure Pressure ℝ := B * C * Bᵀ

theorem pressurePullback_form (B : Matrix Pressure Joint ℝ) (C : Matrix Joint Joint ℝ)
    (p : Pressure → ℝ) :
    p ⬝ᵥ (pressurePullback B C *ᵥ p) = (Bᵀ *ᵥ p) ⬝ᵥ (C *ᵥ (Bᵀ *ᵥ p)) := by
  rw [pressurePullback, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, ← mulVec_mulVec]

/-- A fixed comparison with the exact joint inverse pulls back to a pressure comparison
with the same constants. This is a statement about the form of the pressure block. -/
theorem pressurePullback_bounds (B : Matrix Pressure Joint ℝ) (Hinv C : Matrix Joint Joint ℝ)
    (lo hi : ℝ) (p : Pressure → ℝ)
    (h : ∀ x, lo * (x ⬝ᵥ (Hinv *ᵥ x)) ≤ x ⬝ᵥ (C *ᵥ x) ∧
      x ⬝ᵥ (C *ᵥ x) ≤ hi * (x ⬝ᵥ (Hinv *ᵥ x))) :
    lo * (p ⬝ᵥ (pressurePullback B Hinv *ᵥ p)) ≤ p ⬝ᵥ (pressurePullback B C *ᵥ p) ∧
      p ⬝ᵥ (pressurePullback B C *ᵥ p) ≤ hi * (p ⬝ᵥ (pressurePullback B Hinv *ᵥ p)) := by
  simpa only [pressurePullback_form] using h (Bᵀ *ᵥ p)

end Pullback

end

end Max.MagneticPressure

/-- info: 'Max.MagneticPressure.transfer_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.transfer_pairing

/-- info: 'Max.MagneticPressure.pressureGradient_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.pressureGradient_adjoint

/-- info: 'Max.MagneticPressure.sampledCurrent_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.sampledCurrent_symbol

/-- info: 'Max.MagneticPressure.potential_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.potential_iff

/-- info: 'Max.MagneticPressure.nonzero_solenoidal_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.nonzero_solenoidal_witness

/-- info: 'Max.MagneticPressure.pressureSchur_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.pressureSchur_ratio

/-- info: 'Max.MagneticPressure.pressureSchur_nyquist_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.pressureSchur_nyquist_mode

/-- info: 'Max.MagneticPressure.sampledMomentum_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.sampledMomentum_symbol

/-- info: 'Max.MagneticPressure.sampled_pressure_solve_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.sampled_pressure_solve_iff

/-- info: 'Max.MagneticPressure.sampled_pressureSchur_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.sampled_pressureSchur_apply

/-- info: 'Max.MagneticPressure.sampled_pressureSchur_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.sampled_pressureSchur_ratio

/-- info: 'Max.MagneticPressure.sampled_pressureSchur_nyquist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.sampled_pressureSchur_nyquist

/-- info: 'Max.MagneticPressure.sampled_pressure_zero_wavevector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.sampled_pressure_zero_wavevector

/-- info: 'Max.MagneticPressure.row_pressure_velocity_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.row_pressure_velocity_solves

/-- info: 'Max.MagneticPressure.row_pressureSchur_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.row_pressureSchur_apply

/-- info: 'Max.MagneticPressure.witness_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.witness_gradient

/-- info: 'Max.MagneticPressure.scalar_face_conductance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.scalar_face_conductance

/-- info: 'Max.MagneticPressure.equal_contrast_distinct_ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.equal_contrast_distinct_ratios

/--
info: 'Max.MagneticPressure.contrast_pressure_ratio_arbitrarily_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Max.MagneticPressure.contrast_pressure_ratio_arbitrarily_small

/-- info: 'Max.MagneticPressure.stiff_field_pressure_ratio_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.stiff_field_pressure_ratio_eventually

/-- info: 'Max.MagneticPressure.pressurePullback_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MagneticPressure.pressurePullback_bounds
