import Max.BackwardEuler.ModalDamping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Periodic centered MAC stencils on one Fourier mode

The coordinate of a cell is its integer index `n`. A positively oriented face of axis `a`
is indexed by its tail cell `n`, at physical coordinate `n + e_a/2` in cell units. This is the
convention for physical phases and reconstruction. Integer lifts
allow the same neighbor formulas at the periodic seam and in the interior. The scalar reduction
uses `Max.ModalDamping` after deriving the symbols from these neighbor formulas.
-/

namespace Max.CenteredStencil

open ModalDamping Matrix
open scoped BigOperators Matrix

noncomputable section

abbrev Index := Vec3 ℤ
abbrev CellSamples := Index → ℂ
abbrev CellVectors := Index → Vec3 ℂ
abbrev FaceSamples := Fin 3 → Index → ℂ

/-- Integer displacement along a coordinate axis. -/
def step (a : Fin 3) (offset : ℤ) : Index := fun k => if k = a then offset else 0

private theorem step_add (a : Fin 3) (s t : ℤ) : step a (s + t) = step a s + step a t := by
  funext k
  by_cases hk : k = a <;> simp [step, hk]

/-- The two incident positive-normal faces of each component meet at cell `n`. -/
def faceToCell (u : FaceSamples) : CellVectors :=
  fun n a => (u a n + u a (n + step a (-1))) / 2

/-- The two cell vectors at the endpoints of the positive face `(k,n)`. -/
def cellToFace (w : CellVectors) (k : Fin 3) (n : Index) : Vec3 ℂ :=
  (2 : ℂ)⁻¹ • (w n + w (n + step k 1))

def reconstructAtFace (u : FaceSamples) (k : Fin 3) (n : Index) : Vec3 ℂ :=
  cellToFace (faceToCell u) k n

def gradient (spacing : ℝ) (p : CellSamples) : FaceSamples :=
  fun k n => (p (n + step k 1) - p n) / (spacing : ℂ)

def divergence (spacing : ℝ) (u : FaceSamples) : CellSamples :=
  fun n => ∑ a, (u a n - u a (n + step a (-1))) / (spacing : ℂ)

def motionalField (field : Vec3 ℝ) (u : FaceSamples) : FaceSamples :=
  fun k n => (reconstructAtFace u k n ⨯₃ complexify field) k

/-- Return the Lorentz force through the reverse neighbor averages. Gather incident current
components at each cell, apply `J × B` there, and average to each native force face. -/
def lorentzReturn (field : Vec3 ℝ) (j : FaceSamples) : FaceSamples :=
  fun k n => cellToFace (fun p => faceToCell j p ⨯₃ complexify field) k n k

theorem lorentzReturn_eq_motionalField (field : Vec3 ℝ) (j : FaceSamples) :
    lorentzReturn field j = motionalField field j := by
  funext k n
  simp only [lorentzReturn, motionalField, reconstructAtFace, cellToFace,
    LinearMap.map_smul₂, LinearMap.map_add₂]

/-- Unit half shifts and the root-of-unity condition for a rectangular periodic grid. -/
structure Mode where
  period : Vec3 ℕ
  period_pos : ∀ a, 0 < period a
  halfShift : Vec3 ℂ
  unit : ∀ a, Complex.normSq (halfShift a) = 1
  period_power : ∀ a, (halfShift a ^ 2) ^ period a = 1

namespace Mode

def angle (period : Vec3 ℕ) (frequency : Vec3 ℤ) (a : Fin 3) : ℝ :=
  2 * Real.pi * (frequency a : ℝ) / (period a : ℝ)

/-- The physical half shift `exp(i θ_a/2)` for integer periodic frequencies. The chosen
integer representative fixes the sign of the half shift. -/
def ofFrequency (period : Vec3 ℕ) (positive : ∀ a, 0 < period a)
    (frequency : Vec3 ℤ) : Mode where
  period := period
  period_pos := positive
  halfShift a := Complex.exp ((angle period frequency a / 2 : ℝ) * Complex.I)
  unit a := by
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simpa only [pow_two] using Real.cos_sq_add_sin_sq (angle period frequency a / 2)
  period_power a := by
    have hPeriod : (period a : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (positive a)
    rw [← Complex.exp_nat_mul _ 2, ← Complex.exp_nat_mul]
    convert Complex.exp_int_mul_two_pi_mul_I (frequency a) using 2
    push_cast [angle]
    field_simp

variable (m : Mode)

def factors : Vec3 ℝ := fun a => (m.halfShift a).re

theorem factors_ofFrequency (period : Vec3 ℕ) (positive : ∀ a, 0 < period a)
    (frequency : Vec3 ℤ) (a : Fin 3) :
    (ofFrequency period positive frequency).factors a = Real.cos (angle period frequency a / 2) :=
  Complex.exp_ofReal_mul_I_re _

private theorem halfShift_ne_zero (a : Fin 3) : m.halfShift a ≠ 0 := by
  intro h
  simpa [h] using m.unit a

private theorem halfShift_inv (a : Fin 3) : (m.halfShift a)⁻¹ = star (m.halfShift a) := by
  rw [Complex.inv_def, m.unit, inv_one, Complex.ofReal_one, mul_one, starRingEnd_apply]

private theorem halfShift_average (a : Fin 3) :
    (m.halfShift a + (m.halfShift a)⁻¹) / 2 = (m.factors a : ℂ) := by
  rw [m.halfShift_inv]
  exact (Complex.re_eq_add_conj _).symm

/-- The indexed cell phase. One cell step supplies the square of the physical half shift. -/
def cellPhase (n : Index) : ℂ := ∏ a, (m.halfShift a ^ 2) ^ n a

@[simp] theorem cellPhase_zero : m.cellPhase 0 = 1 := by
  simp [cellPhase]

theorem cellPhase_add (n p : Index) : m.cellPhase (n + p) = m.cellPhase n * m.cellPhase p := by
  simp only [cellPhase, Pi.add_apply, zpow_add₀ (pow_ne_zero _ (m.halfShift_ne_zero _)),
    Finset.prod_mul_distrib]

theorem cellPhase_step (n : Index) (a : Fin 3) (s : ℤ) :
    m.cellPhase (n + step a s) = m.cellPhase n * (m.halfShift a ^ 2) ^ s := by
  have hProd : m.cellPhase (step a s) = (m.halfShift a ^ 2) ^ s := by
    unfold cellPhase
    rw [Finset.prod_eq_single a]
    · simp [step]
    · intro b _ hb
      simp [step, hb]
    · simp
  rw [m.cellPhase_add, hProd]

def cellSample (p : ℂ) : CellSamples := fun n => m.cellPhase n * p

def cellVector (u : Vec3 ℂ) : CellVectors := fun n => m.cellPhase n • u

/-- Physical face amplitudes include the positive half shift on their own axis. -/
def faceSample (u : Vec3 ℂ) : FaceSamples := fun k n => m.cellPhase n * m.halfShift k * u k

theorem cellPhase_periodic (a : Fin 3) (n : Index) :
    m.cellPhase (n + step a (m.period a : ℤ)) = m.cellPhase n := by
  rw [m.cellPhase_step, zpow_natCast, m.period_power, mul_one]

theorem cellSample_periodic (p : ℂ) (a : Fin 3) (n : Index) :
    m.cellSample p (n + step a (m.period a : ℤ)) = m.cellSample p n := by
  simp only [cellSample, m.cellPhase_periodic]

theorem faceSample_periodic (u : Vec3 ℂ) (a k : Fin 3) (n : Index) :
    m.faceSample u k (n + step a (m.period a : ℤ)) = m.faceSample u k n := by
  simp only [faceSample, m.cellPhase_periodic]

/-- The incoming neighbor at axis index zero equals the positive face from the last axis cell. -/
theorem incoming_seam (u : Vec3 ℂ) (a k : Fin 3) (n : Index) :
    m.faceSample u k (n + step a (-1)) =
      m.faceSample u k (n + step a ((m.period a : ℤ) - 1)) := by
  rw [sub_eq_add_neg, add_comm (m.period a : ℤ), step_add, ← add_assoc,
    m.faceSample_periodic]

/-- The forward cell endpoint at the last axis index equals the cell at axis index zero. -/
theorem outgoing_seam (p : ℂ) (a : Fin 3) (n : Index) :
    m.cellSample p ((n + step a ((m.period a : ℤ) - 1)) + step a 1) = m.cellSample p n := by
  rw [add_assoc, ← step_add, sub_add_cancel, m.cellSample_periodic]

theorem faceToCell_symbol (u : Vec3 ℂ) :
    faceToCell (m.faceSample u) = m.cellVector (diagonalScale (complexify m.factors) u) := by
  funext n a
  simp only [faceToCell, faceSample, m.cellPhase_step, cellVector, Pi.smul_apply, smul_eq_mul,
    diagonalScale, complexify, Function.comp_apply, Complex.ofRealHom_eq_coe, zpow_neg, zpow_one]
  rw [← m.halfShift_average]
  field_simp [m.halfShift_ne_zero a]

theorem cellToFace_symbol (w : Vec3 ℂ) (k : Fin 3) (n : Index) :
    cellToFace (m.cellVector w) k n =
      (m.cellPhase n * m.halfShift k) • ((m.factors k : ℂ) • w) := by
  funext a
  simp only [cellToFace, cellVector, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    m.cellPhase_step, zpow_one]
  rw [← m.halfShift_average]
  field_simp [m.halfShift_ne_zero k]
  ring

/-- The multiplier for input component `a` at destination face `k` is `c_k c_a`. -/
theorem reconstruction_symbol (u : Vec3 ℂ) (k : Fin 3) (n : Index) :
    reconstructAtFace (m.faceSample u) k n =
      (m.cellPhase n * m.halfShift k) • reconstruct (complexify m.factors) u k := by
  rw [reconstructAtFace, m.faceToCell_symbol, m.cellToFace_symbol]
  rfl

/-- Modified MAC wavevector `2 sin(θ_a/2)/spacing`. -/
def derivative (spacing : ℝ) : Vec3 ℝ := fun a => 2 * (m.halfShift a).im / spacing

theorem derivative_ofFrequency (period : Vec3 ℕ) (positive : ∀ a, 0 < period a)
    (frequency : Vec3 ℤ) (spacing : ℝ) (a : Fin 3) :
    (ofFrequency period positive frequency).derivative spacing a =
      2 * Real.sin (angle period frequency a / 2) / spacing := by
  simp only [derivative, ofFrequency, Complex.exp_ofReal_mul_I_im]

private theorem halfShift_difference (spacing : ℝ) (a : Fin 3) :
    (m.halfShift a - (m.halfShift a)⁻¹) / (spacing : ℂ) =
      Complex.I * (m.derivative spacing a : ℂ) := by
  rw [m.halfShift_inv, ← starRingEnd_apply, Complex.sub_conj]
  simp only [derivative, Complex.ofReal_mul, Complex.ofReal_ofNat, div_eq_mul_inv, Complex.ofReal_inv]
  ring

theorem gradient_symbol (spacing : ℝ) (p : ℂ) :
    gradient spacing (m.cellSample p) =
      m.faceSample (fun a => Complex.I * (m.derivative spacing a : ℂ) * p) := by
  funext k n
  have hStep : m.halfShift k ^ 2 - 1 = m.halfShift k * (m.halfShift k - (m.halfShift k)⁻¹) := by
    rw [mul_sub, mul_inv_cancel₀ (m.halfShift_ne_zero k), pow_two]
  simp only [gradient, cellSample, faceSample, m.cellPhase_step, zpow_one]
  rw [← m.halfShift_difference]
  calc
    _ = m.cellPhase n * (m.halfShift k ^ 2 - 1) * p / (spacing : ℂ) := by ring
    _ = _ := by rw [hStep]; ring

theorem divergence_symbol (spacing : ℝ) (u : Vec3 ℂ) :
    divergence spacing (m.faceSample u) =
      m.cellSample (Complex.I * (complexify (m.derivative spacing) ⬝ᵥ u)) := by
  funext n
  simp only [divergence, faceSample, cellSample, m.cellPhase_step, zpow_neg, zpow_one,
    dotProduct, complexify, Function.comp_apply, Complex.ofRealHom_eq_coe, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hStep : (m.halfShift a ^ 2)⁻¹ * m.halfShift a = (m.halfShift a)⁻¹ := by
    rw [pow_two, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (m.halfShift_ne_zero a), mul_one]
  rw [mul_assoc (m.cellPhase n) _ (m.halfShift a), hStep, ← mul_assoc Complex.I,
    ← m.halfShift_difference]
  ring

def derivativeLength (spacing : ℝ) : ℝ :=
  Real.sqrt (m.derivative spacing ⬝ᵥ m.derivative spacing)

def normal (spacing : ℝ) : Vec3 ℝ := fun a => m.derivative spacing a / m.derivativeLength spacing

theorem normal_unit (spacing : ℝ) (hLength : m.derivativeLength spacing ≠ 0) :
    m.normal spacing ⬝ᵥ m.normal spacing = 1 := by
  have hNormal : m.normal spacing = (m.derivativeLength spacing)⁻¹ • m.derivative spacing := by
    funext a
    simp [normal, div_eq_mul_inv, smul_eq_mul, mul_comm]
  have hSq : m.derivativeLength spacing ^ 2 = m.derivative spacing ⬝ᵥ m.derivative spacing := by
    apply Real.sq_sqrt
    exact Finset.sum_nonneg fun a _ => mul_self_nonneg (m.derivative spacing a)
  rw [hNormal, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hSq]
  field_simp

private theorem complexDerivative_eq (spacing : ℝ) (hLength : m.derivativeLength spacing ≠ 0) :
    complexify (m.derivative spacing) =
      (m.derivativeLength spacing : ℂ) • complexify (m.normal spacing) := by
  have hLengthC : (m.derivativeLength spacing : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLength
  funext k
  simp [complexify, normal, smul_eq_mul, mul_div_cancel₀, hLengthC]

/-- Recover the physical face amplitudes from samples at the origin. -/
def faceAmplitude (u : FaceSamples) : Vec3 ℂ := fun a => u a 0 / m.halfShift a

theorem faceAmplitude_faceSample (u : Vec3 ℂ) : m.faceAmplitude (m.faceSample u) = u := by
  funext a
  simp [faceAmplitude, faceSample, mul_div_cancel_left₀ (u a) (m.halfShift_ne_zero a)]

def potentialAmplitude (spacing : ℝ) (u : Vec3 ℂ) : ℂ :=
  (complexify (m.normal spacing) ⬝ᵥ u) / (Complex.I * (m.derivativeLength spacing : ℂ))

/-- On a single mode, subtract the centered gradient of its scalar modal potential. -/
def projectSamples (spacing : ℝ) (u : FaceSamples) : FaceSamples :=
  u - gradient spacing (m.cellSample (m.potentialAmplitude spacing (m.faceAmplitude u)))

theorem projectSamples_eq_corrected (spacing : ℝ) (u : Vec3 ℂ) :
    m.projectSamples spacing (m.faceSample u) =
      m.faceSample u - gradient spacing (m.cellSample (m.potentialAmplitude spacing u)) := by
  rw [projectSamples, m.faceAmplitude_faceSample]

theorem projection_symbol (spacing : ℝ) (u : Vec3 ℂ) :
    m.projectSamples spacing (m.faceSample u) =
      m.faceSample (project (complexify (m.normal spacing)) u) := by
  rw [m.projectSamples_eq_corrected, m.gradient_symbol, potentialAmplitude]
  funext k n
  have hGradient (r : ℂ) :
      Complex.I * (m.derivative spacing k : ℂ) *
        (r / (Complex.I * (m.derivativeLength spacing : ℂ))) =
      r * (m.normal spacing k : ℂ) := by
    simp only [normal, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, mul_inv_rev]
    calc
      _ = (Complex.I * Complex.I⁻¹) *
          (r * (m.derivative spacing k : ℂ) * (m.derivativeLength spacing : ℂ)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ Complex.I_ne_zero, one_mul, mul_assoc]
  simp only [faceSample, Pi.sub_apply, project, Pi.smul_apply, smul_eq_mul, hGradient,
    complexify, Function.comp_apply, Complex.ofRealHom_eq_coe]
  ring

theorem divergence_zero_iff (spacing : ℝ) (hLength : m.derivativeLength spacing ≠ 0)
    (u : Vec3 ℂ) : divergence spacing (m.faceSample u) = 0 ↔
      Solenoidal (complexify (m.normal spacing)) u := by
  have hLengthC : (m.derivativeLength spacing : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLength
  rw [m.divergence_symbol, m.complexDerivative_eq spacing hLength, smul_dotProduct, smul_eq_mul,
    Solenoidal]
  simp only [cellSample, funext_iff, Pi.zero_apply]
  constructor
  · intro h
    simpa [Complex.I_ne_zero, hLengthC] using h 0
  · intro h n
    simp [h]

private theorem faceSample_sub (u v : Vec3 ℂ) :
    m.faceSample (u - v) = m.faceSample u - m.faceSample v := by
  funext k n
  simp only [faceSample, Pi.sub_apply, mul_sub]

/-- Centered discrete divergence uniquely determines the scalar correction on a mode with
nonzero modified wavevector. -/
theorem corrected_divergence_zero_iff (spacing : ℝ) (hLength : m.derivativeLength spacing ≠ 0)
    (u : Vec3 ℂ) (p : ℂ) :
    divergence spacing (m.faceSample u - gradient spacing (m.cellSample p)) = 0 ↔
      p = m.potentialAmplitude spacing u := by
  have hUnit : complexify (m.normal spacing) ⬝ᵥ complexify (m.normal spacing) = 1 := by
    rw [complexify, ← Complex.ofRealHom.map_dotProduct, m.normal_unit spacing hLength, map_one]
  have hDen : Complex.I * (m.derivativeLength spacing : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hLength)
  have hGradient :
      (fun a => Complex.I * (m.derivative spacing a : ℂ) * p) =
        (Complex.I * (m.derivativeLength spacing : ℂ) * p) • complexify (m.normal spacing) := by
    calc
      _ = (Complex.I * p) • complexify (m.derivative spacing) := by
        funext a
        simp only [complexify, Function.comp_apply, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by
        rw [m.complexDerivative_eq spacing hLength, smul_smul]
        congr 1
        ring
  rw [m.gradient_symbol, hGradient, ← m.faceSample_sub, m.divergence_zero_iff spacing hLength,
    Solenoidal, dotProduct_sub, dotProduct_smul, hUnit, smul_eq_mul, mul_one, sub_eq_zero,
    potentialAmplitude, eq_div_iff hDen, mul_comm p, eq_comm]

theorem existsUnique_potential (spacing : ℝ) (hLength : m.derivativeLength spacing ≠ 0)
    (u : Vec3 ℂ) : ∃! p : ℂ,
      divergence spacing (m.faceSample u - gradient spacing (m.cellSample p)) = 0 :=
  ⟨m.potentialAmplitude spacing u, (m.corrected_divergence_zero_iff spacing hLength u _).mpr rfl,
    fun p hp => (m.corrected_divergence_zero_iff spacing hLength u p).mp hp⟩

theorem projectSamples_divergence_zero (spacing : ℝ) (hLength : m.derivativeLength spacing ≠ 0)
    (u : Vec3 ℂ) : divergence spacing (m.projectSamples spacing (m.faceSample u)) = 0 := by
  rw [m.projectSamples_eq_corrected, m.corrected_divergence_zero_iff spacing hLength]

theorem motional_symbol (field : Vec3 ℝ) (u : Vec3 ℂ) :
    motionalField field (m.faceSample u) =
      m.faceSample (motional (complexify m.factors) (complexify field) u) := by
  funext k n
  rw [motionalField, m.reconstruction_symbol, LinearMap.map_smul₂]
  rfl

private theorem faceSample_smul (r : ℂ) (u : Vec3 ℂ) :
    m.faceSample (r • u) = r • m.faceSample u := by
  funext k n
  simp only [faceSample, Pi.smul_apply, smul_eq_mul]
  ring

def currentSamples (spacing sigma : ℝ) (field : Vec3 ℝ) (u : FaceSamples) : FaceSamples :=
  (sigma : ℂ) • m.projectSamples spacing (motionalField field u)

def accelerationSamples (spacing sigma rho : ℝ) (field : Vec3 ℝ) (u : FaceSamples) :
    FaceSamples :=
  m.projectSamples spacing ((rho : ℂ)⁻¹ •
    lorentzReturn field (m.currentSamples spacing sigma field (m.projectSamples spacing u)))

theorem current_symbol (spacing sigma : ℝ) (field : Vec3 ℝ) (u : Vec3 ℂ) :
    m.currentSamples spacing sigma field (m.faceSample u) =
      m.faceSample (current (sigma : ℂ) (complexify (m.normal spacing))
        (complexify m.factors) (complexify field) u) := by
  rw [currentSamples, m.motional_symbol, m.projection_symbol, ← m.faceSample_smul]
  rfl

/-- The signed current in the same physical face convention as the native velocity. -/
theorem current_signed (spacing sigma : ℝ) (hLength : m.derivativeLength spacing ≠ 0)
    (field : Vec3 ℝ) (u : Vec3 ℂ) (hu : divergence spacing (m.faceSample u) = 0) :
    m.currentSamples spacing sigma field (m.faceSample u) =
      m.faceSample (((sigma * coefficient (m.normal spacing) m.factors field : ℝ) : ℂ) •
        (u ⨯₃ complexify (m.normal spacing))) := by
  rw [m.current_symbol, complex_current_eq sigma (m.normal_unit spacing hLength) _ _
    ((m.divergence_zero_iff spacing hLength u).mp hu)]

theorem acceleration_symbol (spacing sigma rho : ℝ) (field : Vec3 ℝ) (u : Vec3 ℂ) :
    m.accelerationSamples spacing sigma rho field (m.faceSample u) =
      m.faceSample (acceleration (sigma : ℂ) (rho : ℂ) (complexify (m.normal spacing))
        (complexify (m.normal spacing)) (complexify m.factors) (complexify field) u) := by
  rw [accelerationSamples, lorentzReturn_eq_motionalField, m.projection_symbol,
    m.current_symbol, m.motional_symbol, ← m.faceSample_smul, m.projection_symbol]
  rfl

/-- Matched pressure and electric projections give the scalar acceleration on each native
solenoidal polarization, including modes on which some midpoint averages are singular. -/
theorem acceleration_solenoidal (spacing sigma rho : ℝ) (hLength : m.derivativeLength spacing ≠ 0)
    (field : Vec3 ℝ) (u : Vec3 ℂ) (hu : divergence spacing (m.faceSample u) = 0) :
    m.accelerationSamples spacing sigma rho field (m.faceSample u) =
      ((-amplitudeRate sigma rho (m.normal spacing) m.factors field : ℝ) : ℂ) • m.faceSample u := by
  rw [m.acceleration_symbol, complex_acceleration_eq sigma rho (m.normal_unit spacing hLength),
    project_eq_self_of_solenoidal ((m.divergence_zero_iff spacing hLength u).mp hu), m.faceSample_smul]

/-- A Nyquist half shift annihilates its reconstruction column and destination row. -/
theorem nyquist_reconstruction_zero (a : Fin 3)
    (h : m.halfShift a = Complex.I ∨ m.halfShift a = -Complex.I) (u : Vec3 ℂ) (n : Index) :
    (∀ k, reconstructAtFace (m.faceSample u) k n a = 0) ∧
      reconstructAtFace (m.faceSample u) a n = 0 := by
  have hFactor : m.factors a = 0 := by rcases h with h | h <;> simp [factors, h]
  constructor
  · intro k
    simp [m.reconstruction_symbol, reconstruct, diagonalScale, complexify, hFactor]
  · simp [m.reconstruction_symbol, reconstruct, complexify, hFactor]

end Mode

private def twoCellNyquist : Mode where
  period := ![2, 1, 1]
  period_pos a := by fin_cases a <;> decide
  halfShift := ![Complex.I, 1, 1]
  unit a := by fin_cases a <;> simp [Matrix.cons_val]
  period_power a := by fin_cases a <;> norm_num [Matrix.cons_val, Complex.I_sq]

/-- The periodic incoming sample has the opposite sign from the outgoing sample at zero.
Replacing the positive-face phase with the indexed cell phase would give `1` at zero. -/
theorem signed_nyquist_seam :
    let u : Vec3 ℂ := fun _ => 1
    twoCellNyquist.faceSample u 0 0 = Complex.I ∧
      twoCellNyquist.faceSample u 0 (step 0 (-1)) = -Complex.I ∧
      twoCellNyquist.faceSample u 0 (step 0 1) = -Complex.I := by
  dsimp only
  have hPeriod : (twoCellNyquist.period 0 : ℤ) - 1 = 1 := by decide
  have hSeam := twoCellNyquist.incoming_seam (fun _ => 1) 0 0 0
  rw [hPeriod, zero_add, zero_add] at hSeam
  have hPhase : twoCellNyquist.cellPhase (step 0 1) = -1 := by
    simpa [twoCellNyquist, Matrix.cons_val, Complex.I_sq] using twoCellNyquist.cellPhase_step 0 0 1
  have hHalf : twoCellNyquist.halfShift 0 = Complex.I := rfl
  rw [hSeam]
  simp [Mode.faceSample, hPhase, hHalf]

end

end Max.CenteredStencil

/-- info: 'Max.CenteredStencil.Mode.ofFrequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CenteredStencil.Mode.ofFrequency

/-- info: 'Max.CenteredStencil.Mode.incoming_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CenteredStencil.Mode.incoming_seam

/-- info: 'Max.CenteredStencil.Mode.reconstruction_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CenteredStencil.Mode.reconstruction_symbol

/-- info: 'Max.CenteredStencil.Mode.existsUnique_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CenteredStencil.Mode.existsUnique_potential

/-- info: 'Max.CenteredStencil.Mode.current_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CenteredStencil.Mode.current_signed

/-- info: 'Max.CenteredStencil.Mode.acceleration_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CenteredStencil.Mode.acceleration_solenoidal

/-- info: 'Max.CenteredStencil.Mode.nyquist_reconstruction_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CenteredStencil.Mode.nyquist_reconstruction_zero

/-- info: 'Max.CenteredStencil.signed_nyquist_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CenteredStencil.signed_nyquist_seam
