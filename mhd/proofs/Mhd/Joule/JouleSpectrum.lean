import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact Joule symbols on a periodic MAC grid

The spectral model uses the constant-material, face-centered Fourier symbols of the periodic
discretization. The correspondence from the native gather, divergence, and charge solve to those
symbols is a separate obligation. The reflection section models the oriented tail indices as
cyclic coordinates and takes covariance on the preserved Fourier block as a hypothesis.
-/

namespace Mhd.JouleSpectrum

open scoped Matrix

section Polynomial

variable {R : Type*} [CommRing R]

/-- `rightCross b` acts on `u` by the cross product `u × b`. -/
def rightCross (b : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, b 2, -b 1; -b 2, 0, b 0; b 1, -b 0, 0]

/-- The denominator-free projection onto the plane perpendicular to `d`. -/
def clearedProjector (d : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  (d ⬝ᵥ d) • 1 - Matrix.vecMulVec d d

/-- The projection on both sides of the cross symbol selects the field component along `d`. -/
theorem cleared_projector_cross (d b : Fin 3 → R) :
    clearedProjector d * rightCross b * clearedProjector d =
      ((d ⬝ᵥ d) * (d ⬝ᵥ b)) • rightCross d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clearedProjector, rightCross, Matrix.mul_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The four-point transfer's effective magnetic field, given the half-angle cosines `a`. -/
def weightedField (a B : Fin 3 → R) : Fin 3 → R :=
  ![a 1 * a 2 * B 0, a 2 * a 0 * B 1, a 0 * a 1 * B 2]

theorem diagonal_cross_eq_weighted (a B : Fin 3 → R) :
    Matrix.diagonal a * rightCross B * Matrix.diagonal a = rightCross (weightedField a B) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [rightCross, weightedField] <;> ring

theorem right_cross_gram (d : Fin 3 → R) :
    (rightCross d)ᵀ * rightCross d = clearedProjector d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clearedProjector, rightCross, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
      Fin.sum_univ_three] <;> ring

end Polynomial

section Rates

variable {K : Type*} [Field K]

def solenoidalProjector (d : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  (d ⬝ᵥ d)⁻¹ • clearedProjector d

def compressedCross (d b : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  solenoidalProjector d * rightCross b * solenoidalProjector d

theorem compressed_cross_eq (d b : Fin 3 → K) (nonzero : d ⬝ᵥ d ≠ 0) :
    compressedCross d b = ((d ⬝ᵥ b) / (d ⬝ᵥ d)) • rightCross d := by
  simp only [compressedCross, solenoidalProjector, Matrix.smul_mul, Matrix.mul_smul,
    cleared_projector_cross, smul_smul]
  congr 1
  field_simp

/-- Loss on a nonzero mode, divided by the constant material factor `σ / ρ`. -/
def normalizedRate (direction field : Fin 3 → K) : K :=
  (direction ⬝ᵥ field) ^ 2 / (direction ⬝ᵥ direction)

theorem normalized_rate_eq_zero_iff (d b : Fin 3 → K) (nonzero : d ⬝ᵥ d ≠ 0) :
    normalizedRate d b = 0 ↔ d ⬝ᵥ b = 0 := by
  simp [normalizedRate, div_eq_zero_iff, nonzero]

/-- With real symbol coefficients, the normalized loss acts by the same scalar on every
solenoidal polarization. The transpose is the adjoint of the real cross symbol. -/
theorem compressed_cross_loss_of_solenoidal (d b u : Fin 3 → K)
    (nonzero : d ⬝ᵥ d ≠ 0) (solenoidal : d ⬝ᵥ u = 0) :
    ((compressedCross d b)ᵀ * compressedCross d b) *ᵥ u = normalizedRate d b • u := by
  have projected : clearedProjector d *ᵥ u = (d ⬝ᵥ d) • u := by
    rw [clearedProjector, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, solenoidal]
    simp
  simp only [compressed_cross_eq d b nonzero, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, right_cross_gram, Matrix.smul_mulVec, projected, smul_smul, normalizedRate]
  congr 1
  field_simp

end Rates

section Oblique

noncomputable section

def halfCosines (theta : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => Real.cos (theta i / 2)

def differenceVector (theta spacing : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => 2 * Real.sin (theta i / 2) / spacing i

def continuumWavevector (theta spacing : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => theta i / spacing i

/-- Four-point baseline rate for nonzero modes and positive spacings. -/
def baselineRate (theta spacing B : Fin 3 → ℝ) : ℝ :=
  normalizedRate (differenceVector theta spacing) (weightedField (halfCosines theta) B)

/-- Continuum rate for nonzero modes and positive spacings. -/
def continuumRate (theta spacing B : Fin 3 → ℝ) : ℝ :=
  normalizedRate (continuumWavevector theta spacing) B

/-- The principal angles of mode `(1, 1, 0)` on a `3 × 6 × 3` lattice. -/
def obliqueAngle : Fin 3 → ℝ := ![2 * Real.pi / 3, Real.pi / 3, 0]

theorem oblique_sampled_angle (i : Fin 3) :
    obliqueAngle i = 2 * Real.pi * ((![1, 1, 0] : Fin 3 → ℕ) i : ℝ) /
      ((![3, 6, 3] : Fin 3 → ℕ) i : ℝ) := by
  fin_cases i <;> norm_num [obliqueAngle]
  ring

theorem oblique_angle_non_nyquist (i : Fin 3) : |obliqueAngle i| < Real.pi := by
  fin_cases i <;> simp [obliqueAngle, abs_div, abs_mul, abs_of_pos Real.pi_pos] <;>
    linarith [Real.pi_pos]

private theorem oblique_half_cosines :
    halfCosines obliqueAngle = ![1 / 2, Real.sqrt 3 / 2, 1] := by
  have halfX : (2 * Real.pi / 3) / 2 = Real.pi / 3 := by ring
  have halfY : (Real.pi / 3) / 2 = Real.pi / 6 := by ring
  funext i
  fin_cases i <;>
    simp [halfCosines, obliqueAngle, halfX, halfY, Real.cos_pi_div_three, Real.cos_pi_div_six]

private theorem oblique_difference :
    differenceVector obliqueAngle 1 = ![Real.sqrt 3, 1, 0] := by
  have halfX : (2 * Real.pi / 3) / 2 = Real.pi / 3 := by ring
  have halfY : (Real.pi / 3) / 2 = Real.pi / 6 := by ring
  funext i
  fin_cases i <;>
    simp [differenceVector, obliqueAngle, halfX, halfY, Real.sin_pi_div_three,
      Real.sin_pi_div_six]
  ring

/-- The unit z-polarization satisfies both divergence constraints at unit spacing. -/
theorem oblique_common_polarization :
    differenceVector obliqueAngle 1 ⬝ᵥ ![0, 0, 1] = 0 ∧
    continuumWavevector obliqueAngle 1 ⬝ᵥ ![0, 0, 1] = 0 ∧
    (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
  rw [oblique_difference]
  simp [continuumWavevector, obliqueAngle, dotProduct, Fin.sum_univ_three]

private theorem oblique_baseline_rate (y : ℝ) :
    baselineRate obliqueAngle 1 ![1, y, 0] = ((3 + y) / 2) ^ 2 / 4 := by
  have sqrtProduct : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have halfProduct : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
    rw [← mul_div_assoc, sqrtProduct]
  unfold baselineRate normalizedRate
  rw [oblique_difference, oblique_half_cosines]
  simp [weightedField, dotProduct, Fin.sum_univ_three, sqrtProduct, halfProduct]
  ring

private theorem oblique_continuum_rate (y : ℝ) :
    continuumRate obliqueAngle 1 ![1, y, 0] = (2 + y) ^ 2 / 5 := by
  unfold continuumRate normalizedRate
  simp [continuumWavevector, obliqueAngle, dotProduct, Fin.sum_univ_three]
  field_simp [Real.pi_ne_zero]
  ring

/-- The oblique field `(1, -3, 0)` loses a continuum-active mode. -/
theorem oblique_missing_damping :
    baselineRate obliqueAngle 1 ![1, -3, 0] = 0 ∧
    continuumRate obliqueAngle 1 ![1, -3, 0] = 1 / 5 := by
  rw [oblique_baseline_rate, oblique_continuum_rate]
  norm_num

/-- The oblique field `(1, -2, 0)` damps a continuum zero mode. -/
theorem oblique_spurious_damping :
    baselineRate obliqueAngle 1 ![1, -2, 0] = 1 / 16 ∧
    continuumRate obliqueAngle 1 ![1, -2, 0] = 0 := by
  rw [oblique_baseline_rate, oblique_continuum_rate]
  norm_num

end

end Oblique

section Reflection

/-- Reflection through the cell-center plane at index zero sends a normal tail to `-i - 1`
and negates its polar component. It sends transverse tails to `-i`. -/
def reflectFaceLines {N : ℕ} {T A : Type*} [Neg A] (axis : Fin 3)
    (faces : Fin 3 → ZMod N → T → A) (component : Fin 3) (i : ZMod N) (t : T) : A :=
  if component = axis then -faces component (-i - 1) t else faces component (-i) t

/-- The Nyquist sign on a cyclic axis of even size, with arbitrary transverse dependence. -/
def nyquistFaceLines {N : ℕ} {T A : Type*} [Neg A] (even : 2 ∣ N)
    (amplitude : Fin 3 → T → A) (component : Fin 3) (i : ZMod N) (t : T) : A :=
  if ZMod.castHom even (ZMod 2) i = 0 then amplitude component t else -amplitude component t

theorem reflect_nyquist_face_lines {N : ℕ} {T A : Type*} [AddGroup A]
    (even : 2 ∣ N) (axis : Fin 3) (amplitude : Fin 3 → T → A) :
    reflectFaceLines axis (nyquistFaceLines even amplitude) = nyquistFaceLines even amplitude := by
  funext component i t
  let parity := ZMod.castHom even (ZMod 2)
  by_cases normal : component = axis
  · subst component
    have parityCases : parity i = 0 ∨ parity i = 1 := by
      generalize parity i = bit
      fin_cases bit
      · exact Or.inl rfl
      · exact Or.inr rfl
    simp only [reflectFaceLines, nyquistFaceLines, map_sub, map_neg, map_one]
    change -(if -(parity i) - 1 = 0 then amplitude axis t else -amplitude axis t) =
      if parity i = 0 then amplitude axis t else -amplitude axis t
    rcases parityCases with h | h <;> simp [h]
  · simp only [reflectFaceLines, if_neg normal, nyquistFaceLines, map_neg, neg_eq_zero]

/-- An axial field keeps its normal component under a coordinate reflection. -/
def axialReflect {K : Type*} [Neg K] (axis : Fin 3) (B : Fin 3 → K) : Fin 3 → K :=
  fun i => if i = axis then B i else -B i

/-- With trivial input and output reflection on the block, covariance forces the linear
magnetic response to vanish for a transverse field. `M` may be a space of block matrices. -/
theorem transverse_response_eq_zero {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] (axis : Fin 3) (response : (Fin 3 → K) →ₗ[K] M)
    (covariant : ∀ B, response (axialReflect axis B) = response B)
    {B : Fin 3 → K} (transverse : B axis = 0) : response B = 0 := by
  have reflected : axialReflect axis B = -B := by
    funext i
    by_cases h : i = axis <;> simp [axialReflect, h, transverse]
  have invariant := covariant B
  rw [reflected, map_neg] at invariant
  have doubled : (2 : K) • response B = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp invariant
  exact (smul_eq_zero.mp doubled).resolve_left (by norm_num)

/-- On two distinct Nyquist slabs, the same covariance forces every field response to vanish. -/
theorem response_eq_zero_of_two_reflections {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] (axis other : Fin 3) (distinct : other ≠ axis)
    (response : (Fin 3 → K) →ₗ[K] M)
    (covariant : ∀ B, response (axialReflect axis B) = response B)
    (covariantOther : ∀ B, response (axialReflect other B) = response B) : response = 0 := by
  apply LinearMap.ext
  intro B
  let normal : Fin 3 → K := Pi.single axis (B axis)
  have normalZero : response normal = 0 :=
    transverse_response_eq_zero other response covariantOther (by simp [normal, distinct])
  have restZero : response (B - normal) = 0 :=
    transverse_response_eq_zero axis response covariant (by simp [normal])
  simpa [normalZero] using restZero

end Reflection

/-- info: 'Mhd.JouleSpectrum.compressed_cross_loss_of_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressed_cross_loss_of_solenoidal

/-- info: 'Mhd.JouleSpectrum.oblique_missing_damping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oblique_missing_damping

/-- info: 'Mhd.JouleSpectrum.oblique_spurious_damping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oblique_spurious_damping

/-- info: 'Mhd.JouleSpectrum.reflect_nyquist_face_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reflect_nyquist_face_lines

/-- info: 'Mhd.JouleSpectrum.response_eq_zero_of_two_reflections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms response_eq_zero_of_two_reflections

end Mhd.JouleSpectrum
