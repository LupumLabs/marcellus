import Navier.FiniteFourierInverseCompression
import Navier.Arithmetic.FourierInverse
import Navier.SteadyInverseFixture

/-!
# Meaning of the archived cyclic-sine inverse

Connect the integer stencil to the physical Fourier matrix in Hilbert coordinates.
The exact finite solve remains a Galerkin assertion.
-/

namespace Navier.SteadyInverseFixture

open FiniteFourierInverseReplay

private theorem shift_eq (c : Fin 3) (positive : Bool) :
    shift c positive = FiniteFourierInverseCompression.shift c positive := rfl

private theorem sineSign_eq (positive : Bool) :
    sineSign positive = FiniteFourierInverseCompression.sineSign positive := rfl

private theorem modeWeight_ne_zero_complex (k : Mode) : (modeWeight k : ℂ) ≠ 0 :=
  Int.cast_ne_zero.mpr (modeWeight_pos k).ne'

private theorem map_integerLeray (k : Mode) :
    (Int.castRingHom ℂ).mapMatrix (integerLeray k) =
      (360 : ℂ) • FiniteFourierInverseCompression.leray ℂ (wave k) := by
  have hq : ((360 / modeWeight k : ℤ) : ℂ) = 360 / (modeWeight k : ℂ) := by
    apply (eq_div_iff (modeWeight_ne_zero_complex k)).mpr
    exact_mod_cast modeWeight_mul_quotient k
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    FiniteFourierInverseCompression.leray_apply]
  change (((if i = j then 360 else 0) - (360 / modeWeight k) * wave k i * wave k j : ℤ) : ℂ) =
    360 * ((if i = j then 1 else 0) - (wave k i : ℂ) * (wave k j : ℂ) / (modeWeight k : ℂ))
  push_cast
  rw [hq]
  split_ifs <;> ring

private theorem map_integerCoupling (k : Mode) (c : Fin 3) (positive : Bool) :
    (Int.castRingHom ℂ).mapMatrix (integerCoupling k c positive) =
      (2 : ℂ) • FiniteFourierInverseCompression.coupling ℂ (wave k) c positive := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  change (integerCoupling k c positive i j : ℂ) = _
  simp only [integerCoupling, FiniteFourierInverseCompression.coupling, ← shift_eq, ← sineSign_eq,
    Int.cast_mul, Int.cast_add, Int.cast_ite, Int.cast_zero]
  split_ifs <;> ring

/-- Interpret the regenerated integer block as the cyclic-sine Navier–Stokes stencil. -/
theorem map_jacobianBlockNumerator (out k : Mode) :
    (Int.castRingHom ℂ).mapMatrix (jacobianBlockNumerator out k) =
      (259200 : ℂ) • FiniteFourierInverseCompression.jacobianBlock ℂ (wave out) (wave k) := by
  unfold jacobianBlockNumerator FiniteFourierInverseCompression.jacobianBlock
  rw [map_add, smul_add, map_sum, Finset.smul_sum]
  congr 1
  · by_cases h : out = k
    · subst out
      rw [if_pos (rfl : k = k), if_pos (rfl : wave k = wave k)]
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply]
      change (((259200 * modeWeight k) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) i j : ℂ) = _
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_mul,
        Int.cast_ite, Int.cast_one, Int.cast_zero]
      change (259200 : ℂ) * (modeWeight k : ℂ) * _ = 259200 * ((modeWeight k : ℂ) * _)
      ring
    · rw [if_neg h, if_neg (fun hw => h (wave_injective hw)), map_zero, smul_zero]
  · apply Finset.sum_congr rfl
    intro c _
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro positive _
    simp only [← shift_eq]
    split_ifs
    · rw [map_mul, map_mul, map_integerLeray, map_integerCoupling, map_integerLeray]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    · simp

theorem encodedSchur_eq :
    encodedSchur ℂ jacobianNumerator weight =
      FiniteFourierInverseCompression.normalizedJacobianMatrix ℂ wave modeWeight := by
  ext i j
  have hEntry := congrFun (congrFun (map_jacobianBlockNumerator i.1 j.1) i.2) j.2
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hEntry
  change (jacobianBlockNumerator i.1 j.1 i.2 j.2 : ℂ) = _ at hEntry
  have hwj : (weight j : ℂ) = (modeWeight j.1 : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg (modeWeight_pos j.1).le
  simp only [encodedSchur, Matrix.of_apply, jacobianNumerator,
    FiniteFourierInverseCompression.normalizedJacobianMatrix,
    FiniteFourierInverseCompression.jacobianMatrix, D, Nat.cast_ofNat]
  rw [hEntry, hwj]
  field_simp [modeWeight_ne_zero_complex j.1]

def reverseMode : Mode ≃ Mode where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

theorem wave_reverseMode (k : Mode) : wave (reverseMode k) = -wave k :=
  funext (wave_rev_apply k)

theorem modeWeight_reverseMode (k : Mode) : modeWeight (reverseMode k) = modeWeight k := by
  change FiniteFourierInverseCompression.waveWeight (wave (reverseMode k)) =
    FiniteFourierInverseCompression.waveWeight (wave k)
  rw [wave_reverseMode, FiniteFourierInverseCompression.waveWeight_neg]

/-- Bounds for the decoded archive imply an exact inverse on the real solenoidal
Fourier subspace. Normalization maps the strong norm to the Euclidean norm. -/
theorem physicalInverse_of_archiveReplay (archive : Archive) {bounds : Bounds}
    (replay : Replay archive.numerator jacobianNumerator weight bounds) :
    let S := FiniteFourierInverseCompression.physicalSubmodule wave reverseMode
    ∃ exactJ : S ≃L[ℝ] S,
      exactJ.toContinuousLinearMap =
        FiniteFourierInverseCompression.physicalJacobian wave reverseMode wave_reverseMode
          modeWeight modeWeight_reverseMode ∧
      ‖exactJ.symm.toContinuousLinearMap‖ ≤ (7 / 2) / (1 - 1 / 1000000) := by
  have h := Replay.norm_bounds ℂ replay
  rw [encodedSchur_eq] at h
  exact FiniteFourierInverseCompression.physical_inverse_of_defect wave reverseMode
    wave_reverseMode modeWeight modeWeight_reverseMode
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (encodedInverse ℂ archive.numerator weight))
    (δ := 1 / 1000000) (a := 7 / 2) (by norm_num) h.1.le h.2

/-- The decoded candidate needs only the two integer comparisons on its own scan. -/
theorem physicalInverse_of_scan (archive : Archive) (he : archive.scan.residualPass)
    (ha : archive.scan.inversePass) :
    let S := FiniteFourierInverseCompression.physicalSubmodule wave reverseMode
    ∃ exactJ : S ≃L[ℝ] S,
      exactJ.toContinuousLinearMap =
        FiniteFourierInverseCompression.physicalJacobian wave reverseMode wave_reverseMode
          modeWeight modeWeight_reverseMode ∧
      ‖exactJ.symm.toContinuousLinearMap‖ ≤ (7 / 2) / (1 - 1 / 1000000) :=
  physicalInverse_of_archiveReplay archive (archive.replay_of_scan he ha)

end Navier.SteadyInverseFixture

/-- info: 'Navier.SteadyInverseFixture.physicalInverse_of_archiveReplay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SteadyInverseFixture.physicalInverse_of_archiveReplay
