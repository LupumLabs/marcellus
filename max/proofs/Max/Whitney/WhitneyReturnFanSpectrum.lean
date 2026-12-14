import Max.Whitney.WhitneyFiniteReturnControls
import Max.Whitney.WhitneyReturnRuns
import Max.Whitney.WhitneyReturnSpectralPolynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Exact spectra peripheral returns

The peripheral operators are the round trips `A_p0 A_0p` from the rational
Gram blocks. The square-free annihilator is checked over the rationals for
both labels. Its real factors give the ordered moving eigenvalues used in
the four-vertex covers.
-/

namespace Max.WhitneyReturnFanSpectrum

open Max.WhitneyFiniteReturnControls (Gram G0 G1 G3 G10 G30 A10 A01 A30 A03 transfer_matrices)
open Max.WhitneyReturnRuns (Peripheral)
open scoped Matrix

set_option autoImplicit false
noncomputable section

abbrev ReturnMatrix := Matrix (Fin 5) (Fin 5) ℝ

/-- Rational peripheral round trips assembled from the Gram solve matrices. -/
def rationalReturn : Peripheral → Gram
  | .one => (G1⁻¹ * G10) * (G0⁻¹ * G10ᵀ)
  | .three => (G3⁻¹ * G30) * (G0⁻¹ * G30ᵀ)

theorem rationalReturn_one : rationalReturn .one = A10 * A01 := by
  rw [rationalReturn, transfer_matrices.1, transfer_matrices.2.1]

theorem rationalReturn_three : rationalReturn .three = A30 * A03 := by
  rw [rationalReturn, transfer_matrices.2.2.1, transfer_matrices.2.2.2]

/-- The real peripheral return in the same active coordinates. -/
def T (p : Peripheral) : ReturnMatrix := (Rat.castHom ℝ).mapMatrix (rationalReturn p)

theorem T_one : T .one = (Rat.castHom ℝ).mapMatrix A10 * (Rat.castHom ℝ).mapMatrix A01 := by
  rw [T, rationalReturn_one, map_mul]

theorem T_three : T .three = (Rat.castHom ℝ).mapMatrix A30 * (Rat.castHom ℝ).mapMatrix A03 := by
  rw [T, rationalReturn_three, map_mul]

/-- The three moving roots in ascending order. -/
def a : ℝ := (535127 - 497 * Real.sqrt 34321) / 1148430

def b : ℝ := 2023 / 4190

def c : ℝ := (535127 + 497 * Real.sqrt 34321) / 1148430

theorem moving_order : 0 < a ∧ a < b ∧ b < c ∧ c < 1 := by
  have root_lo : (185 : ℝ) < Real.sqrt 34321 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have root_hi : Real.sqrt 34321 < (186 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold a b c
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem moving_sum : a + c = 535127 / 574215 := by
  unfold a c
  ring

private theorem moving_product : a * c = 120984 / 574215 := by
  calc
    a * c = (535127 / 1148430 : ℝ) ^ 2 -
        (497 / 1148430 : ℝ) ^ 2 * (Real.sqrt 34321) ^ 2 := by unfold a c; ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num)]; norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The square-free rational factorization annihilates both exact peripheral round trips. -/
theorem rational_annihilator (p : Peripheral) :
    let X := rationalReturn p
    (X - 1) * (X - (2023 / 4190 : ℚ) • (1 : Gram)) *
      (X * X - (535127 / 574215 : ℚ) • X + (120984 / 574215 : ℚ) • (1 : Gram)) = 0 := by
  dsimp only
  cases p with
  | one =>
      simp only [rationalReturn_one, ← Matrix.mulᵣ_eq]
      decide +kernel
  | three =>
      simp only [rationalReturn_three, ← Matrix.mulᵣ_eq]
      decide +kernel

private theorem map_smul_rat (r : ℚ) (M : Gram) :
    (Rat.castHom ℝ).mapMatrix (r • M) = (r : ℝ) • (Rat.castHom ℝ).mapMatrix M := by
  exact Matrix.map_smul' (Rat.castHom ℝ) r M (map_mul (Rat.castHom ℝ))

private theorem real_annihilator (p : Peripheral) :
    let X := T p
    (X - 1) * (X - b • (1 : ReturnMatrix)) *
      (X * X - (535127 / 574215 : ℝ) • X + (120984 / 574215 : ℝ) • (1 : ReturnMatrix)) = 0 := by
  have lifted := congrArg (fun M : Gram => (Rat.castHom ℝ).mapMatrix M) (rational_annihilator p)
  simp only [map_mul, map_sub, map_add, map_zero, map_one, map_smul_rat] at lifted
  push_cast at lifted
  exact lifted

private theorem moving_factor (X : ReturnMatrix) :
    (X - a • (1 : ReturnMatrix)) * (X - c • (1 : ReturnMatrix)) =
      X * X - (535127 / 574215 : ℝ) • X + (120984 / 574215 : ℝ) • (1 : ReturnMatrix) := by
  rw [← moving_sum, ← moving_product]
  simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, one_mul]
  module

private theorem shifted_commute (X : ReturnMatrix) (r s : ℝ) :
    Commute (X - r • (1 : ReturnMatrix)) (X - s • (1 : ReturnMatrix)) := by
  have central (t : ℝ) (Y : ReturnMatrix) : Commute (t • (1 : ReturnMatrix)) Y := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes t Y
  exact ((Commute.refl X).sub_right (central s X).symm).sub_left
    ((central r X).sub_right (central r (s • 1)))

/-- The exact ordered, split annihilator of the benchmark peripheral operator. -/
theorem annihilator (p : Peripheral) :
    (T p - 1) * (T p - a • 1) * (T p - b • 1) * (T p - c • 1) = 0 := by
  let X := T p
  calc
    _ = (X - 1) * ((X - a • 1) * (X - b • 1)) * (X - c • 1) := by rw [← mul_assoc]
    _ = (X - 1) * (X - b • 1) * ((X - a • 1) * (X - c • 1)) := by
      rw [(shifted_commute X a b).eq]
      simp only [mul_assoc]
    _ = 0 := by rw [moving_factor]; exact real_annihilator p

/-- Spectral projectors for `1`, `a`, `b`, and `c`, in that order. -/
def projectors (p : Peripheral) : Fin 4 → ReturnMatrix :=
  WhitneyReturnSpectralPolynomial.projector (T p) a b c

theorem spectral_decomposition (p : Peripheral) :
    let E := projectors p
    OrthogonalIdempotents ![E 0, E 1, E 2, E 3] ∧ E 0 + E 1 + E 2 + E 3 = 1 ∧
      T p = WhitneyReturnSpectralTail.excursion (E 0) (E 1) (E 2) (E 3) a b c := by
  obtain ⟨_, hab, hbc, hc⟩ := moving_order
  exact WhitneyReturnSpectralPolynomial.spectral_decomposition (T p) hab hbc hc (annihilator p)

/-- The fixed projector, two intermediate vertices, and the anchor power. -/
def tailVertices (p : Peripheral) (N : ℕ) : Fin 4 → ReturnMatrix :=
  let E := projectors p
  WhitneyReturnSpectralTail.vertices (E 0) (E 1) (E 2) (E 3) a b c N

/-- The exact initial powers followed by the four vertices of the remaining tail. -/
def refinedVertices (p : Peripheral) (N : ℕ) : Fin (N + 4) → ReturnMatrix :=
  let E := projectors p
  WhitneyReturnSpectralTail.refinedVertices (E 0) (E 1) (E 2) (E 3) a b c N

theorem tailVertices_anchor (p : Peripheral) (N : ℕ) : tailVertices p N 3 = T p ^ N :=
  congrArg (· ^ N) (spectral_decomposition p).2.2.symm

theorem refinedVertices_prefix (p : Peripheral) (N : ℕ) (i : Fin N) :
    refinedVertices p N (Fin.castAdd 4 i) = T p ^ (i : ℕ) := by
  rw [refinedVertices, WhitneyReturnSpectralTail.refinedVertices, Fin.addCases_left,
    ← (spectral_decomposition p).2.2]

theorem pow_add_mem_tailHull (p : Peripheral) (N s : ℕ) :
    T p ^ (N + s) ∈ convexHull ℝ (Set.range (tailVertices p N)) := by
  obtain ⟨he, hcomplete, hT⟩ := spectral_decomposition p
  obtain ⟨ha, hab, hbc, hc⟩ := moving_order
  rw [hT]
  exact WhitneyReturnSpectralTail.pow_add_mem_tailHull he ha hab hbc hc N s (Or.inr hcomplete)

/-- Every physical peripheral depth belongs to the refined cover, at any anchor. -/
theorem pow_mem_refinedHull (p : Peripheral) (N n : ℕ) :
    T p ^ n ∈ convexHull ℝ (Set.range (refinedVertices p N)) := by
  obtain ⟨he, hcomplete, hT⟩ := spectral_decomposition p
  obtain ⟨ha, hab, hbc, hc⟩ := moving_order
  rw [hT]
  exact WhitneyReturnSpectralTail.pow_mem_refinedHull he ha hab hbc hc N n (Or.inr hcomplete)

/-- The coarse cover used for the many-run check, with anchor zero. -/
theorem pow_mem_coarseHull (p : Peripheral) (n : ℕ) :
    let E := projectors p
    T p ^ n ∈ convexHull ℝ (Set.range ![E 0, E 0 + E 3, E 0 + E 3 + E 2, 1]) := by
  simpa [tailVertices, WhitneyReturnSpectralTail.vertices] using pow_add_mem_tailHull p 0 n

/-- The same cover viewed as coordinate endomorphisms for typed run products. -/
theorem toLin_pow_mem_refinedHull (p : Peripheral) (N n : ℕ) :
    Matrix.toLinAlgEquiv' (T p) ^ n ∈ convexHull ℝ
      (Set.range fun i => Matrix.toLinAlgEquiv' (refinedVertices p N i)) := by
  let toEnd : ReturnMatrix ≃ₐ[ℝ] Module.End ℝ (Fin 5 → ℝ) := Matrix.toLinAlgEquiv'
  have h := Set.mem_image_of_mem toEnd (pow_mem_refinedHull p N n)
  change toEnd (T p ^ n) ∈ toEnd.toLinearEquiv.toLinearMap '' _ at h
  rw [toEnd.toLinearEquiv.toLinearMap.image_convexHull, ← Set.range_comp', map_pow] at h
  exact h

end

end Max.WhitneyReturnFanSpectrum
