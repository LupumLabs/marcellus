import Mathlib.Analysis.InnerProductSpace.Positive

/-! Spectral inversion and the three form-energy estimates for a single reference cutoff. -/

noncomputable section

namespace Mhd.HallLayer.SpectralCut

open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B D : E →ₗ[ℂ] E}

def energy (A : E →ₗ[ℂ] E) (x : E) : ℝ := (inner ℂ x (A x)).re

variable (hA : A.IsPositive)

private abbrev basis := hA.isSymmetric.eigenvectorBasis rfl
private abbrev value := hA.isSymmetric.eigenvalues rfl

private def multiplier (f : ℝ → ℝ) : E →ₗ[ℂ] E where
  toFun x := (basis hA).repr.symm (WithLp.toLp 2 fun i ↦
    (f (value hA i) : ℂ) * (basis hA).repr x i)
  map_add' x y := by
    apply (basis hA).repr.injective
    ext i
    simp [mul_add]
  map_smul' z x := by
    apply (basis hA).repr.injective
    ext i
    simp [mul_left_comm]

private theorem coeff (f : ℝ → ℝ) (x : E) (i : Fin (Module.finrank ℂ E)) :
    (basis hA).repr (multiplier hA f x) i =
      (f (value hA i) : ℂ) * (basis hA).repr x i := by
  simp [multiplier]

private theorem op_coeff (x : E) (i : Fin (Module.finrank ℂ E)) :
    (basis hA).repr (A x) i = (value hA i : ℂ) * (basis hA).repr x i :=
  hA.isSymmetric.eigenvectorBasis_apply_self_apply rfl x i

/-- The inverse vanishes on the zero modes. -/
def inverse : E →ₗ[ℂ] E := multiplier hA (·⁻¹)

theorem inverse_zero {x : E} (hx : A x = 0) : inverse hA x = 0 := by
  apply (basis hA).repr.injective
  refine PiLp.ext fun i ↦ ?_
  rw [map_zero, PiLp.zero_apply, inverse, coeff]
  have h := op_coeff hA x i
  rw [hx, map_zero, PiLp.zero_apply] at h
  rcases mul_eq_zero.mp h.symm with hv | hv
  · rw [Complex.ofReal_inv, hv, inv_zero, zero_mul]
  · rw [hv, mul_zero]

private theorem multiplier_symmetric (f : ℝ → ℝ) : (multiplier hA f).IsSymmetric := by
  intro x y
  rw [← (basis hA).repr.inner_map_map, ← (basis hA).repr.inner_map_map x,
    PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [coeff, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem inverse_symmetric : (inverse hA).IsSymmetric := multiplier_symmetric hA _

theorem reinvert (x : E) : A (inverse hA (A x)) = A x := by
  apply (basis hA).repr.injective
  refine PiLp.ext fun i ↦ ?_
  rw [op_coeff, inverse, coeff, op_coeff, Complex.ofReal_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_mul_cancel]

include hA in
/-- A positive definite inverse form determines a positive definite generator. -/
theorem generator (ker : A.ker = ⊥) :
    ∃ B : E →ₗ[ℂ] E, ∃ hB : B.IsPositive, B.ker = ⊥ ∧ inverse hB = A := by
  have inj := LinearMap.ker_eq_bot.mp ker
  have left (x : E) : inverse hA (A x) = x := inj (reinvert hA x)
  have right (y : E) : A (inverse hA y) = y := by
    obtain ⟨x, rfl⟩ := LinearMap.surjective_of_injective inj y
    exact reinvert hA x
  have pos : (inverse hA).IsPositive := by
    refine ⟨inverse_symmetric hA, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := LinearMap.surjective_of_injective inj y
    rw [left]
    exact hA.re_inner_nonneg_right x
  have hi : Function.Injective (inverse hA) := Function.LeftInverse.injective right
  refine ⟨_, pos, LinearMap.ker_eq_bot.mpr hi, ?_⟩
  ext x
  apply hi
  obtain ⟨y, rfl⟩ := LinearMap.surjective_of_injective hi x
  rw [reinvert, left]

/-- The transfer fixes the common kernel and pulls the reference load through B. -/
theorem transfer (hB : B.IsPositive) (same : A.ker = B.ker) (x : E) :
    B (x + (inverse hB - inverse hA) (A x)) = A x := by
  have ranges : A.range = B.range := by
    rw [← A.range.orthogonal_orthogonal, ← B.range.orthogonal_orthogonal,
      hA.isSymmetric.orthogonal_range, hB.isSymmetric.orthogonal_range, same]
  have mem : A x ∈ B.range := ranges ▸ LinearMap.mem_range_self A x
  obtain ⟨y, hy⟩ := mem
  have zero : B (x - inverse hA (A x)) = 0 := by
    rw [← LinearMap.mem_ker, ← same, LinearMap.mem_ker, map_sub, reinvert, sub_self]
  rw [LinearMap.sub_apply, ← add_sub_assoc, add_sub_right_comm, map_add, zero, zero_add,
    ← hy, reinvert]

/-- A real quadratic estimate controls the complex operator without a polarization loss. -/
theorem norm_of_quadratic (hD : D.IsSymmetric) {η : ℝ} (hη : 0 ≤ η)
    (bound : ∀ z, |(inner ℂ z (D z)).re| ≤ η * ‖z‖ ^ 2) (x : E) :
    ‖D x‖ ≤ η * ‖x‖ := by
  let b := hD.eigenvectorBasis rfl
  have eig (i : Fin (Module.finrank ℂ E)) : |hD.eigenvalues rfl i| ≤ η := by
    have h := bound (b i)
    rw [show D (b i) = (hD.eigenvalues rfl i : ℂ) • b i from hD.apply_eigenvectorBasis rfl i,
      inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one] at h
    simpa using h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, ← b.repr.norm_map (D x), ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [hD.eigenvectorBasis_apply_self_apply rfl, norm_mul, mul_pow, RCLike.norm_ofReal]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (eig i) _) (sq_nonneg _)

private theorem energy_eq (x : E) :
    energy A x = ∑ i, value hA i * ‖(basis hA).repr x i‖ ^ 2 := by
  rw [energy, ← (basis hA).repr.inner_map_map, PiLp.inner_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [op_coeff, RCLike.inner_apply, mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem dominated (x y : E) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ i, ‖(basis hA).repr y i‖ ^ 2 ≤
      c ^ 2 * value hA i * ‖(basis hA).repr x i‖ ^ 2) :
    ‖y‖ ≤ c * √(energy A x) := by
  have he : 0 ≤ energy A x := hA.re_inner_nonneg_right x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt he, energy_eq hA, mul_sum,
    ← (basis hA).repr.norm_map y, EuclideanSpace.norm_sq_eq]
  exact sum_le_sum fun i _ ↦ by rw [← mul_assoc]; exact bound i

/-- r is the square root of the spectral threshold. The kernel stays in the low band. -/
def low (r : ℝ) : E →ₗ[ℂ] E := multiplier hA fun a ↦ if a ≤ r ^ 2 then 1 else 0

theorem low_symmetric (r : ℝ) : (low hA r).IsSymmetric := multiplier_symmetric hA _

/-- Moving the cutoff to a test vector costs one power of frequency. -/
theorem low_energy (r : ℝ) (x : E) : energy A (low hA r x) ≤ r ^ 2 * ‖x‖ ^ 2 := by
  rw [energy_eq hA, ← (basis hA).repr.norm_map x, EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [low, coeff]
  split
  · rename_i hi
    rw [Complex.ofReal_one, one_mul]
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  · simp only [Complex.ofReal_zero, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    positivity

theorem low_commute (r : ℝ) (x : E) : low hA r (A x) = A (low hA r x) := by
  apply (basis hA).repr.injective
  refine PiLp.ext fun i ↦ ?_
  rw [low, coeff, op_coeff, op_coeff, coeff, mul_left_comm]

variable {r : ℝ}

/-- Only the reference form is used, even for noncommuting comparisons. -/
theorem cutoff (hr : 0 < r) (x : E) :
    ‖x - low hA r x‖ ≤ r⁻¹ * √(energy A x) ∧
    ‖A (low hA r x)‖ ≤ r * √(energy A x) ∧
    ‖A (A (low hA r x))‖ ≤ r ^ 3 * √(energy A x) := by
  have pos (i) : 0 ≤ value hA i := hA.nonneg_eigenvalues rfl i
  refine ⟨dominated hA _ _ (by positivity) ?_, dominated hA _ _ hr.le ?_,
    dominated hA _ _ (by positivity) ?_⟩
  · intro i
    rw [map_sub, PiLp.sub_apply, low, coeff]
    split
    · simp only [Complex.ofReal_one, one_mul, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (pos i)) (sq_nonneg _)
    · rename_i h
      simp only [Complex.ofReal_zero, zero_mul, sub_zero]
      refine le_mul_of_one_le_left (sq_nonneg _) ?_
      rw [inv_pow, le_inv_mul_iff₀ (by positivity : 0 < r ^ 2), mul_one]
      exact (not_le.mp h).le
  · intro i
    rw [op_coeff, low, coeff]
    split
    · rename_i h
      rw [Complex.ofReal_one, one_mul, norm_mul, Complex.norm_of_nonneg (pos i), mul_pow]
      rw [sq (value hA i)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (pos i)) (sq_nonneg _)
    · simp only [Complex.ofReal_zero, zero_mul, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (pos i)) (sq_nonneg _)
  · intro i
    rw [op_coeff, op_coeff, low, coeff]
    split
    · rename_i h
      rw [Complex.ofReal_one, one_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (pos i),
        mul_pow, mul_pow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc
        _ = value hA i ^ 3 * value hA i := by ring
        _ ≤ (r ^ 2) ^ 3 * value hA i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pos i) h _) (pos i)
        _ = _ := by ring
    · simp only [Complex.ofReal_zero, zero_mul, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (pos i)) (sq_nonneg _)

end Mhd.HallLayer.SpectralCut
