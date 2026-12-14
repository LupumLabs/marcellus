import Mhd.Bridges.HallLayer.Inexact
import Mhd.Hall.Layer.Propagator

/-! Independent obstructions to dropping terms from the full mass estimate. -/

namespace Mhd.LayerCertificate.Moments.Inexact

open Mhd.HallLayer.Cell Mhd.HallLayer.Propagation Finset

variable {N : ℕ} {ε : ℝ} (width : 0 < ε) (A : zeroMean N →ₗ[ℂ] zeroMean N)

private theorem constant (obs : Fin N → ℂ) (p : ℂ) :
    errorSq ε obs (fun _ ↦ p) (ε / 2) = mass ε (obs - values width 0 p) ^ 2 := by
  rw [mass_sq width]
  simp only [errorSq, intervalIntegral.integral_const, smul_eq_mul, add_mul, one_mul,
    add_sub_cancel_left, ← mul_sum, Pi.sub_apply, values, map_zero, zero_add]

private theorem mode (hn : 2 ≤ N) : ∃ x : zeroMean N, x ≠ 0 := by
  obtain ⟨x, m, h⟩ := split_samples zero_lt_one (fun i : Fin N ↦ (i.val : ℂ))
  refine ⟨x, fun hx ↦ ?_⟩
  have h₀ := congrFun h ⟨0, by omega⟩
  have h₁ := congrFun h ⟨1, by omega⟩
  simp [hx, values] at h₀ h₁
  exact zero_ne_one (h₀.symm.trans h₁)

private theorem exact_zero (d : ℝ) (p : ℂ) : defect width A d 0 0 p p = 0 := by
  simp [defect, mass_values, residual]

/-- A zero-increment schedule permits coherent residuals in a nonconstant
mode. The sum of squares undershoots the squared error by a factor of n. -/
theorem coherent (hn : 2 ≤ N) :
    ∃ z : ℕ → zeroMean N, z 0 = 0 ∧ ∀ n : ℕ, 1 < n →
      let r := fun j ↦ defect width A 0 (z j) (z (j + 1)) 0 0
      let err := errorSq ε (values width (z n) 0) (fun _ ↦ 0) (ε / 2)
      err = (∑ j ∈ range n, r j) ^ 2 ∧
      err = n * ∑ j ∈ range n, r j ^ 2 ∧ (∑ j ∈ range n, r j ^ 2) < err := by
  obtain ⟨x, hx⟩ := mode hn
  refine ⟨fun j ↦ (j : ℂ) • x, by simp, ?_⟩
  intro n hn r err
  have hr (j : ℕ) : r j = ‖x‖ := by
    simp [r, defect, mass_values, residual, add_smul]
  have he : err = (n * ‖x‖) ^ 2 := by
    simp [err, constant width, mass_sub, norm_smul, Real.sq_sqrt (sq_nonneg _)]
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  simp only [he, hr, sum_const, card_range, nsmul_eq_mul, mul_pow, true_and]
  rw [sq, mul_assoc]
  exact ⟨rfl, lt_mul_of_one_lt_left (by positivity) hn'⟩

/-- A projected solve sees no defect when all cells drift together. -/
theorem lost_mean (hn : 0 < N) (d : ℝ) {p q : ℂ} (hpq : q ≠ p) :
    residual A d 0 0 = 0 ∧
    errorSq ε (values width (0 : zeroMean N) q) (fun _ ↦ p) (ε / 2) =
      defect width A d 0 0 p q ^ 2 ∧
    0 < defect width A d 0 0 p q ^ 2 := by
  have h : residual A d 0 0 = 0 := by simp [residual]
  refine ⟨h, ?_, ?_⟩
  · rw [constant width, mass_sub, defect_sq, h, sub_zero, Real.sq_sqrt (by positivity)]
  rw [defect_sq, h]
  have := sub_ne_zero.mpr hpq
  positivity

/-- Two exact local solves, at arbitrary signed increments, may hide a
nonconstant restart jump. Its entire mass survives the second step. -/
theorem hidden_restart (hn : 2 ≤ N)
    (hA : LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥(zeroMean N)) A) (d₀ d₁ : ℝ) :
    ∃ x y : zeroMean N, defect width A d₀ 0 0 0 0 = 0 ∧ defect width A d₁ x y 0 0 = 0 ∧
      errorSq ε (values width y 0) (fun _ ↦ 0) (ε / 2) =
        mass ε (values width x 0 - values width 0 0) ^ 2 ∧
      0 < errorSq ε (values width y 0) (fun _ ↦ 0) (ε / 2) := by
  obtain ⟨x, hx⟩ := mode hn
  obtain ⟨w, hw, init⟩ := exists_schedule hA (fun _ ↦ d₁) x
  have h := hw 0
  have eq := hw.norm_eq hA 1
  rw [init] at h eq
  refine ⟨x, w 1, exact_zero width A _ _, ?_, ?_, ?_⟩
  · simp [defect, residual, h, mass_values]
  · simp [constant width, mass_sub, eq]
  simp [constant width, mass_sub, eq, hx]

/-- Even an exact trajectory may be reported incorrectly at the endpoint. -/
theorem observation_only (d : ℝ) (p : ℂ) (obs : Fin N → ℂ)
    (hne : obs ≠ values width 0 p) :
    defect width A d 0 0 p p = 0 ∧
    errorSq ε obs (fun _ ↦ p) (ε / 2) = mass ε (obs - values width 0 p) ^ 2 ∧
    0 < errorSq ε obs (fun _ ↦ p) (ε / 2) := by
  refine ⟨exact_zero width A d p, constant width _ _, ?_⟩
  rw [constant width, mass_sq width]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact mul_pos width (sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i, mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi))⟩)

private theorem rotating_residual {x : zeroMean N} {a : ℝ} (ha : a ≠ 0)
    (hx : A x = (a : ℂ) • x) (j : ℕ) :
    residual A (2 / a) ((j * Complex.I ^ j) • x)
      ((((j + 1 : ℕ) : ℂ) * Complex.I ^ (j + 1)) • x) =
        ((1 + Complex.I) * Complex.I ^ j) • x := by
  rw [residual, ← sub_smul, ← add_smul, map_smul, map_smul, hx]
  simp only [smul_smul, ← sub_smul]
  congr 1
  rw [pow_succ]
  push_cast
  have h := Complex.ofReal_ne_zero.mpr ha
  field_simp
  linear_combination (-(j + 1 : ℂ)) * Complex.I_sq

/-- At a fixed nonzero step, a unit eigenmode turns by a quarter circle per step.
Increasing its amplitude by one costs two units of squared defect each time,
whereas the centered squared error grows quadratically. -/
theorem rotating (hn : 2 ≤ N)
    (hA : LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥(zeroMean N)) A) (inj : Function.Injective A) :
    ∃ (d : ℝ) (x : zeroMean N), d ≠ 0 ∧ ‖x‖ = 1 ∧
      let z := fun j : ℕ ↦ (j * Complex.I ^ j) • x
      z 0 = 0 ∧ (∀ j, defect width A d (z j) (z (j + 1)) 0 0 ^ 2 = 2) ∧
      ∀ n : ℕ, 2 < n →
        errorSq ε (values width (z n) 0) (fun _ ↦ 0) (ε / 2) = (n : ℝ) ^ 2 ∧
        (∑ j ∈ range n, defect width A d (z j) (z (j + 1)) 0 0 ^ 2) < (n : ℝ) ^ 2 := by
  obtain ⟨v, hv⟩ := mode hn
  letI : Nontrivial (zeroMean N) := ⟨v, 0, hv⟩
  let i : Fin (Module.finrank ℂ (zeroMean N)) := ⟨0, Module.finrank_pos⟩
  let x := hA.eigenvectorBasis rfl i
  let a := hA.eigenvalues rfl i
  have unit : ‖x‖ = 1 := (hA.eigenvectorBasis rfl).norm_eq_one i
  have eig : A x = (a : ℂ) • x := hA.apply_eigenvectorBasis rfl i
  have ha : a ≠ 0 := by
    intro h
    have hx : x = 0 := inj (by rw [eig, h, Complex.ofReal_zero, zero_smul, map_zero])
    simp [hx] at unit
  refine ⟨2 / a, x, div_ne_zero (by norm_num) ha, unit, ?_⟩
  intro z
  have cost (j : ℕ) : defect width A (2 / a) (z j) (z (j + 1)) 0 0 ^ 2 = 2 := by
    rw [defect_sq, rotating_residual A ha eig, norm_smul, norm_mul, norm_pow, unit]
    norm_num [Complex.sq_norm, Complex.normSq_apply]
  refine ⟨by simp [z], cost, fun n hn ↦ ⟨?_, ?_⟩⟩
  · rw [constant width, mass_sub, Real.sq_sqrt (by positivity)]
    simp only [z, sub_zero, norm_smul, norm_mul, norm_pow, Complex.norm_I, one_pow, unit,
      Complex.norm_natCast, mul_one, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  rw [sum_congr rfl (fun j _ ↦ cost j), sum_const, card_range, nsmul_eq_mul, sq]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hn) (by positivity)

end Mhd.LayerCertificate.Moments.Inexact
