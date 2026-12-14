import Navier.FreeSurfaceResponseCurl.GraphKinetic.SpectrumDepth
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Interval
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The rectangular period grid measures the zero Fourier coefficient
when every supported nonzero wave is resolved in at least one axis. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphFlux (Spectrum)
open ReciprocalGraph (Bounds)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def phaseNode {nx ny : ℕ} (j : Fin nx × Fin ny) : Horizontal :=
  ![period * (j.1.val : ℝ) / nx, period * (j.2.val : ℝ) / ny]

def phaseRoot (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

private theorem phaseRoot_primitive (n : ℕ) (positive : 0 < n) :
    IsPrimitiveRoot (phaseRoot n) n := Complex.isPrimitiveRoot_exp n positive.ne'

private theorem phaseNode_character {nx ny : ℕ} (k : Wavevector)
    (j : Fin nx × Fin ny) :
    Spectrum.phase k (phaseNode j) =
      (phaseRoot nx ^ k 0) ^ j.1.val * (phaseRoot ny ^ k 1) ^ j.2.val := by
  unfold phaseRoot
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  unfold Spectrum.phase phaseNode angle period
  push_cast
  congr 1
  ring

private theorem sum_character {n : ℕ} (positive : 0 < n) (k : ℤ) :
    (∑ j : Fin n, (phaseRoot n ^ k) ^ j.val) = if (n : ℤ) ∣ k then (n : ℂ) else 0 := by
  have root := phaseRoot_primitive n positive
  rw [Fin.sum_univ_eq_sum_range]
  by_cases aliases : (n : ℤ) ∣ k
  · simp [aliases, (root.zpow_eq_one_iff_dvd k).2 aliases]
  · rw [if_neg aliases, geom_sum_eq (mt (root.zpow_eq_one_iff_dvd k).1 aliases)]
    have cycle : (phaseRoot n ^ k) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, root.zpow_eq_one, one_zpow]
    simp [cycle]

private theorem grid_character {nx ny : ℕ} (px : 0 < nx) (py : 0 < ny) (k : Wavevector) :
    (∑ j : Fin nx × Fin ny, Spectrum.phase k (phaseNode j)) =
      (if (nx : ℤ) ∣ k 0 then (nx : ℂ) else 0) *
      (if (ny : ℤ) ∣ k 1 then (ny : ℂ) else 0) := by
  simp only [phaseNode_character, Fintype.sum_prod_type, ← Finset.sum_mul_sum,
    sum_character px, sum_character py]

private theorem spectrum_evaluate_sum (a : Spectrum) (x : Horizontal) :
    Spectrum.evaluate x a = ∑ k ∈ a.support, a k * Spectrum.phase k x := by
  have expansion : (∑ k ∈ a.support, AddMonoidAlgebra.single k (a k)) = a :=
    AddMonoidAlgebra.sum_single a
  conv_lhs => rw [← expansion]
  simp only [map_sum, Spectrum.evaluate_single]

/-- Nonzero signed frequencies with magnitude smaller than the number of
samples cannot alias with the zero wave. -/
theorem no_alias_of_lt_natAbs {n : ℕ} {k : ℤ} (nonzero : k ≠ 0) (within : k.natAbs < n) :
    ¬ (n : ℤ) ∣ k := by
  intro divides
  have dvd : n ∣ k.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr divides)
  exact (not_le_of_gt within) (Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) dvd)

def phaseMean {nx ny : ℕ} (sample : Fin nx × Fin ny → ℝ) : ℝ :=
  (∑ j, sample j) * ((nx : ℝ) * ny)⁻¹

/-- This is an exact quadrature for every sparse Fourier spectrum satisfying
the displayed support condition. The grid and continuous means both
select the same zero mode. -/
theorem phaseMean_eq (p : Parameters) {nx ny : ℕ} (px : 0 < nx) (py : 0 < ny) (a : Spectrum)
    (resolved : ∀ k ∈ a.support, k ≠ 0 → ¬(nx : ℤ) ∣ k 0 ∨ ¬(ny : ℤ) ∣ k 1) :
    phaseMean (fun j : Fin nx × Fin ny => Spectrum.denote a (phaseNode j)) =
      normalizedMean p (Spectrum.physical p a) := by
  classical
  have sum : (∑ j : Fin nx × Fin ny, Spectrum.evaluate (phaseNode j) a) =
      a 0 * ((nx : ℂ) * ny) := by
    simp_rw [spectrum_evaluate_sum a]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, grid_character px py]
    by_cases included : (0 : Wavevector) ∈ a.support
    · rw [Finset.sum_eq_single_of_mem 0 included]
      · simp
      · intro k inside nonzero
        rcases resolved k inside nonzero with h | h <;> simp [h]
    · have zero : a 0 = 0 := Finsupp.notMem_support_iff.1 included
      rw [zero, zero_mul]
      apply Finset.sum_eq_zero
      intro k inside
      have nonzero : k ≠ 0 := fun eq => included (eq ▸ inside)
      rcases resolved k inside nonzero with h | h <;> simp [h]
  have real := congrArg Complex.re sum
  change Complex.reAddGroupHom (∑ j : Fin nx × Fin ny, Spectrum.evaluate (phaseNode j) a) = _ at real
  simp only [map_sum, Complex.coe_reAddGroupHom, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at real
  rw [phaseMean, Spectrum.normalizedMean_physical]
  change (∑ j : Fin nx × Fin ny, (Spectrum.evaluate (phaseNode j) a).re) *
    ((nx : ℝ) * ny)⁻¹ = _
  rw [real, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- Bounds on exact point samples suffice for the same continuous mean.
The lemma keeps the outward arithmetic used to generate each operand explicit. -/
theorem phaseMean_bounds (p : Parameters) {nx ny : ℕ} (px : 0 < nx) (py : 0 < ny) (a : Spectrum)
    (resolved : ∀ k ∈ a.support, k ≠ 0 → ¬(nx : ℤ) ∣ k 0 ∨ ¬(ny : ℤ) ∣ k 1)
    (sample : Fin nx × Fin ny → Bounds)
    (contains : ∀ j, (sample j).Contains (Spectrum.denote a (phaseNode j))) :
    (Bounds.scale (((nx : ℝ) * ny)⁻¹) (Bounds.sum Finset.univ sample)).Contains
      (normalizedMean p (Spectrum.physical p a)) := by
  rw [← phaseMean_eq p px py a resolved]
  exact Bounds.scale_contains (Bounds.sum_contains fun j _ => contains j) _

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff
