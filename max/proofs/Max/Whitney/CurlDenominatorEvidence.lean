import Max.Whitney.ProjectedCurlRankMinor
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Denominator evidence in the declared physical coordinates of a rational system. -/

namespace Max.CurlDenominatorEvidence

open Matrix
open ProjectedCurlRankMinor (Clears rationalMatrix clears_mulVec den_dvd_of_mul_eq_int)
open scoped BigOperators Matrix

set_option autoImplicit false

variable {I J K : Type*}

/-- A left row identity certifies a lower obstruction on any common output
denominator. It can select one canonical face without reconstructing the field. -/
theorem projected_row_den_dvd [Fintype I] [Fintype J] [Fintype K]
    (B : Matrix I J ℤ) (output : Matrix K J ℤ) (p : I → ℚ) (faceRow : K → ℤ)
    (row : p ᵥ* rationalMatrix B = (fun i => (faceRow i : ℚ)) ᵥ* rationalMatrix output)
    {x : J → ℚ} {g : I → ℚ} (solves : rationalMatrix B *ᵥ x = g) {d : ℕ}
    (positive : 0 < d) (clears : Clears d (rationalMatrix output *ᵥ x)) : (p ⬝ᵥ g).den ∣ d := by
  have pairing : p ⬝ᵥ g = (fun i => (faceRow i : ℚ)) ⬝ᵥ (rationalMatrix output *ᵥ x) := by
    rw [← solves, dotProduct_mulVec, row, ← dotProduct_mulVec]
  obtain ⟨numerator, entries⟩ := clears
  apply den_dvd_of_mul_eq_int (a := faceRow ⬝ᵥ numerator) positive
  rw [pairing]
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, entries i]

/-- Independent factors of local reduced denominators multiply in any common
clearing factor, even when each local fraction fits a word. -/
theorem distributed_factors_dvd [Fintype I] (factor : I → ℕ) {x : I → ℚ} {d : ℕ}
    (coprime : Pairwise fun i j => Nat.Coprime (factor i) (factor j))
    (localFactors : ∀ i, factor i ∣ (x i).den) (positive : 0 < d) (clears : Clears d x) :
    (∏ i, factor i) ∣ d := by
  obtain ⟨numerator, entries⟩ := clears
  have product : ((∏ i, factor i : ℕ) : ℤ) ∣ (d : ℤ) := by
    rw [Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ different
      exact (coprime different).isCoprime
    · intro i _
      exact_mod_cast (localFactors i).trans (den_dvd_of_mul_eq_int positive (entries i))
  exact_mod_cast product

/-- An integral generalized inverse lifts the physical curl at its own
denominator when the omitted curl-free component carries no work. -/
theorem lift_cleared_curl [Fintype I] [Fintype J]
    (C : Matrix I J ℤ) (sectionMap : Matrix J I ℤ) (T : Matrix K J ℚ)
    (inverse : C * sectionMap * C = C)
    (neutral : ∀ v : J → ℚ, rationalMatrix C *ᵥ v = 0 → T *ᵥ v = 0)
    {u : J → ℚ} {d : ℕ} (clears : Clears d (rationalMatrix C *ᵥ u)) :
    ∃ v : J → ℚ, rationalMatrix C *ᵥ v = rationalMatrix C *ᵥ u ∧ T *ᵥ v = T *ᵥ u ∧ Clears d v := by
  let v := rationalMatrix sectionMap *ᵥ (rationalMatrix C *ᵥ u)
  have mapped : rationalMatrix C * rationalMatrix sectionMap * rationalMatrix C = rationalMatrix C := by
    simpa only [rationalMatrix, Matrix.map_mul] using congrArg rationalMatrix inverse
  have curl : rationalMatrix C *ᵥ v = rationalMatrix C *ᵥ u := by
    simp only [v, mulVec_mulVec, ← Matrix.mul_assoc, mapped]
  have work : T *ᵥ v = T *ᵥ u := by
    have invisible : rationalMatrix C *ᵥ (v - u) = 0 := by rw [mulVec_sub, curl, sub_self]
    simpa only [mulVec_sub, sub_eq_zero] using neutral (v - u) invisible
  exact ⟨v, curl, work, clears_mulVec sectionMap clears⟩

/-- A curl-free coordinate can force a larger primal denominator through work.
The curl is the first coordinate; the work rows are the first and twice the second. -/
theorem curl_free_work_forces_denominator :
    (∃ x y : ℚ, x = 1 ∧ 2 * y = 1 ∧ x.den = 1) ∧
    ∀ y : ℚ, 2 * y = 1 → y.den = 2 := by
  refine ⟨⟨1, 1 / 2, rfl, by norm_num, by decide⟩, ?_⟩
  intro y work
  have eq : y = 1 / 2 := (eq_div_iff (by norm_num)).mpr (by simpa only [mul_comm] using work)
  have halfDen : (Rat.divInt 1 2).den = 2 := by decide +kernel
  simpa only [eq, Rat.divInt_eq_div, Int.cast_ofNat, Int.cast_one] using halfDen

/-- The same tridiagonal operator has an integral shared-field load and a
local load whose first solution coordinate has reduced denominator fifteen. -/
theorem same_operator_different_output_denominator :
    (∃ x y : ℚ, 4 * x + y = 4 ∧ x + 4 * y = 1 ∧ x.den = 1) ∧
    ∀ x y : ℚ, 4 * x + y = 1 → x + 4 * y = 0 → x.den = 15 := by
  refine ⟨⟨1, 0, by norm_num, by norm_num, by decide⟩, ?_⟩
  intro x y first second
  have eq : x = 4 / 15 := by linarith only [first, second]
  have reduced : (Rat.divInt 4 15).den = 15 := by decide +kernel
  simpa only [eq, Rat.divInt_eq_div, Int.cast_ofNat] using reduced

end Max.CurlDenominatorEvidence

/-- info: 'Max.CurlDenominatorEvidence.projected_row_den_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurlDenominatorEvidence.projected_row_den_dvd

/-- info: 'Max.CurlDenominatorEvidence.distributed_factors_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurlDenominatorEvidence.distributed_factors_dvd

/-- info: 'Max.CurlDenominatorEvidence.lift_cleared_curl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurlDenominatorEvidence.lift_cleared_curl
