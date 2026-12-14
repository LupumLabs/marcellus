import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessModal

/-! A linear number of integer equations certifies a stored derivative in the
ordinary shifted Legendre basis. The source and derivative use the same dyadic exponent. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessDerivativeCache

open Finset WitnessDigits WitnessFields WitnessModal WitnessTensor

/-- In target mode `j`, every higher mode of opposite parity contributes this factor. -/
def factor (j : ℕ) : ℤ := 2 * (2 * (j : ℤ) + 1)

private def tailSum (v : Vector) (j : ℕ) : ℤ :=
  ∑ i ∈ range v.size, if j < i ∧ (i + j) % 2 = 1 then v.at i else 0

private theorem tail_next (v : Vector) (j : ℕ) :
    tailSum v j = v.at (j + 1) + tailSum v (j + 2) := by
  have each (i : ℕ) : (if j < i ∧ (i + j) % 2 = 1 then v.at i else 0) =
      (if i = j + 1 then v.at i else 0) +
        (if j + 2 < i ∧ (i + (j + 2)) % 2 = 1 then v.at i else 0) := by
    by_cases h : i = j + 1
    · subst i
      rw [if_pos ⟨by omega, by omega⟩, if_pos rfl, if_neg (by omega), add_zero]
    · have he : (j < i ∧ (i + j) % 2 = 1) ↔ (j + 2 < i ∧ (i + (j + 2)) % 2 = 1) := by omega
      simp only [if_neg h, zero_add, he]
  simp only [tailSum, each, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_range]
  by_cases h : j + 1 < v.size
  · rw [if_pos h]
  · rw [if_neg h, v.outside _ (Nat.le_of_not_lt h)]

private theorem tail_outside (v : Vector) (j : ℕ) (h : v.size ≤ j) : tailSum v j = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [if_neg]
  have := mem_range.mp hi
  omega

private theorem derivative_is_tail (v : Vector) (j : ℕ) :
    derivativeNumerator v j = factor j * tailSum v j := by
  simp only [derivativeNumerator, weightedNumerator_eq, mul_one, derivativeEntry, tailSum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [factor]

private theorem derivative_step (v : Vector) (j : ℕ) :
    factor (j + 2) * derivativeNumerator v j =
      factor j * (factor (j + 2) * v.at (j + 1) + derivativeNumerator v (j + 2)) := by
  rw [derivative_is_tail, derivative_is_tail, tail_next]
  ring

/-- Check each fraction-free derivative equation once. Both vectors are zero outside
their stored lengths, so the last two equations supply the terminal conditions. -/
def checks (v d : Vector) : Bool :=
  (v.size == d.size) && all (fun j =>
    factor (j + 2) * d.at j == factor j * (factor (j + 2) * v.at (j + 1) + d.at (j + 2))) v.size

theorem checks_correct (v d : Vector) (h : checks v d = true) (j : ℕ) :
    d.at j = derivativeNumerator v j := by
  rw [checks, Bool.and_eq_true] at h
  obtain ⟨sizes, rows⟩ := h
  have lengths : v.size = d.size := by simpa using sizes
  have recurrence := (all_iff ..).mp rows
  have outside (i : ℕ) (hi : v.size ≤ i) : d.at i = derivativeNumerator v i := by
    rw [d.outside _ (lengths ▸ hi), derivative_is_tail, tail_outside _ _ hi, mul_zero]
  have bounded (m : ℕ) : ∀ i, v.size - i ≤ m → d.at i = derivativeNumerator v i := by
    induction m with
    | zero => exact fun i hi => outside i (by omega)
    | succ m ih =>
      intro i hi
      by_cases inside : i < v.size
      · have next := ih (i + 2) (by omega)
        have row : factor (i + 2) * d.at i =
            factor i * (factor (i + 2) * v.at (i + 1) + d.at (i + 2)) := by
          simpa using recurrence i inside
        have nonzero : factor (i + 2) ≠ 0 := by unfold factor; positivity
        apply mul_left_cancel₀ nonzero
        rw [row, next, derivative_step]
      · exact outside _ (Nat.le_of_not_lt inside)
  exact bounded _ j le_rfl

/-- The stored vector is the derivative of the literal at every mode. -/
theorem axis_eq (v d : Vector) (e : ℕ) (h : checks v d = true) :
    Axis.ofVector d e = (ScalarAxis.literal v e).derivative := by
  change (⟨e, d.at⟩ : Axis) = ⟨e, derivativeNumerator v⟩
  rw [show d.at = derivativeNumerator v from funext (checks_correct _ _ h)]

/-- Expose a previously checked polynomial's derivative as a direct integer lookup
for the physical Gram computation. -/
@[macro_inline] def useCache {P : Polynomial ℚ} (a : ScalarAxis P) (v d : Vector) (e : ℕ)
    (ha : a.derivative = (ScalarAxis.literal v e).derivative) (h : checks v d = true) :
    ScalarAxis P where
  value := a.value
  derivative := Axis.ofVector d e
  coord := a.coord
  derivCoord i := by rw [axis_eq v d e h, ← ha, a.derivCoord]

/-- Replacing the derivative reader preserves both components of the physical axis. -/
theorem useCache_eq {P : Polynomial ℚ} (a : ScalarAxis P) (v d : Vector) (e : ℕ)
    (ha : a.derivative = (ScalarAxis.literal v e).derivative) (h : checks v d = true) :
    useCache a v d e ha h = a := by
  cases a with
  | mk value derivative coord derivCoord =>
    have he : Axis.ofVector d e = derivative := (axis_eq v d e h).trans ha.symm
    cases he
    rfl

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessDerivativeCache
