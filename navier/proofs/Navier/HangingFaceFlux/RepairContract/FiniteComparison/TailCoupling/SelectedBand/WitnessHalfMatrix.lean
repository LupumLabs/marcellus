import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessDigits
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessLegendre

/-! Exact contraction of checked half-cell columns against the native hanging-face multipliers. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessHalfMatrix

open Finset WitnessFields
open WitnessDigits (Vector)

private def halfParity (up : Bool) (j n : ℕ) : ℤ := if up then 1 else (-1)^(j+n)

/-- The upper column stores `2^n` times the modal coefficients. The result has
the additional, uniform denominator `2^k` for every output mode `n ≤ k`. -/
def transposeNumerator (up : Bool) (k n : ℕ) (source column : Vector) : ℤ :=
  (weightedNumerator (fun j => halfParity up j n) source.at column.at column.size) <<< (k-n)

theorem transposeNumerator_eq (up : Bool) (k n e : ℕ) (source column : Vector) (hn : n ≤ k)
    (hsize : column.size ≤ k+1)
    (hcolumn : ∀ j, (column.at j : ℚ) = scaledHalfEntry true j n) :
    dyadic (e+k) (transposeNumerator up k n source column) =
      ∑ j : Fin (k+1), dyadic e (source.at j) * halfEntry up j n := by
  let f (j : ℕ) : ℚ := (halfParity up j n : ℚ) * (source.at j : ℚ) * (column.at j : ℚ)
  have hsum : (∑ j ∈ range column.size, f j) = ∑ j ∈ range (k+1), f j := by
    apply sum_subset (range_mono hsize)
    intro j _ hj
    simp [f, column.outside j (by simpa using hj)]
  have hcolumn' (j : ℕ) : f j = (source.at j : ℚ) * 2^n * halfEntry up j n := by
    cases up
    · simp only [f, halfParity, Bool.false_eq_true, if_false, Int.cast_pow, Int.cast_neg,
        Int.cast_one, hcolumn, scaledHalfEntry, halfEntry_false_eq_sign_true]
      ring
    · simp only [f, halfParity, if_true, Int.cast_one, one_mul, hcolumn, scaledHalfEntry]
      ring
  unfold transposeNumerator dyadic
  rw [Int.shiftLeft_eq, Int.cast_mul, weightedNumerator_eq]
  push_cast
  change (∑ j ∈ range column.size, f j) * (2:ℚ)^(k-n) / 2^(e+k) = _
  rw [hsum, sum_mul, sum_div,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => (source.at j : ℚ) / 2^e * halfEntry up j n)]
  apply sum_congr rfl
  intro j _
  rw [hcolumn', pow_add]
  have he : (2:ℚ)^n * 2^(k-n) = 2^k := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  rw [← he]
  field_simp

/-- Bind a checked transpose numerator to the exact native packet face block. -/
theorem transposeNumerator_face_eq {k : ℕ} (p : NativePacket k) (up : Bool)
    (n : Fin (k+1)) (e : ℕ) (source column : Vector) (out : ℤ)
    (hsize : column.size ≤ k+1)
    (hcolumn : ∀ j, (column.at j : ℚ) = scaledHalfEntry true j n)
    (hout : out = transposeNumerator up k n source column)
    (hface : ∀ j, p.face (if up then 14 else 13) j = dyadic e (source.at j)) :
    dyadic (e+k) out = ∑ j : Fin (k+1), p.face (if up then 14 else 13) j * halfEntry up j n := by
  rw [hout]
  simpa only [hface] using transposeNumerator_eq up k n e source column (by omega) hsize hcolumn

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessHalfMatrix
