import Navier.AbsolutePatchReplayCapture.Correctness
import Navier.Stokes3Analytic.Observation.AbsolutePatchEnclosure

/-! Integer digit replay of exact endpoint coefficients and grouped products. -/

namespace Navier.Stokes3Analytic.Observation.AbsolutePatchReplayRadix

open Aeneas Aeneas.Std Result NavierAbsolutePatchReplayCapture
open Navier.AbsolutePatchReplayCapture
open AbsolutePatchEnclosure
open scoped BigOperators

structure SingleReplay where
  terms : Slice replay.ReplayTerm
  groups : Slice replay.ReplayGroup
  group : replay.ReplayGroup
  output : I128 × I128
  singleton : groups.val = [group]
  accepted : replay.replay terms groups = ok (some output)

def SingleReplay.words (run : SingleReplay) : List ℤ :=
  run.terms.val.map fun word => word.coefficient.val

theorem SingleReplay.products (run : SingleReplay) :
    run.output.1.val = min (run.words.sum * run.group.lower.val) (run.words.sum * run.group.upper.val) ∧
      run.output.2.val = max (run.words.sum * run.group.lower.val) (run.words.sum * run.group.upper.val) := by
  have h := replay_group_accepted run.singleton run.accepted
  exact ⟨by simpa [lowerProduct, coefficientSum, SingleReplay.words] using h.2.1,
    by simpa [upperProduct, coefficientSum, SingleReplay.words] using h.2.2⟩

def place (digit : ℕ) : ℤ := (2 ^ 64) ^ digit

def readDigits {n : ℕ} (digits : Fin n → ℤ) : ℤ := ∑ i, place i.val * digits i

theorem place_nonneg (digit : ℕ) : 0 ≤ place digit := by unfold place; positivity

/-- Every column consumes all signed input digits. Integer reconstruction precedes
character evaluation, so opposite coefficients cancel even across word boundaries. -/
theorem merge_of_replays {n m : ℕ} (digits : Fin m → Fin n → ℤ) (calls : Fin n → SingleReplay)
    (encoded : ∀ i, (calls i).words = List.ofFn (fun j => digits j i))
    (point : ∀ i, (calls i).group.lower.val = 1 ∧ (calls i).group.upper.val = 1) :
    readDigits (fun i => (calls i).output.1.val) = ∑ j, readDigits (digits j) := by
  have columns (i : Fin n) : (calls i).output.1.val = ∑ j, digits j i := by
    rw [(calls i).products.1, (point i).1, (point i).2, encoded i]
    simp [List.sum_ofFn]
  simp only [readDigits, columns, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem readDigits_nonneg {n : ℕ} (digits : Fin n → ℤ) (sign : ∀ i, 0 ≤ digits i) :
    0 ≤ readDigits digits :=
  Finset.sum_nonneg fun i _ => mul_nonneg (place_nonneg i.val) (sign i)

theorem readDigits_nonpos {n : ℕ} (digits : Fin n → ℤ) (sign : ∀ i, digits i ≤ 0) :
    readDigits digits ≤ 0 :=
  Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (place_nonneg i.val) (sign i)

/-- The product replays use the common sign of the merged magnitude's digits. Their
reconstructed endpoints are the exact signed products of the merged numerator. -/
theorem product_of_replays {n : ℕ} (digits : Fin n → ℤ) (calls : Fin n → SingleReplay)
    (lo hi : ℤ) (ordered : lo ≤ hi)
    (encoded : ∀ i, (calls i).words = [digits i])
    (bounds : ∀ i, (calls i).group.lower.val = lo ∧ (calls i).group.upper.val = hi)
    (sign : (∀ i, 0 ≤ digits i) ∨ (∀ i, digits i ≤ 0)) :
    readDigits (fun i => (calls i).output.1.val) =
        min (readDigits digits * lo) (readDigits digits * hi) ∧
      readDigits (fun i => (calls i).output.2.val) =
        max (readDigits digits * lo) (readDigits digits * hi) := by
  have result (i : Fin n) :
      (calls i).output.1.val = min (digits i * lo) (digits i * hi) ∧
        (calls i).output.2.val = max (digits i * lo) (digits i * hi) := by
    simpa only [encoded i, (bounds i).1, (bounds i).2, List.sum_cons, List.sum_nil, add_zero]
      using (calls i).products
  have distribute (x : ℤ) : (∑ i, place i.val * (digits i * x)) = readDigits digits * x := by
    simp only [readDigits, Finset.sum_mul, mul_assoc]
  rcases sign with pos | neg
  · have low (i : Fin n) := min_eq_left (mul_le_mul_of_nonneg_left ordered (pos i))
    have high (i : Fin n) := max_eq_right (mul_le_mul_of_nonneg_left ordered (pos i))
    have out := mul_le_mul_of_nonneg_left ordered (readDigits_nonneg digits pos)
    constructor
    · rw [min_eq_left out]
      simpa only [readDigits, (result _).1, low] using distribute lo
    · rw [max_eq_right out]
      simpa only [readDigits, (result _).2, high] using distribute hi
  · have low (i : Fin n) := min_eq_right (mul_le_mul_of_nonpos_left ordered (neg i))
    have high (i : Fin n) := max_eq_left (mul_le_mul_of_nonpos_left ordered (neg i))
    have out := mul_le_mul_of_nonpos_left ordered (readDigits_nonpos digits neg)
    constructor
    · rw [min_eq_right out]
      simpa only [readDigits, (result _).1, low] using distribute hi
    · rw [max_eq_left out]
      simpa only [readDigits, (result _).2, high] using distribute lo

theorem merge_decodes {n m : ℕ} (digits : Fin m → Fin n → ℤ) (calls : Fin n → SingleReplay)
    (encoded : ∀ i, (calls i).words = List.ofFn (fun j => digits j i))
    (point : ∀ i, (calls i).group.lower.val = 1 ∧ (calls i).group.upper.val = 1)
    (denominator : ℝ) (coefficient : Fin m → ℝ)
    (scaled : ∀ j, (readDigits (digits j) : ℝ) = denominator * coefficient j) :
    (readDigits (fun i => (calls i).output.1.val) : ℝ) = denominator * ∑ j, coefficient j := by
  rw [merge_of_replays digits calls encoded point, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => scaled i

/-- Directed division after multiplying a merged numerator rounds the group outwards
on the common output scale. -/
theorem product_decodes {n : ℕ} (digits : Fin n → ℤ) (calls : Fin n → SingleReplay)
    (coefficient value denominator scale : ℝ) (positive : 0 < denominator) (scale_pos : 0 < scale)
    (merged : (readDigits digits : ℝ) = denominator * coefficient)
    (lo hi roundedLo roundedHi : ℤ)
    (enclosed : (lo : ℝ) ≤ scale * value ∧ scale * value ≤ (hi : ℝ))
    (encoded : ∀ i, (calls i).words = [digits i])
    (bounds : ∀ i, (calls i).group.lower.val = lo ∧ (calls i).group.upper.val = hi)
    (sign : (∀ i, 0 ≤ digits i) ∨ (∀ i, digits i ≤ 0))
    (roundedLower : (roundedLo : ℝ) * denominator ≤
      (readDigits (fun i => (calls i).output.1.val) : ℝ))
    (roundedUpper : (readDigits (fun i => (calls i).output.2.val) : ℝ) ≤
      (roundedHi : ℝ) * denominator) :
    (roundedLo : ℝ) / scale ≤ coefficient * value ∧ coefficient * value ≤ (roundedHi : ℝ) / scale := by
  have ordered : lo ≤ hi := by exact_mod_cast enclosed.1.trans enclosed.2
  obtain ⟨lower, upper⟩ := product_of_replays digits calls lo hi ordered encoded bounds sign
  have signed := signed_endpoints (readDigits digits : ℝ) enclosed
  have lowProduct : (readDigits (fun i => (calls i).output.1.val) : ℝ) =
      signedLower (readDigits digits : ℝ) lo hi := by
    rw [lower, Int.cast_min, Int.cast_mul, Int.cast_mul, signedLower]
    split
    · exact min_eq_left (mul_le_mul_of_nonneg_left (enclosed.1.trans enclosed.2) ‹_›)
    · exact min_eq_right (mul_le_mul_of_nonpos_left (enclosed.1.trans enclosed.2) (by linarith))
  have hiProduct : (readDigits (fun i => (calls i).output.2.val) : ℝ) =
      signedUpper (readDigits digits : ℝ) lo hi := by
    rw [upper, Int.cast_max, Int.cast_mul, Int.cast_mul, signedUpper]
    split
    · exact max_eq_right (mul_le_mul_of_nonneg_left (enclosed.1.trans enclosed.2) ‹_›)
    · exact max_eq_left (mul_le_mul_of_nonpos_left (enclosed.1.trans enclosed.2) (by linarith))
  rw [lowProduct] at roundedLower
  rw [hiProduct] at roundedUpper
  have lowerBound := roundedLower.trans signed.1
  have upperBound := signed.2.trans roundedUpper
  rw [merged, show denominator * coefficient * (scale * value) =
    (coefficient * value * scale) * denominator by ring] at lowerBound upperBound
  exact ⟨(div_le_iff₀ scale_pos).2 (le_of_mul_le_mul_right lowerBound positive),
    (le_div_iff₀ scale_pos).2 (le_of_mul_le_mul_right upperBound positive)⟩

end Navier.Stokes3Analytic.Observation.AbsolutePatchReplayRadix
