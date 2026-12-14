import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.FiveCell

/-! Exact integer encodings and separation of tensor-product moments. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand

open scoped BigOperators

/-- Read one signed mantissa from little-endian fixed-width digits. Digit zero is
encoded by `2^(width-1)`, so a packed factor is a single natural numeral. -/
def packedMantissa (packed width i : ℕ) : ℤ :=
  Int.ofNat ((packed >>> (width * i)) % 2 ^ width) - 2 ^ (width - 1)

/-- The integer numerator for the shifted-Legendre squared norm `1/(2i+1)`.
The common denominator must be nonzero and divisible by the odd weight denominator. -/
def legendreWeightNumerator (D i : ℕ) : ℤ := Int.ofNat (D / (2 * i + 1))

theorem legendreWeightNumerator_eq (D i : ℕ) (hD : D ≠ 0) (hi : 2 * i + 1 ∣ D) :
    (legendreWeightNumerator D i : ℚ) / D = 1 / (2 * (i : ℚ) + 1) := by
  change ((D / (2 * i + 1) : ℕ) : ℚ) / D = _
  rw [Nat.cast_div_charZero hi]
  push_cast
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hi' : (2 * (i : ℚ) + 1) ≠ 0 := by positivity
  field_simp

/-- Accumulate signed integer products before introducing the common denominator. -/
def weightedNumerator (w a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  Nat.rec 0 (fun i total => total + w i * a i * b i) n

theorem weightedNumerator_eq (w a b : ℕ → ℤ) (n : ℕ) :
    weightedNumerator w a b n = ∑ i ∈ Finset.range n, w i * a i * b i := by
  induction n with
  | zero => simp [weightedNumerator]
  | succ n ih =>
    change weightedNumerator w a b n + w n * a n * b n = _
    rw [Finset.sum_range_succ, ih]

/-- The inner product of two dyadic factors with a common weight denominator. -/
def dyadicWeightedDot (w a b : ℕ → ℤ) (n D ea eb : ℕ) : ℚ :=
  (weightedNumerator w a b n : ℚ) / ((D : ℚ) * 2 ^ (ea + eb))

theorem dyadicWeightedDot_eq (w a b : ℕ → ℤ) (n D ea eb : ℕ) :
    dyadicWeightedDot w a b n D ea eb = ∑ i ∈ Finset.range n,
      ((w i : ℚ) / D) * ((a i : ℚ) / 2 ^ ea) * ((b i : ℚ) / 2 ^ eb) := by
  rw [dyadicWeightedDot, weightedNumerator_eq]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The packed digits represent mantissas `1`, `-2`, and `3` with denominator `4`. -/
example : dyadicWeightedDot (legendreWeightNumerator 15)
    (packedMantissa 0xb69 4) (packedMantissa 0xb69 4) 3 15 2 2 = 31 / 120 := by
  decide +kernel

/-- Diagonal weights give independent one-dimensional moments for separated terms. -/
theorem tensor_moment {I J : Type*} [Fintype I] [Fintype J]
    (wx a c : I → ℚ) (wy b d : J → ℚ) :
    (∑ i, ∑ j, wx i * wy j * (a i * b j) * (c i * d j)) =
      (∑ i, wx i * a i * c i) * (∑ j, wy j * b j * d j) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Pair two finite sums of separated terms by contractions between factor pairs. -/
theorem separated_moment {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    (wx : I → ℚ) (wy : J → ℚ) (a : A → I → ℚ) (b : A → J → ℚ)
    (c : B → I → ℚ) (d : B → J → ℚ) :
    (∑ i, ∑ j, wx i * wy j * (∑ t, a t i * b t j) * (∑ s, c s i * d s j)) =
      ∑ t, ∑ s, (∑ i, wx i * a t i * c s i) * (∑ j, wy j * b t j * d s j) := by
  classical
  calc
    _ = ∑ i, ∑ j, ∑ t, ∑ s, wx i * wy j * (a t i * b t j) * (c s i * d s j) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul,
        Finset.sum_comm (s := (Finset.univ : Finset B)) (t := (Finset.univ : Finset A))]
    _ = ∑ t, ∑ s, ∑ i, ∑ j, wx i * wy j * (a t i * b t j) * (c s i * d s j) := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset J)) (t := (Finset.univ : Finset A)),
        Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset A)),
        Finset.sum_comm (s := (Finset.univ : Finset J)) (t := (Finset.univ : Finset B)),
        Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset B))]
    _ = _ := by
      simp_rw [tensor_moment]

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand
