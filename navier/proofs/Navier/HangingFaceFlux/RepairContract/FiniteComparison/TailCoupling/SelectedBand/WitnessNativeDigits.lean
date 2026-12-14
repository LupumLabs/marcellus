import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessModal
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessNativeExpansion

/-! Integer axis transforms for the native weighted transpose. The two parity prefixes
certify all differentiated-axis outputs with one linear scan. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessNativeDigits

open Finset WitnessFields WitnessTensor

def transposeNumerator (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  weightedNumerator (fun j => derivativeEntry j n) a (fun _ => 1) n

@[simp] theorem transpose_zero (a : ℕ → ℤ) : transposeNumerator a 0 = 0 := rfl

@[simp] theorem transpose_one (a : ℕ → ℤ) : transposeNumerator a 1 = 2 * a 0 := by
  simp [transposeNumerator, weightedNumerator_eq, derivativeEntry]

theorem transpose_step (a : ℕ → ℤ) (n : ℕ) :
    transposeNumerator a (n+2) = transposeNumerator a n + 2*(2*((n:ℤ)+1)+1)*a (n+1) := by
  simp only [transposeNumerator, weightedNumerator_eq, mul_one]
  rw [sum_range_succ (n := n+1), sum_range_succ (n := n)]
  have h₀ : derivativeEntry n (n+2) = 0 := by
    rw [derivativeEntry, if_neg (fun h => by omega)]
  have h₁ : derivativeEntry (n+1) (n+2) = 2*(2*((n:ℤ)+1)+1) := by
    rw [derivativeEntry, if_pos ⟨by omega, by omega⟩, Nat.cast_add, Nat.cast_one]
  have hpre : (∑ j ∈ range n, derivativeEntry j (n+2)*a j) =
      ∑ j ∈ range n, derivativeEntry j n*a j := by
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    simp only [derivativeEntry, show j < n+2 by omega, h, true_and]
    rw [show (n+2+j)%2 = (n+j)%2 by omega]
  rw [h₀, h₁, hpre, zero_mul, add_zero]

def transposeCheck (a b : ℕ → ℤ) (n : ℕ) : Bool :=
  (b 0 == 0) && (b 1 == 2*a 0) && WitnessDigits.all (fun j =>
    b (j+2) == b j + 2*(2*((j:ℤ)+1)+1)*a (j+1)) n

theorem transpose_of_check {a b : ℕ → ℤ} {n : ℕ} (h : transposeCheck a b n = true)
    (i : ℕ) (hi : i < n+2) : b i = transposeNumerator a i := by
  simp only [transposeCheck, Bool.and_eq_true, beq_iff_eq] at h
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _ | _ | j
    · simpa using h.1.1
    · simpa using h.1.2
    · have hj : j < n := by omega
      have hs := WitnessDigits.prefix_eq n (fun x => b (x+2))
        (fun x => b x + 2*(2*((x:ℤ)+1)+1)*a (x+1)) h.2 j hj
      rw [hs, ih j (by omega) (by omega), transpose_step]

theorem transpose_value {d : ℕ} (a : ℕ → ℤ) (e n : ℕ) (hn : n ≤ d) :
    dyadic e (transposeNumerator a n) =
      derivativeTranspose (fun j : Fin d => dyadic e (a j)) n := by
  unfold dyadic transposeNumerator derivativeTranspose
  simp only [weightedNumerator_eq, mul_one, Int.cast_sum, Int.cast_mul, sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun j => (a j : ℚ)/2^e * (derivativeEntry j n : ℚ)) d]
  calc
    _ = ∑ i ∈ range n, (a i : ℚ)/2^e * (derivativeEntry i n : ℚ) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      apply sum_subset (range_mono hn)
      intro i _ hi
      have h : ¬ i < n := by simpa using hi
      simp [derivativeEntry, h]

/-- Apply one axis of the inverse Legendre mass. The cell area is a separate scalar. -/
def oddWeighted (a : Axis) : Axis := ⟨a.exponent, fun i => (2*(i:ℤ)+1)*a.numerator i⟩

@[simp] theorem oddWeighted_value (a : Axis) (i : ℕ) :
    (oddWeighted a).value i = a.value i * (2*(i:ℚ)+1) := by
  simp only [oddWeighted, Axis.value, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast]
  ring

def endpoint (upper : Bool) : Axis := ⟨0, fun j => if upper then 1 else (-1 : ℤ)^j⟩

@[simp] theorem endpoint_value (upper : Bool) (i : ℕ) :
    (endpoint upper).value i = if upper then 1 else (-1 : ℚ)^i := by
  cases upper <;> simp [endpoint, Axis.value]

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessNativeDigits
