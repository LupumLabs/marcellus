import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessDigits
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessExpansion
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessTensor

/-! One-dimensional coordinate identities used to bind the separated factors to the
original polynomial packet. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessModal

open Finset Polynomial WitnessFields

noncomputable section

def synthesis (n : ℕ) (a : ℕ → ℚ) : ℚ[X] :=
  ∑ i ∈ range n, a i • packetPolynomial i

theorem coordinate_synthesis (n : ℕ) (a : ℕ → ℚ) (j : ℕ) :
    residualCoordinate j (synthesis n a) = if j < n then a j else 0 := by
  simp only [synthesis, map_sum, map_smul, residualCoordinate_mode, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, mem_range]

theorem coordinate_derivative (n : ℕ) (a : ℕ → ℚ) (j : ℕ) :
    residualCoordinate j (synthesis n a).derivative =
      ∑ i ∈ range n, a i * (derivativeEntry j i : ℚ) := by
  simp only [synthesis, map_sum, map_smul, residualCoordinate_derivative, smul_eq_mul]

theorem coordinate_half (n : ℕ) (a : ℕ → ℚ) (up : Bool) (j : ℕ) :
    residualCoordinate j (packetHalf up (synthesis n a)) = ∑ i ∈ range n, a i * halfEntry up j i := by
  simp only [synthesis, halfEntry, packetHalf, Polynomial.sum_comp, smul_comp, map_sum, map_smul,
    smul_eq_mul]

def bubbleNumerator (v : ℕ → ℤ) (j : ℕ) : ℤ := (if 2 ≤ j then v (j-2) else 0) - v j

def bubbleDerivativeNumerator (v : ℕ → ℤ) (j : ℕ) : ℤ :=
  if j = 0 then 0 else (2*(j:ℤ)+1) * v (j-1)

private theorem one_shift_sum (v : ℕ → ℚ) (k q j : ℕ) :
    (∑ i ∈ range k, v i * (if j = i+q then 1 else 0)) =
      if q ≤ j ∧ j-q < k then v (j-q) else 0 := by
  by_cases h : q ≤ j ∧ j-q < k
  · rw [if_pos h, sum_eq_single (j-q)]
    · simp [Nat.sub_add_cancel h.1]
    · intro i _ hi
      simp [show j ≠ i+q by omega]
    · intro hn
      exact (hn (mem_range.mpr h.2)).elim
  · rw [if_neg h]
    apply sum_eq_zero
    intro i hi
    have hil := mem_range.mp hi
    simp [show j ≠ i+q by omega]

private theorem trace_coord (v : ℕ → ℚ) (n j : ℕ) :
    residualCoordinate j (tracePolynomial (fun i : Fin n => v i)) =
      (1/2 : ℚ) * ((if 2 ≤ j ∧ j-2 < n then v (j-2) else 0) - (if j < n then v j else 0)) := by
  unfold tracePolynomial bubblePolynomial
  simp only [map_sum, map_smul, map_sub, smul_eq_mul, residualCoordinate_mode]
  rw [Fin.sum_univ_eq_sum_range (fun i => v i * (1/2 *
    ((if j = i+2 then 1 else 0) - if j = i then 1 else 0))) n]
  simp_rw [mul_left_comm (v _) (1/2 : ℚ), mul_sub (v _)]
  rw [← mul_sum, sum_sub_distrib, one_shift_sum v n 2 j]
  have hs := one_shift_sum v n 0 j
  simp only [Nat.add_zero, zero_le, Nat.sub_zero, true_and] at hs
  rw [hs]

private theorem bubble_derivative (i : ℕ) :
    (bubblePolynomial i).derivative = ((2*(i : ℚ)+3)) • packetPolynomial (i+1) := by
  rw [bubblePolynomial, derivative_smul, derivative_sub, packet_derivative_difference, add_sub_cancel_left,
    ← smul_eq_C_mul, smul_smul]
  congr 1
  ring

theorem trace_coordinates (v : WitnessDigits.Vector) (e j : ℕ) :
    residualCoordinate j (tracePolynomial (fun i : Fin v.size => dyadic e (v.at i))) =
      dyadic (e+1) (bubbleNumerator v.at j) := by
  rw [trace_coord (fun i => dyadic e (v.at i)) v.size j]
  have erase (i : ℕ) : (if i < v.size then dyadic e (v.at i) else 0) = dyadic e (v.at i) := by
    split
    · rfl
    · rename_i hi
      rw [v.outside _ (Nat.le_of_not_lt hi)]
      simp [dyadic]
  rw [erase]
  by_cases hj : 2 ≤ j
  · simp only [hj,true_and,bubbleNumerator,if_true,Int.cast_sub,dyadic,pow_succ]
    change _ * ((if j-2 < v.size then dyadic e (v.at (j-2)) else 0) - _) = _
    rw [erase]
    unfold dyadic
    ring
  · simp [hj,bubbleNumerator,dyadic,pow_succ]
    ring

theorem trace_derivative_coordinates (v : WitnessDigits.Vector) (e j : ℕ) :
    residualCoordinate j (tracePolynomial (fun i : Fin v.size => dyadic e (v.at i))).derivative =
      dyadic e (bubbleDerivativeNumerator v.at j) := by
  unfold tracePolynomial
  simp only [bubble_derivative, map_sum, map_smul, smul_eq_mul, residualCoordinate_mode]
  rw [Fin.sum_univ_eq_sum_range (fun i => dyadic e (v.at i) *
    ((2*(i:ℚ)+3) * if j=i+1 then 1 else 0)) v.size]
  simp_rw [← mul_assoc]
  rw [one_shift_sum (fun i => dyadic e (v.at i) * (2*(i : ℚ)+3)) v.size 1 j]
  by_cases hj : j=0
  · subst j
    simp [bubbleDerivativeNumerator,dyadic]
  by_cases h : j-1 < v.size
  · simp only [show 1 ≤ j by omega, h, and_self, if_true, bubbleDerivativeNumerator, hj, if_false,
      dyadic, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast, Nat.cast_sub (show 1 ≤ j by omega),
      Nat.cast_one]
    ring
  · simp [h, bubbleDerivativeNumerator, hj, dyadic, v.outside _ (Nat.le_of_not_lt h)]

end

open WitnessTensor

/-- Integer factors for a univariate polynomial and its derivative in the same mode basis. -/
structure ScalarAxis (p : ℚ[X]) where
  value : Axis
  derivative : Axis
  coord : ∀ i, value.value i = residualCoordinate i p
  derivCoord : ∀ i, derivative.value i = residualCoordinate i p.derivative

def ScalarAxis.bubbles (v : WitnessDigits.Vector) (e : ℕ) :
    ScalarAxis (tracePolynomial (fun i : Fin v.size => dyadic e (v.at i))) where
  value := ⟨e+1, bubbleNumerator v.at⟩
  derivative := ⟨e, bubbleDerivativeNumerator v.at⟩
  coord i := (trace_coordinates v e i).symm
  derivCoord i := (trace_derivative_coordinates v e i).symm

def derivativeNumerator (v : WitnessDigits.Vector) (j : ℕ) : ℤ :=
  weightedNumerator (derivativeEntry j) v.at (fun _ => 1) v.size

def ScalarAxis.literal (v : WitnessDigits.Vector) (e : ℕ) :
    ScalarAxis (synthesis v.size (fun j => dyadic e (v.at j))) where
  value := Axis.ofVector v e
  derivative := ⟨e, derivativeNumerator v⟩
  coord i := by
    rw [coordinate_synthesis]
    by_cases hi : i < v.size
    · rw [if_pos hi]
      rfl
    · simp [hi, Axis.ofVector, Axis.value, v.outside i (Nat.le_of_not_lt hi)]
  derivCoord i := by
    rw [coordinate_derivative]
    simp only [derivativeNumerator, Axis.value, weightedNumerator_eq, mul_one, Int.cast_sum,
      Int.cast_mul, Finset.sum_div, dyadic]
    apply sum_congr rfl
    intro j _
    ring

def Axis.timesDyadic (a : Axis) (v : ℤ) (e : ℕ) : Axis :=
  ⟨a.exponent+e, fun i => v*a.numerator i⟩

theorem value_timesDyadic (a : Axis) (v : ℤ) (e i : ℕ) :
    (Axis.timesDyadic a v e).value i = dyadic e v * a.value i := by
  simp only [Axis.timesDyadic, Axis.value, dyadic, Int.cast_mul, pow_add]
  ring

def ScalarAxis.scale {p : ℚ[X]} (a : ScalarAxis p) (m : ℤ) (e : ℕ) :
    ScalarAxis (dyadic e m • p) where
  value := Axis.timesDyadic a.value m e
  derivative := Axis.timesDyadic a.derivative m e
  coord i := by rw [value_timesDyadic, a.coord, map_smul, smul_eq_mul]
  derivCoord i := by rw [value_timesDyadic, a.derivCoord, derivative_smul, map_smul, smul_eq_mul]

/-- Replace a computed axis by a compact literal after checking its finite support. -/
theorem axis_of_prefix_eq (u v : WitnessDigits.Vector) (e n : ℕ) (hu : u.size ≤ n)
    (hv : v.size ≤ n) (h : WitnessDigits.all (fun i => u.at i == v.at i) n = true) :
    Axis.ofVector u e = Axis.ofVector v e := by
  have eq : u.at = v.at := by
    funext i
    by_cases hi : i < n
    · exact WitnessDigits.prefix_eq _ _ _ h _ hi
    · have hn := Nat.le_of_not_lt hi
      rw [u.outside i (hu.trans hn), v.outside i (hv.trans hn)]
  simp [Axis.ofVector, eq]

/-- Validate two equivalent dyadic encodings on exactly the retained coordinate cap. -/
def axesAgree (a b : Axis) (n : ℕ) : Bool :=
  let common := max a.exponent b.exponent
  WitnessDigits.all (fun i => (a.numerator i <<< (common-a.exponent)) ==
    (b.numerator i <<< (common-b.exponent))) n

theorem value_eq_of_axesAgree {a b : Axis} {n : ℕ} (h : axesAgree a b n = true)
    (i : ℕ) (hi : i < n) : a.value i = b.value i := by
  let common := max a.exponent b.exponent
  have hnum := WitnessDigits.prefix_eq n
    (fun j => a.numerator j <<< (common-a.exponent))
    (fun j => b.numerator j <<< (common-b.exponent)) h i hi
  have hcast := congrArg (fun z : ℤ => (z : ℚ)) hnum
  simp only [Int.shiftLeft_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at hcast
  have scale (e : ℕ) (he : e ≤ common) : (2:ℚ)^common = 2^e*2^(common-e) := by
    rw [← pow_add, Nat.add_sub_of_le he]
  have hx : (a.numerator i : ℚ)*2^(common-a.exponent)/2^common = a.value i := by
    rw [Axis.value, scale a.exponent (le_max_left _ _)]
    exact mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0))
  have hy : (b.numerator i : ℚ)*2^(common-b.exponent)/2^common = b.value i := by
    rw [Axis.value, scale b.exponent (le_max_right _ _)]
    exact mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0))
  rw [← hx, ← hy, hcast]

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessModal
