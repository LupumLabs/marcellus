import Max.Remeshing.RemeshingQuadraticEnvelopeGuardFaceControls

/-! # Integer numerators for the fixed guard-face mixed-row checker

The four native coordinates are the three state coordinates followed by the
constant read multiplier. Factors and face multipliers have denominator five,
so their quadratic products and the fixed generator derivative use denominator
twenty-five.
-/

namespace Max.GuardFaceEnvelopeReplayCapture

open Max.RemeshingQuadraticEnvelope
open Max.RemeshingQuadraticEnvelope.GuardFaceControls
open Matrix
open scoped BigOperators Matrix

set_option autoImplicit false

def pieceNumerator (i : Fin 3) (a b : Aug) : ℤ := (triple i a b).num

def derivativeNumerator (m : Fin 2) (i : Fin 3) (a b : Aug) : ℤ :=
  (25 * generatorDerivative (generator m) (triple i) a b).num

private theorem piece_cast : ∀ i a b, (pieceNumerator i a b : ℚ) = triple i a b := by
  decide +kernel

private theorem derivative_cast : ∀ m i a b, (derivativeNumerator m i a b : ℚ) =
    25 * generatorDerivative (generator m) (triple i) a b := by
  decide +kernel

/-- Weights are unsigned integers. Each signed row entry is measured in fifths. -/
def fifthsMatrix (r : Aug → Aug → ℤ) : Form Aug := fun a b => (r a b : ℚ) / 5

def fifthsFactor (w : Aug → ℕ) (r : Aug → Aug → ℤ) : PsdFactor Aug :=
  ⟨fun k => (w k : ℚ), fifthsMatrix r⟩

def gramNumerator (w : Aug → ℕ) (r : Aug → Aug → ℤ) (a b : Aug) : ℤ :=
  ∑ k, (w k : ℤ) * r k a * r k b

def correctionNumerator (w : Aug → ℕ) (r t : Aug → Aug → ℤ) (a b : Aug) : ℤ :=
  ∑ k, ((w k : ℤ) * r k a * t k b + t k a * ((w k : ℤ) * r k b))

def rateNumerator (m : Fin 2) (i : Fin 3) (rates : Fin 3 → ℕ) (a b : Aug) : ℤ :=
  25 * (∑ j, (rates j : ℤ) * (pieceNumerator j a b - pieceNumerator i a b)) -
    derivativeNumerator m i a b

theorem sum_aug_int (f : Aug → ℤ) : (∑ k, f k) =
    f (.inl 0) + f (.inl 1) + f (.inl 2) + f (.inr ()) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_three]

private theorem gram_cast (w : Aug → ℕ) (r : Aug → Aug → ℤ) (a b : Aug) :
    (gramNumerator w r a b : ℚ) = 25 *
      (((fifthsFactor w r).rows)ᵀ * diagonal (fifthsFactor w r).weights *
        (fifthsFactor w r).rows) a b := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  simp only [gramNumerator, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal]
  simp only [transpose_apply, fifthsFactor, fifthsMatrix]
  ring

private theorem correction_cast (w : Aug → ℕ) (r t : Aug → Aug → ℤ) (a b : Aug) :
    (correctionNumerator w r t a b : ℚ) = 25 *
      guardFaceCorrection (fifthsFactor w r) (fifthsMatrix t) a b := by
  let C := diagonal (fifthsFactor w r).weights * (fifthsFactor w r).rows
  change _ = 25 * (Cᵀ * fifthsMatrix t + (fifthsMatrix t)ᵀ * C) a b
  simp only [correctionNumerator, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [transpose_apply, C, Matrix.diagonal_mul, fifthsFactor, fifthsMatrix]
  ring

private theorem rate_cast (m : Fin 2) (i : Fin 3) (rates : Fin 3 → ℕ) (a b : Aug) :
    (rateNumerator m i rates a b : ℚ) = 25 *
      generatorResidual (generator m) triple i (fun k => (rates k : ℚ)) a b := by
  simp only [rateNumerator, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
    Int.cast_natCast, piece_cast, derivative_cast, generatorResidual, Matrix.sub_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem checkPsd_of_scaled (h : Form Aug) (w : Aug → ℕ) (r : Aug → Aug → ℤ)
    (entries : ∀ a b, 25 * h a b = (gramNumerator w r a b : ℚ)) :
    checkPsd h (fifthsFactor w r) = true := by
  apply decide_eq_true
  refine ⟨fun k => Nat.cast_nonneg (w k), ?_⟩
  ext a b
  exact mul_left_cancel₀ (by norm_num : (25 : ℚ) ≠ 0)
    ((entries a b).trans (gram_cast w r a b))

/-- Entrywise equality of the native integer numerators entails exact PSD
replay and nonnegative generator rates for the entire nonnegative-rate row. -/
theorem check_rate_of_entries (m : Fin 2) (i : Fin 3) (rates : Fin 3 → ℕ)
    (w : Aug → ℕ) (r : Aug → Aug → ℤ)
    (entries : ∀ a b, rateNumerator m i rates a b = gramNumerator w r a b) :
    checkActiveGeneratorRow (generator m) triple i
      (.rate ⟨fun k => (rates k : ℚ), fifthsFactor w r⟩) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact @decide_eq_true _ Fintype.decidableForallFintype (fun k => Nat.cast_nonneg (rates k))
  · apply checkPsd_of_scaled
    intro a b
    rw [← rate_cast, entries]

/-- The same integer scale replays both the dominating difference and the
multiplier-corrected derivative residual of a guard-face row. -/
theorem check_guard_of_entries (m : Fin 2) (i d : Fin 3) (wf wr : Aug → ℕ)
    (f t r : Aug → Aug → ℤ)
    (dominance : ∀ a b, 25 * (pieceNumerator d a b - pieceNumerator i a b) =
      gramNumerator wf f a b)
    (residual : ∀ a b, correctionNumerator wf f t a b - derivativeNumerator m i a b =
      gramNumerator wr r a b) :
    checkActiveGeneratorRow (generator m) triple i
      (.guardFace ⟨d, fifthsFactor wf f, fifthsMatrix t, fifthsFactor wr r⟩) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply checkPsd_of_scaled
    intro a b
    rw [← dominance]
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, piece_cast, Matrix.sub_apply]
  · apply checkPsd_of_scaled
    intro a b
    rw [← residual]
    simp only [Int.cast_sub, correction_cast, derivative_cast, Matrix.sub_apply, mul_sub]

end Max.GuardFaceEnvelopeReplayCapture
