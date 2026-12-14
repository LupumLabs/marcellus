import Mathlib.Analysis.InnerProductSpace.PiL2
import Navier.FourierHilbertHypotheses

/-! Signed Gram row tests in Euclidean coordinates. -/

namespace Navier.SignedFourierGram

set_option autoImplicit false
set_option warningAsError true

variable {m n cap : ℕ} {grid : ℝ}

/-- Take the absolute value only after the signed column pairing. -/
def row (A : Fin m → Fin n → ℤ) (i : Fin n) : ℕ :=
  ∑ j : Fin n, (∑ k : Fin m, A k i * A k j).natAbs

noncomputable section

def decode (A : Fin m → Fin n → ℤ) (grid : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.of fun k i => (A k i : ℝ) / grid).toEuclideanLin.toContinuousLinearMap

@[simp] theorem decode_apply (A : Fin m → Fin n → ℤ) (grid : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    decode A grid x k = ∑ i : Fin n, ((A k i : ℝ) / grid) * x i := rfl

theorem decode_single (A : Fin m → Fin n → ℤ) (grid : ℝ) (i : Fin n) (k : Fin m) :
    decode A grid (EuclideanSpace.single i 1) k = (A k i : ℝ) / grid := by
  simp [PiLp.single_apply]

theorem gram_identity (A : Fin m → Fin n → ℤ) (x : Fin n → ℝ) :
    ∑ k : Fin m, (∑ i : Fin n, (A k i : ℝ) * x i) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ((∑ k : Fin m, A k i * A k j : ℤ) : ℝ) * x i * x j := by
  simp only [sq, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem gram_bound (A : Fin m → Fin n → ℤ) (hrow : ∀ i, row A i ≤ cap ^ 2)
    (x : Fin n → ℝ) :
    ∑ k : Fin m, (∑ i : Fin n, (A k i : ℝ) * x i) ^ 2 ≤
      (cap : ℝ) ^ 2 * ∑ i : Fin n, (x i) ^ 2 := by
  let K := fun i j : Fin n => |((∑ k : Fin m, A k i * A k j : ℤ) : ℝ)|
  have symm (i j : Fin n) : K i j = K j i := by simp only [K, mul_comm]
  have budget (i : Fin n) : ∑ j, K i j * 1 ≤ (cap : ℝ) ^ 2 * 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr (hrow i)
    simpa only [row, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, K, mul_one] using h
  rw [gram_identity]
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, K i j * |x i| * |x j| := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      dsimp only [K]
      rw [← abs_mul, ← abs_mul]
      exact le_abs_self _
    _ ≤ _ := by
      simpa only [sq_abs] using FourierHilbertHypotheses.symmetric_schur_test_bound
        K symm (fun _ _ => abs_nonneg _) (fun _ => 1) (fun _ => zero_lt_one) budget
        (fun i => |x i|)

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The squared norm identity accounts for all output coordinates in the target norm. -/
theorem opNorm_le_of_norm_sq (A : Fin m → Fin n → ℤ)
    (R : EuclideanSpace ℝ (Fin n) →L[ℝ] T) (hgrid : 0 < grid)
    (hrow : ∀ i, row A i ≤ cap ^ 2)
    (hR : ∀ x, ‖R x‖ ^ 2 = ∑ k : Fin m, (∑ i : Fin n, ((A k i : ℝ) / grid) * x i) ^ 2) :
    ‖R‖ ≤ (cap : ℝ) / grid := by
  refine R.opNorm_le_bound (by positivity) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hR]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, div_pow]
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq]
  exact div_le_div_of_nonneg_right (gram_bound A hrow x) (sq_nonneg _)

theorem opNorm_decode_le (A : Fin m → Fin n → ℤ) (hgrid : 0 < grid)
    (hrow : ∀ i, row A i ≤ cap ^ 2) :
    ‖decode A grid‖ ≤ (cap : ℝ) / grid := by
  apply opNorm_le_of_norm_sq A _ hgrid hrow
  intro x
  simp only [EuclideanSpace.real_norm_sq_eq, decode_apply]

/-- Charge any discrepancy between the actual map and the represented map. -/
theorem opNorm_le_of_norm_sq_with_error (A : Fin m → Fin n → ℤ)
    (R R₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] T) {ε : ℝ} (hgrid : 0 < grid)
    (hrow : ∀ i, row A i ≤ cap ^ 2)
    (hR₀ : ∀ x, ‖R₀ x‖ ^ 2 = ∑ k : Fin m, (∑ i : Fin n, ((A k i : ℝ) / grid) * x i) ^ 2)
    (herror : ‖R - R₀‖ ≤ ε) :
    ‖R‖ ≤ (cap : ℝ) / grid + ε :=
  (norm_le_norm_add_norm_sub' R R₀).trans
    (add_le_add (opNorm_le_of_norm_sq A R₀ hgrid hrow hR₀) herror)

/-- A Frobenius budget for the error columns in the target norm. -/
theorem opNorm_le_of_columns (E : EuclideanSpace ℝ (Fin n) →L[ℝ] T)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcols : ∑ i : Fin n, ‖E (EuclideanSpace.single i 1)‖ ^ 2 ≤ ε ^ 2) :
    ‖E‖ ≤ ε := by
  refine E.opNorm_le_bound hε fun x => ?_
  have expand : ∑ i, x i • E (EuclideanSpace.single i 1) = E x := by
    simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
      using congrArg E ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x)
  rw [← expand, mul_comm ε]
  calc
    _ ≤ ∑ i, ‖x i‖ * ‖E (EuclideanSpace.single i 1)‖ := by
      simpa only [norm_smul] using
        norm_sum_le Finset.univ (fun i => x i • E (EuclideanSpace.single i 1))
    _ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) *
        Real.sqrt (∑ i : Fin n, ‖E (EuclideanSpace.single i 1)‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => ‖x i‖) (fun i => ‖E (EuclideanSpace.single i 1)‖)
    _ ≤ _ := by
      rw [← EuclideanSpace.norm_eq]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hε, hcols⟩) (norm_nonneg _)

/-- Measure the rounding error on the finite coordinate columns. The norm identity
is needed only on the range of the actual map. -/
theorem opNorm_le_of_entry_error (A : Fin m → Fin n → ℤ)
    (R : EuclideanSpace ℝ (Fin n) →L[ℝ] T) (coord : Fin m → T →L[ℝ] ℝ)
    {ε : ℝ} (hgrid : 0 < grid) (hrow : ∀ i, row A i ≤ cap ^ 2)
    (hR : ∀ x, ‖R x‖ ^ 2 = ∑ k, (coord k (R x)) ^ 2) (hε : 0 ≤ ε)
    (herr : ∑ i : Fin n, ∑ k : Fin m,
      (coord k (R (EuclideanSpace.single i 1)) - (A k i : ℝ) / grid) ^ 2 ≤ ε ^ 2) :
    ‖R‖ ≤ (cap : ℝ) / grid + ε := by
  let B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k => (coord k).comp R)
  have hB (x : EuclideanSpace ℝ (Fin n)) (k : Fin m) : B x k = coord k (R x) := rfl
  have herr' : ‖B - decode A grid‖ ≤ ε := by
    apply opNorm_le_of_columns _ hε
    simpa only [EuclideanSpace.real_norm_sq_eq, sub_apply, PiLp.sub_apply, hB, decode_single]
      using herr
  have hbound := (norm_le_norm_add_norm_sub' B (decode A grid)).trans
    (add_le_add (opNorm_decode_le A hgrid hrow) herr')
  refine R.opNorm_le_bound (by positivity) fun x => ?_
  have hnorm : ‖R x‖ = ‖B x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hR, EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hnorm]
  exact (B.le_opNorm x).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

theorem opNorm_le_of_entries (A : Fin m → Fin n → ℤ)
    (R : EuclideanSpace ℝ (Fin n) →L[ℝ] T) (coord : Fin m → T →L[ℝ] ℝ)
    (hgrid : 0 < grid) (hrow : ∀ i, row A i ≤ cap ^ 2)
    (hR : ∀ x, ‖R x‖ ^ 2 = ∑ k, (coord k (R x)) ^ 2)
    (hentry : ∀ i k, coord k (R (EuclideanSpace.single i 1)) = (A k i : ℝ) / grid) :
    ‖R‖ ≤ (cap : ℝ) / grid := by
  simpa only [add_zero] using opNorm_le_of_entry_error A R coord hgrid hrow hR
    (le_refl 0) (by simp [hentry])

section Example

/-- The signed cross term is 4 - 2 - 2. -/
def cancellation : Fin 3 → Fin 2 → ℤ :=
  ![![2, 2], ![2, -1], ![1, -2]]

theorem cancellation_rows (i : Fin 2) :
    row cancellation i = 9 ∧ row (fun k j => |cancellation k j|) i = 17 := by
  fin_cases i <;> norm_num [row, cancellation, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.cons_val_two]

theorem cancellation_sharp : ‖decode cancellation 3‖ = 1 := by
  refine le_antisymm ?_ ?_
  · have hrow (i : Fin 2) : row cancellation i ≤ 3 ^ 2 := (cancellation_rows i).1.le
    simpa using opNorm_decode_le cancellation (by norm_num : (0 : ℝ) < 3) hrow
  · let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hx : ‖x‖ = 1 := by simp [x]
    have hy : ‖decode cancellation 3 x‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      norm_num [EuclideanSpace.real_norm_sq_eq, x, cancellation, PiLp.single_apply,
        Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_two]
    simpa only [hx, hy, mul_one] using (decode cancellation 3).le_opNorm x

end Example
end
end Navier.SignedFourierGram

/-- info: 'Navier.SignedFourierGram.opNorm_le_of_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SignedFourierGram.opNorm_le_of_norm_sq

/-- info: 'Navier.SignedFourierGram.opNorm_decode_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SignedFourierGram.opNorm_decode_le

/-- info: 'Navier.SignedFourierGram.opNorm_le_of_norm_sq_with_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SignedFourierGram.opNorm_le_of_norm_sq_with_error

/-- info: 'Navier.SignedFourierGram.opNorm_le_of_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SignedFourierGram.opNorm_le_of_columns

/-- info: 'Navier.SignedFourierGram.opNorm_le_of_entry_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SignedFourierGram.opNorm_le_of_entry_error

/-- info: 'Navier.SignedFourierGram.opNorm_le_of_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SignedFourierGram.opNorm_le_of_entries

/-- info: 'Navier.SignedFourierGram.cancellation_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SignedFourierGram.cancellation_sharp
