import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.ChebyshevResponse
import Mathlib.Tactic.Module

/-! One-sided comparison of the retained scores in a common comparison space. -/

namespace Navier.RegisteredSchur

noncomputable section

open Polynomial
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The score in one retained direction. Each load is applied to the entire direction. -/
def responseScore (A : H →ₗ[ℝ] H) (B : F →ₗ[ℝ] H) (D : F →ₗ[ℝ] F)
    (Y : F →ₗ[ℝ] H) (v : F) : ℝ :=
  inner ℝ (D v) v - 2 * inner ℝ (B v) (Y v) + inner ℝ (A (Y v)) (Y v)

/-- The signed expansion keeps the whole target eliminated operator in the final square. -/
theorem responseScore_sub_eq (A₀ A₁ : H →ₗ[ℝ] H) (B₀ B₁ : F →ₗ[ℝ] H)
    (D₀ D₁ : F →ₗ[ℝ] F) (Y₀ Y₁ : F →ₗ[ℝ] H) (hSymm : A₁.IsSymmetric) (v : F) :
    let dB := (B₁ - B₀) v
    let dY := (Y₁ - Y₀) v
    let action := (A₁ - A₀) (Y₀ v)
    let residual := B₀ v - A₀ (Y₀ v)
    responseScore A₁ B₁ D₁ Y₁ v - responseScore A₀ B₀ D₀ Y₀ v =
      inner ℝ ((D₁ - D₀) v) v - 2 * inner ℝ dB (Y₀ v) + inner ℝ action (Y₀ v) -
        2 * inner ℝ (residual + dB - action) dY + inner ℝ (A₁ dY) dY := by
  simp only [responseScore, LinearMap.sub_apply, map_sub, inner_sub_left, inner_sub_right,
    inner_add_left]
  rw [hSymm (Y₀ v) (Y₁ v), real_inner_comm (Y₀ v) (A₁ (Y₁ v))]
  ring

private theorem abs_inner_le_scaled {x y : H} {a b s : ℝ}
    (hx : ‖x‖ ≤ a * s) (hy : ‖y‖ ≤ b * s) : |inner ℝ x y| ≤ a * b * s ^ 2 := by
  calc
    _ ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm _ _
    _ ≤ (a * s) * (b * s) := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
    _ = _ := by ring

/-- A sufficient directional debit from the signed expansion and the response estimate. -/
theorem responseScore_sub_ge (A₀ A₁ : H →ₗ[ℝ] H) (B₀ B₁ : F →ₗ[ℝ] H)
    (D₀ D₁ : F →ₗ[ℝ] F) (Y₀ Y₁ : F →ₗ[ℝ] H) (hSymm : A₁.IsSymmetric)
    (hPos : ∀ w, 0 ≤ inner ℝ (A₁ w) w) (v : F) {d b ξ L R e : ℝ}
    (hD : |inner ℝ ((D₁ - D₀) v) v| ≤ d * ‖v‖ ^ 2)
    (hB : ‖(B₁ - B₀) v‖ ≤ b * ‖v‖)
    (hAction : ‖(A₁ - A₀) (Y₀ v)‖ ≤ ξ * ‖v‖)
    (hY₀ : ‖Y₀ v‖ ≤ L * ‖v‖)
    (hResidual : ‖B₀ v - A₀ (Y₀ v)‖ ≤ R * ‖v‖)
    (hY : ‖(Y₁ - Y₀) v‖ ≤ e * ‖v‖) :
    -(d + 2 * L * b + L * ξ + 2 * (R + b + ξ) * e) * ‖v‖ ^ 2 ≤
      responseScore A₁ B₁ D₁ Y₁ v - responseScore A₀ B₀ D₀ Y₀ v := by
  have hCrossLoad := (le_abs_self _).trans (abs_inner_le_scaled hB hY₀)
  have hCrossAction := (neg_le_neg (abs_inner_le_scaled hAction hY₀)).trans (neg_abs_le _)
  have hCrossRetained := (neg_le_neg hD).trans (neg_abs_le _)
  have hSum : ‖B₀ v - A₀ (Y₀ v) + (B₁ - B₀) v - (A₁ - A₀) (Y₀ v)‖ ≤
      (R + b + ξ) * ‖v‖ := by
    calc
      _ ≤ ‖B₀ v - A₀ (Y₀ v)‖ + ‖(B₁ - B₀) v‖ + ‖(A₁ - A₀) (Y₀ v)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by rw [add_mul, add_mul]; exact add_le_add (add_le_add hResidual hB) hAction
  have hCrossResponse := (le_abs_self _).trans (abs_inner_le_scaled hSum hY)
  rw [responseScore_sub_eq _ _ _ _ _ _ _ _ hSymm]
  linarith only [hCrossRetained, hCrossLoad, hCrossAction, hCrossResponse, hPos ((Y₁ - Y₀) v)]

/-- The uniform score debit with the terminal action on the twenty-sixth reference response. -/
theorem responseScore_sub_ge_312 (A₀ A₁ : H →ₗ[ℝ] H) (B₀ B₁ : F →ₗ[ℝ] H)
    (D₀ D₁ : F →ₗ[ℝ] F) (Y₀ Y₁ : F →ₗ[ℝ] H) (hSymm : A₁.IsSymmetric)
    (hPos : ∀ w, 0 ≤ inner ℝ (A₁ w) w) (v : F) {u : ℝ} (hu : 0 ≤ u)
    (hD : |inner ℝ ((D₁ - D₀) v) v| ≤ u * ‖v‖ ^ 2)
    (hB : ‖(B₁ - B₀) v‖ ≤ u * ‖v‖)
    (hAction26 : ‖(A₁ - A₀) (Y₀ v)‖ ≤ u * ‖v‖)
    (hY₀ : ‖Y₀ v‖ ≤ 100 * ‖v‖)
    (hResidual : ‖B₀ v - A₀ (Y₀ v)‖ ≤ 27 / 2000 * ‖v‖)
    (hY : ‖(Y₁ - Y₀) v‖ ≤ (400 * u) * ‖v‖) :
    -(312 * u + 1600 * u ^ 2) * ‖v‖ ^ 2 ≤
      responseScore A₁ B₁ D₁ Y₁ v - responseScore A₀ B₀ D₀ Y₀ v := by
  refine le_trans ?_ (responseScore_sub_ge A₀ A₁ B₀ B₁ D₀ D₁ Y₀ Y₁ hSymm hPos v
    hD hB hAction26 hY₀ hResidual hY)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply neg_le_neg
  nlinarith only [hu]

section Recurrence

private theorem two_eq_C_two : (2 : ℝ[X]) = C (2 : ℝ) := (C_eq_natCast 2).symm

/-- The Chebyshev polynomial of the second kind evaluated at the target recurrence map. -/
def responsePropagator (Z : H →ₗ[ℝ] H) (k : ℤ) : H →ₗ[ℝ] H :=
  (Chebyshev.U ℝ k).aeval Z

private theorem responsePropagator_neg_one (Z : H →ₗ[ℝ] H) (w : H) :
    responsePropagator Z (-1) w = 0 := by simp [responsePropagator, Chebyshev.U_neg_one]

private theorem responsePropagator_zero (Z : H →ₗ[ℝ] H) (w : H) :
    responsePropagator Z 0 w = w := by simp [responsePropagator]

private theorem responsePropagator_add_two (Z : H →ₗ[ℝ] H) (k : ℤ) (w : H) :
    responsePropagator Z (k + 2) w =
      (2 : ℝ) • Z (responsePropagator Z (k + 1) w) - responsePropagator Z k w := by
  simp only [responsePropagator, Chebyshev.U_add_two, two_eq_C_two,
    map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply]

/-- The exact finite Green function, with `force j` entering at step `j + 2`. -/
theorem forcedResponse_eq (Z : H →ₗ[ℝ] H) (x force : ℕ → H) (hZero : x 0 = 0)
    (hRecurrence : ∀ j, x (j + 2) = (2 : ℝ) • Z (x (j + 1)) - x j + force j) (n : ℕ) :
    x n = responsePropagator Z ((n : ℤ) - 1) (x 1) +
      ∑ j ∈ Finset.range n, responsePropagator Z ((n : ℤ) - 2 - j) (force j) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [responsePropagator, Chebyshev.U_neg_one] using hZero
  | one => simp [responsePropagator, Chebyshev.U_zero, Chebyshev.U_neg_one]
  | more n ih₀ ih₁ =>
    have hInitial := responsePropagator_add_two Z ((n : ℤ) - 1) (x 1)
    have hTerm (j : ℕ) := responsePropagator_add_two Z ((n : ℤ) - 2 - j) (force j)
    rw [hRecurrence, ih₀, ih₁, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ (n := n)]
    simp only [Int.natCast_add, Int.natCast_one, Nat.cast_ofNat]
    rw [show (n : ℤ) + 1 - 2 - n = -1 by omega,
      show (n : ℤ) + 2 - 2 - n = 0 by omega,
      show (n : ℤ) + 2 - 2 - ((n : ℤ) + 1) = -1 by omega]
    simp only [responsePropagator_neg_one, responsePropagator_zero, add_zero, map_add, map_sum, smul_add,
      Finset.smul_sum]
    have hSum :
        (∑ j ∈ Finset.range n, (2 : ℝ) • Z
          (responsePropagator Z ((n : ℤ) + 1 - 2 - j) (force j))) -
          (∑ j ∈ Finset.range n, responsePropagator Z ((n : ℤ) - 2 - j) (force j)) =
          ∑ j ∈ Finset.range n, responsePropagator Z ((n : ℤ) + 2 - 2 - j) (force j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (n : ℤ) + 1 - 2 - j = (n : ℤ) - 2 - j + 1 by omega,
        show (n : ℤ) + 2 - 2 - j = (n : ℤ) - 2 - j + 2 by omega]
      exact (hTerm j).symm
    have hLead : (2 : ℝ) • Z (responsePropagator Z ((n : ℤ) + 1 - 1) (x 1)) -
        responsePropagator Z ((n : ℤ) - 1) (x 1) =
        responsePropagator Z ((n : ℤ) + 2 - 1) (x 1) := by
      rw [show (n : ℤ) + 1 - 1 = (n : ℤ) - 1 + 1 by omega,
        show (n : ℤ) + 2 - 1 = (n : ℤ) - 1 + 2 by omega]
      exact hInitial.symm
    rw [← hLead, ← hSum]
    abel

/-- Linear growth in the lag transfers a forced recurrence without a repeated forward norm loss. -/
theorem forcedResponse_norm_le (Z : H →ₗ[ℝ] H) (x force : ℕ → H) (hZero : x 0 = 0)
    (hRecurrence : ∀ j, x (j + 2) = (2 : ℝ) • Z (x (j + 1)) - x j + force j) (n : ℕ)
    (hPropagator : ∀ (k : ℕ), k ≤ n → ∀ w, ‖responsePropagator Z k w‖ ≤ (k + 1 : ℝ) * ‖w‖) :
    ‖x (n + 1)‖ ≤ (n + 1 : ℝ) * ‖x 1‖ +
      ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * ‖force j‖ := by
  rw [forcedResponse_eq Z x force hZero hRecurrence, Finset.sum_range_succ]
  simp only [Int.natCast_add, Int.natCast_one, add_sub_cancel_right,
    show (n : ℤ) + 1 - 2 - n = -1 by omega, responsePropagator_neg_one, add_zero]
  refine (norm_add_le _ _).trans (add_le_add (hPropagator n le_rfl _) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hjn := Finset.mem_range.mp hj
  have hIndex : (n : ℤ) + 1 - 2 - j = ((n - 1 - j : ℕ) : ℤ) := by omega
  have hWeight : ((n - 1 - j : ℕ) : ℝ) + 1 = ((n - j : ℕ) : ℝ) := by
    exact_mod_cast (show n - 1 - j + 1 = n - j by omega)
  rw [hIndex, ← hWeight]
  exact hPropagator (n - 1 - j) (by omega) _

end Recurrence

section PreferredResponse

/-- The registered response on the eliminated interval `[1/200, 73/100]`. -/
def preferredResponse (A : H →ₗ[ℝ] H) (B : F →ₗ[ℝ] H) (n : ℕ) : F →ₗ[ℝ] H :=
  ((chebyshevInversePolynomial n (1 / 200) (73 / 100)).aeval A).comp B

/-- The first-kind Chebyshev denominator at the shared interval's affine image of zero. -/
def responseDenominator (n : ℕ) : ℝ := (Chebyshev.T ℝ n).eval (147 / 145)

private theorem registeredDenominator_eq (n : ℕ) :
    chebyshevDenominator n (1 / 200) (73 / 100) = responseDenominator n := by
  unfold chebyshevDenominator responseDenominator
  congr 1
  norm_num

theorem responseDenominator_pos (n : ℕ) : 0 < responseDenominator n := by
  rw [← registeredDenominator_eq]
  exact chebyshevDenominator_pos n (by norm_num) (by norm_num)

private theorem responseDenominator_add_two (n : ℕ) :
    responseDenominator (n + 2) = 2 * (147 / 145) * responseDenominator (n + 1) -
      responseDenominator n := by
  simp only [responseDenominator, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Chebyshev.T_add_two, eval_sub, eval_mul, eval_ofNat, eval_X]

private def responseArgumentPolynomial : ℝ[X] := C (147 / 145) - C (80 / 29) * X

/-- The target recurrence map, with the spectral interval sent to `[-1,1]`. -/
def responseArgument (A : H →ₗ[ℝ] H) : H →ₗ[ℝ] H := responseArgumentPolynomial.aeval A

theorem responseArgument_apply (A : H →ₗ[ℝ] H) (w : H) :
    responseArgument A w = (147 / 145 : ℝ) • w - (80 / 29 : ℝ) • A w := by
  simp only [responseArgument, responseArgumentPolynomial, map_sub, map_mul, aeval_C, aeval_X,
    LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
    LinearMap.smul_apply, Module.End.one_apply]

private def scaledResponsePolynomial (n : ℕ) : ℝ[X] :=
  C (responseDenominator n) * chebyshevInversePolynomial n (1 / 200) (73 / 100)

private theorem X_mul_scaledResponsePolynomial (n : ℕ) :
    X * scaledResponsePolynomial n =
      C (responseDenominator n) - (Chebyshev.T ℝ n).comp responseArgumentPolynomial := by
  rw [scaledResponsePolynomial, mul_left_comm, X_mul_chebyshevInversePolynomial n
    (by norm_num) (by norm_num), chebyshevResidualPolynomial, registeredDenominator_eq,
    show ((1 / 200 + 73 / 100) / (73 / 100 - 1 / 200) : ℝ) = 147 / 145 by norm_num,
    show (2 / (73 / 100 - 1 / 200) : ℝ) = 80 / 29 by norm_num]
  rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (responseDenominator_pos n).ne',
    C_1, one_mul]
  rfl

private theorem scaledResponsePolynomial_zero : scaledResponsePolynomial 0 = 0 := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  simp [X_mul_scaledResponsePolynomial, responseDenominator]

private theorem scaledResponsePolynomial_one : scaledResponsePolynomial 1 = C (80 / 29) := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  simp only [X_mul_scaledResponsePolynomial, responseDenominator, Nat.cast_one, Chebyshev.T_one,
    eval_X, X_comp, responseArgumentPolynomial, sub_sub_cancel]
  exact mul_comm _ _

private theorem scaledResponsePolynomial_add_two (n : ℕ) :
    scaledResponsePolynomial (n + 2) = 2 * responseArgumentPolynomial * scaledResponsePolynomial (n + 1) -
      scaledResponsePolynomial n + C (2 * (80 / 29) * responseDenominator (n + 1)) := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  rw [show X * (2 * responseArgumentPolynomial * scaledResponsePolynomial (n + 1) -
    scaledResponsePolynomial n + C (2 * (80 / 29) * responseDenominator (n + 1))) =
      2 * responseArgumentPolynomial * (X * scaledResponsePolynomial (n + 1)) -
        X * scaledResponsePolynomial n + X * C (2 * (80 / 29) * responseDenominator (n + 1)) by ring]
  simp only [X_mul_scaledResponsePolynomial, responseDenominator_add_two, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, Chebyshev.T_add_two, sub_comp, mul_comp, X_comp,
    two_eq_C_two, C_comp, C_sub, C_mul, responseArgumentPolynomial]
  ring

private def scaledResponse (A : H →ₗ[ℝ] H) (B : F →ₗ[ℝ] H) (n : ℕ) : F →ₗ[ℝ] H :=
  ((scaledResponsePolynomial n).aeval A).comp B

private theorem scaledResponse_apply (A : H →ₗ[ℝ] H) (B : F →ₗ[ℝ] H) (n : ℕ) (v : F) :
    scaledResponse A B n v = responseDenominator n • preferredResponse A B n v := by
  simp only [scaledResponse, scaledResponsePolynomial, preferredResponse, LinearMap.comp_apply,
    map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
    LinearMap.smul_apply, Module.End.one_apply]

private theorem scaledResponse_zero (A : H →ₗ[ℝ] H) (B : F →ₗ[ℝ] H) (v : F) :
    scaledResponse A B 0 v = 0 := by simp [scaledResponse, scaledResponsePolynomial_zero]

private theorem scaledResponse_one (A : H →ₗ[ℝ] H) (B : F →ₗ[ℝ] H) (v : F) :
    scaledResponse A B 1 v = (80 / 29 : ℝ) • B v := by
  simp only [scaledResponse, scaledResponsePolynomial_one, LinearMap.comp_apply,
    aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]

private theorem scaledResponse_add_two (A : H →ₗ[ℝ] H) (B : F →ₗ[ℝ] H) (n : ℕ) (v : F) :
    scaledResponse A B (n + 2) v =
      (2 : ℝ) • responseArgument A (scaledResponse A B (n + 1) v) - scaledResponse A B n v +
        (2 * (80 / 29) * responseDenominator (n + 1)) • B v := by
  simp only [scaledResponse, scaledResponsePolynomial_add_two, responseArgument, LinearMap.comp_apply,
    map_add, map_sub, map_mul, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
    two_eq_C_two, aeval_C, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply, smul_smul, mul_assoc]

/-- The scaled recurrence of the registered inverse polynomial along a retained direction. -/
theorem scaledPreferredResponse_recurrence (A : H →ₗ[ℝ] H) (B : F →ₗ[ℝ] H) (v : F) :
    let x (n : ℕ) := responseDenominator n • preferredResponse A B n v
    x 0 = 0 ∧ x 1 = (80 / 29 : ℝ) • B v ∧ ∀ n,
      x (n + 2) = (2 : ℝ) • responseArgument A (x (n + 1)) - x n +
        (2 * (80 / 29) * responseDenominator (n + 1)) • B v := by
  dsimp only
  simp_rw [← scaledResponse_apply]
  exact ⟨scaledResponse_zero A B v, scaledResponse_one A B v,
    fun n => scaledResponse_add_two A B n v⟩

/-- The uniform residual bound on the registered interval. -/
def responseRho : ℝ := (responseDenominator 26)⁻¹

/-- The value of the degree-twenty-five inverse polynomial at `1/200`. -/
def preferredResponseBound : ℝ := (1 - responseRho) / (1 / 200)

private def unscaledResponseWeight (j : ℕ) : ℝ :=
  ((25 - j : ℕ) : ℝ) * (2 * (80 / 29) * responseDenominator (j + 1))

/-- The normalized weight of the defect on reference response `j + 1`. -/
def preferredResponseWeight (j : ℕ) : ℝ :=
  unscaledResponseWeight j / responseDenominator 26

theorem preferredResponseWeight_pos (j : ℕ) (hj : j < 25) : 0 < preferredResponseWeight j := by
  unfold preferredResponseWeight unscaledResponseWeight
  exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hj)) (mul_pos (by norm_num)
    (responseDenominator_pos (j + 1)))) (responseDenominator_pos 26)

private theorem responsePropagator_one_apply (k : ℤ) (w : ℝ) :
    responsePropagator (1 : ℝ →ₗ[ℝ] ℝ) k w = ((k : ℝ) + 1) * w := by
  unfold responsePropagator
  rw [← map_one (algebraMap ℝ (ℝ →ₗ[ℝ] ℝ)), aeval_algebraMap_apply_eq_algebraMap_eval,
    Chebyshev.U_eval_one, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    Module.End.one_apply, smul_eq_mul]

/-- At the lower endpoint the recurrence map is the identity. The Green function
therefore gives the exact load coefficient as the sum of its nonnegative weights. -/
theorem preferredResponseBound_eq_weights :
    preferredResponseBound = (26 * (80 / 29)) / responseDenominator 26 +
      ∑ j ∈ Finset.range 25, preferredResponseWeight j := by
  let x (n : ℕ) := (responseDenominator n - 1) / (1 / 200 : ℝ)
  let force (j : ℕ) := (2 * (80 / 29) * responseDenominator (j + 1) : ℝ)
  have hZero : x 0 = 0 := by norm_num [x, responseDenominator]
  have hOne : x 1 = 80 / 29 := by norm_num [x, responseDenominator]
  have hStep (j : ℕ) : x (j + 2) = (2 : ℝ) • (1 : ℝ →ₗ[ℝ] ℝ) (x (j + 1)) -
      x j + force j := by
    simp only [x, force, responseDenominator_add_two, Module.End.one_apply, smul_eq_mul]
    ring
  have h := forcedResponse_eq (1 : ℝ →ₗ[ℝ] ℝ) x force hZero hStep 26
  rw [Finset.sum_range_succ (n := 25)] at h
  change x 26 = responsePropagator (1 : ℝ →ₗ[ℝ] ℝ) 25 (x 1) +
    ((∑ j ∈ Finset.range 25, responsePropagator (1 : ℝ →ₗ[ℝ] ℝ) (26 - 2 - (j : ℤ)) (force j)) +
      responsePropagator (1 : ℝ →ₗ[ℝ] ℝ) (-1) (force 25)) at h
  rw [responsePropagator_neg_one, add_zero, responsePropagator_one_apply, hOne] at h
  have hSum : (∑ j ∈ Finset.range 25,
      responsePropagator (1 : ℝ →ₗ[ℝ] ℝ) (26 - 2 - (j : ℤ)) (force j)) =
      ∑ j ∈ Finset.range 25, unscaledResponseWeight j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ 25 := (Finset.mem_range.mp hj).le
    rw [responsePropagator_one_apply, unscaledResponseWeight, Nat.cast_sub hj']
    dsimp only [force]
    push_cast
    ring
  rw [hSum] at h
  unfold preferredResponseBound responseRho preferredResponseWeight
  rw [← Finset.sum_div, ← add_div]
  rw [show ((25 : ℤ) : ℝ) + 1 = 26 by norm_num] at h
  rw [← h]
  dsimp only [x]
  field_simp [(responseDenominator_pos 26).ne']

theorem preferredResponseBound_lt : preferredResponseBound < 200 := by
  have hRho : 0 < responseRho := inv_pos.mpr (responseDenominator_pos 26)
  unfold preferredResponseBound
  linarith only [hRho]

theorem preferredResponseBound_eq_eval : preferredResponseBound =
    (chebyshevInversePolynomial 26 (1 / 200) (73 / 100)).eval (1 / 200) := by
  have h := congrArg (fun p : ℝ[X] => p.eval (1 / 200))
    (X_mul_chebyshevInversePolynomial 26 (show (0 : ℝ) < 1 / 200 by norm_num)
      (show (1 / 200 : ℝ) < 73 / 100 by norm_num))
  simp only [eval_mul, eval_X, eval_sub, eval_one, chebyshevResidualPolynomial_eval] at h
  rw [registeredDenominator_eq, show ((1 / 200 + 73 / 100 - 2 * (1 / 200)) /
      (73 / 100 - 1 / 200) : ℝ) = 1 by norm_num, Chebyshev.T_eval_one] at h
  unfold preferredResponseBound responseRho
  symm
  apply (eq_div_iff (by norm_num : (1 / 200 : ℝ) ≠ 0)).mpr
  rw [mul_comm]
  simpa only [one_div] using h

theorem preferredResponseWeight_sum_lt : (∑ j ∈ Finset.range 25, preferredResponseWeight j) < 200 := by
  have hCoeff : 0 ≤ (26 * (80 / 29)) / responseDenominator 26 :=
    div_nonneg (by norm_num) (responseDenominator_pos 26).le
  have hOverall := preferredResponseBound_lt
  rw [preferredResponseBound_eq_weights] at hOverall
  linarith only [hCoeff, hOverall]

private def rationalDenominator : ℕ → ℚ × ℚ
  | 0 => (1, 147 / 145)
  | n + 1 =>
    let t := rationalDenominator n
    (t.2, 2 * (147 / 145) * t.2 - t.1)

private theorem rationalDenominator_cast (n : ℕ) :
    ((rationalDenominator n).1 : ℝ) = responseDenominator n ∧
      ((rationalDenominator n).2 : ℝ) = responseDenominator (n + 1) := by
  induction n with
  | zero => norm_num [rationalDenominator, responseDenominator]
  | succ n ih =>
    constructor
    · exact ih.2
    · rw [responseDenominator_add_two]
      simp [rationalDenominator, ih.1, ih.2]

theorem responseRho_lt : responseRho < 27 / 1000 := by
  have hExact : (rationalDenominator 26).1⁻¹ < (27 / 1000 : ℚ) := by decide +kernel
  have hReal := Rat.cast_lt (K := ℝ).mpr hExact
  push_cast at hReal
  rw [(rationalDenominator_cast 26).1] at hReal
  exact hReal

/-- The reference residual uses the same polynomial as the response. -/
theorem preferredResponse_residual (A : H →ₗ[ℝ] H) (B : F →ₗ[ℝ] H) (v : F) :
    B v - A (preferredResponse A B 26 v) =
      ((chebyshevResidualPolynomial 26 (1 / 200) (73 / 100)).aeval A) (B v) := by
  have h := congrArg (fun p : ℝ[X] => p.aeval A (B v))
    (X_mul_chebyshevInversePolynomial 26 (show (0 : ℝ) < 1 / 200 by norm_num)
      (show (1 / 200 : ℝ) < 73 / 100 by norm_num))
  simp only [map_mul, map_sub, map_one, aeval_X, Module.End.mul_apply, Module.End.one_apply,
    LinearMap.sub_apply] at h
  change B v - A (((chebyshevInversePolynomial 26 (1 / 200) (73 / 100)).aeval A) (B v)) = _
  rw [h, sub_sub_cancel]

private theorem preferredResponse_norm_from_forcing (Z : H →ₗ[ℝ] H) (x force : ℕ → H) (y : H)
    (hZero : x 0 = 0)
    (hStep : ∀ j, x (j + 2) = (2 : ℝ) • Z (x (j + 1)) - x j + force j)
    (hPropagator : ∀ (k : ℕ), k ≤ 25 → ∀ w, ‖responsePropagator Z k w‖ ≤ (k + 1 : ℝ) * ‖w‖)
    (hFinal : x 26 = responseDenominator 26 • y) (load : ℝ) (action : ℕ → ℝ)
    (hInitial : ‖x 1‖ ≤ (80 / 29) * load)
    (hForce : ∀ j ∈ Finset.range 25, ‖force j‖ ≤
      (2 * (80 / 29) * responseDenominator (j + 1)) * (load + action j)) :
    ‖y‖ ≤ preferredResponseBound * load +
      ∑ j ∈ Finset.range 25, preferredResponseWeight j * action j := by
  have ht := responseDenominator_pos 26
  have h := forcedResponse_norm_le Z x force hZero hStep 25 hPropagator
  rw [hFinal, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
  have hWeight (j : ℕ) : responseDenominator 26 * preferredResponseWeight j =
      unscaledResponseWeight j := by
    unfold preferredResponseWeight
    field_simp [ht.ne']
  have hLoad : responseDenominator 26 * preferredResponseBound =
      26 * (80 / 29) + ∑ j ∈ Finset.range 25, unscaledResponseWeight j := by
    rw [preferredResponseBound_eq_weights, mul_add, Finset.mul_sum]
    congr 1
    · field_simp [ht.ne']
    · exact Finset.sum_congr rfl fun j _ => hWeight j
  apply le_of_mul_le_mul_left _ ht
  calc
    _ ≤ _ := h
    _ ≤ 26 * ((80 / 29) * load) +
        ∑ j ∈ Finset.range 25, unscaledResponseWeight j * (load + action j) := by
      rw [show ((25 : ℕ) : ℝ) + 1 = 26 by norm_num]
      refine add_le_add (mul_le_mul_of_nonneg_left hInitial (by norm_num : 0 ≤ (26 : ℝ))) ?_
      refine Finset.sum_le_sum fun j hj => ?_
      rw [unscaledResponseWeight, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hForce j hj) (Nat.cast_nonneg _)
    _ = (26 * (80 / 29) + ∑ j ∈ Finset.range 25, unscaledResponseWeight j) * load +
        ∑ j ∈ Finset.range 25, unscaledResponseWeight j * action j := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      ring
    _ = _ := by
      rw [mul_add, ← mul_assoc, hLoad, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hWeight]

/-- The response norm uses the same load coefficient that appears in comparison. -/
theorem preferredResponse_norm_le (A : H →ₗ[ℝ] H) (B : F →ₗ[ℝ] H) (v : F)
    (hPropagator : ∀ (k : ℕ), k ≤ 25 → ∀ w,
      ‖responsePropagator (responseArgument A) k w‖ ≤ (k + 1 : ℝ) * ‖w‖) :
    ‖preferredResponse A B 26 v‖ ≤ preferredResponseBound * ‖B v‖ := by
  let x (n : ℕ) := scaledResponse A B n v
  let force (j : ℕ) := (2 * (80 / 29) * responseDenominator (j + 1)) • B v
  have hInitial : ‖x 1‖ ≤ (80 / 29) * ‖B v‖ := by
    simp [x, scaledResponse_one, norm_smul]
  have hForce (j : ℕ) : ‖force j‖ ≤ (2 * (80 / 29) * responseDenominator (j + 1)) * (‖B v‖ + 0) := by
    dsimp only [force]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity [responseDenominator_pos (j + 1)]),
      add_zero]
  simpa using preferredResponse_norm_from_forcing (responseArgument A) x force
    (preferredResponse A B 26 v) (scaledResponse_zero A B v) (fun j => scaledResponse_add_two A B j v)
    hPropagator (scaledResponse_apply A B 26 v) ‖B v‖ (fun _ => 0) hInitial (fun j _ => hForce j)

/-- A directional comparison using the first twenty-five reference actions in their original order. -/
theorem preferredResponse_sub_norm_le (A₀ A₁ : H →ₗ[ℝ] H) (B₀ B₁ : F →ₗ[ℝ] H) (v : F)
    (hPropagator : ∀ (k : ℕ), k ≤ 25 → ∀ w,
      ‖responsePropagator (responseArgument A₁) k w‖ ≤ (k + 1 : ℝ) * ‖w‖)
    {εB : ℝ} (ξ : ℕ → ℝ) (hB : ‖(B₁ - B₀) v‖ ≤ εB * ‖v‖)
    (hAction : ∀ j ∈ Finset.range 25,
      ‖(A₁ - A₀) (preferredResponse A₀ B₀ (j + 1) v)‖ ≤ ξ (j + 1) * ‖v‖) :
    ‖(preferredResponse A₁ B₁ 26 - preferredResponse A₀ B₀ 26) v‖ ≤
      (preferredResponseBound * εB + ∑ j ∈ Finset.range 25, preferredResponseWeight j * ξ (j + 1)) * ‖v‖ := by
  let x (n : ℕ) := scaledResponse A₁ B₁ n v - scaledResponse A₀ B₀ n v
  let force (j : ℕ) := (2 * (80 / 29) * responseDenominator (j + 1)) •
    ((B₁ - B₀) v - (A₁ - A₀) (preferredResponse A₀ B₀ (j + 1) v))
  have hZero : x 0 = 0 := by simp [x, scaledResponse_zero]
  have hStep (j : ℕ) : x (j + 2) = (2 : ℝ) • responseArgument A₁ (x (j + 1)) - x j + force j := by
    dsimp only [x, force]
    rw [scaledResponse_add_two A₁ B₁ j v, scaledResponse_add_two A₀ B₀ j v]
    simp only [responseArgument_apply, LinearMap.sub_apply,
      scaledResponse_apply, map_sub, map_smul, smul_sub]
    module
  have hFinal : x 26 = responseDenominator 26 •
      (preferredResponse A₁ B₁ 26 - preferredResponse A₀ B₀ 26) v := by
    simp only [x, scaledResponse_apply, LinearMap.sub_apply, smul_sub]
  have hInitial : ‖x 1‖ ≤ (80 / 29) * (εB * ‖v‖) := by
    dsimp only [x]
    rw [scaledResponse_one, scaledResponse_one, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 80 / 29), ← LinearMap.sub_apply]
    exact mul_le_mul_of_nonneg_left hB (by norm_num)
  have hForce (j : ℕ) (hj : j ∈ Finset.range 25) : ‖force j‖ ≤
      (2 * (80 / 29) * responseDenominator (j + 1)) * (εB * ‖v‖ + ξ (j + 1) * ‖v‖) := by
    have hScale : 0 < 2 * (80 / 29) * responseDenominator (j + 1) := by
      positivity [responseDenominator_pos (j + 1)]
    dsimp only [force]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hScale]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hB (hAction j hj))) hScale.le
  have h := preferredResponse_norm_from_forcing (responseArgument A₁) x force _ hZero hStep
    hPropagator hFinal (εB * ‖v‖) (fun j => ξ (j + 1) * ‖v‖) hInitial hForce
  simpa only [add_mul, Finset.sum_mul, mul_assoc] using h

/-- Uniform defects of size `u` through action twenty-five cost at most `400u` in response. -/
theorem preferredResponse_sub_norm_le_400 (A₀ A₁ : H →ₗ[ℝ] H) (B₀ B₁ : F →ₗ[ℝ] H) (v : F)
    (hPropagator : ∀ (k : ℕ), k ≤ 25 → ∀ w,
      ‖responsePropagator (responseArgument A₁) k w‖ ≤ (k + 1 : ℝ) * ‖w‖)
    {u : ℝ} (hu : 0 ≤ u) (hB : ‖(B₁ - B₀) v‖ ≤ u * ‖v‖)
    (hAction : ∀ j ∈ Finset.range 25,
      ‖(A₁ - A₀) (preferredResponse A₀ B₀ (j + 1) v)‖ ≤ u * ‖v‖) :
    ‖(preferredResponse A₁ B₁ 26 - preferredResponse A₀ B₀ 26) v‖ ≤ (400 * u) * ‖v‖ := by
  refine (preferredResponse_sub_norm_le A₀ A₁ B₀ B₁ v hPropagator (fun _ => u) hB hAction).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Finset.sum_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ hu
  linarith only [preferredResponseBound_lt, preferredResponseWeight_sum_lt]

/-- The registered score comparison from certified response propagation and residual bounds.
The first twenty-five actions propagate the response, and action twenty-six enters the score. -/
theorem preferredResponseScore_sub_ge_312_of_propagators
    (A₀ A₁ : H →ₗ[ℝ] H) (B₀ B₁ : F →ₗ[ℝ] H) (D₀ D₁ : F →ₗ[ℝ] F)
    (hSymm : A₁.IsSymmetric) (hPos : ∀ w, 0 ≤ inner ℝ (A₁ w) w)
    (hPropagator₀ : ∀ (k : ℕ), k ≤ 25 → ∀ w,
      ‖responsePropagator (responseArgument A₀) k w‖ ≤ (k + 1 : ℝ) * ‖w‖)
    (hPropagator₁ : ∀ (k : ℕ), k ≤ 25 → ∀ w,
      ‖responsePropagator (responseArgument A₁) k w‖ ≤ (k + 1 : ℝ) * ‖w‖)
    (hResidual₀ : ∀ w,
      ‖((chebyshevResidualPolynomial 26 (1 / 200) (73 / 100)).aeval A₀) w‖ ≤ responseRho * ‖w‖)
    (v : F) {u : ℝ} (hu : 0 ≤ u)
    (hLoad₀ : ‖B₀ v‖ ≤ (1 / 2) * ‖v‖)
    (hD : |inner ℝ ((D₁ - D₀) v) v| ≤ u * ‖v‖ ^ 2)
    (hB : ‖(B₁ - B₀) v‖ ≤ u * ‖v‖)
    (hActions : ∀ j ∈ Finset.range 25,
      ‖(A₁ - A₀) (preferredResponse A₀ B₀ (j + 1) v)‖ ≤ u * ‖v‖)
    (hAction26 : ‖(A₁ - A₀) (preferredResponse A₀ B₀ 26 v)‖ ≤ u * ‖v‖) :
    -(312 * u + 1600 * u ^ 2) * ‖v‖ ^ 2 ≤
      responseScore A₁ B₁ D₁ (preferredResponse A₁ B₁ 26) v -
        responseScore A₀ B₀ D₀ (preferredResponse A₀ B₀ 26) v := by
  have hReferenceResponse : ‖preferredResponse A₀ B₀ 26 v‖ ≤ 100 * ‖v‖ := by
    calc
      _ ≤ preferredResponseBound * ‖B₀ v‖ := preferredResponse_norm_le A₀ B₀ v hPropagator₀
      _ ≤ 200 * ‖B₀ v‖ := mul_le_mul_of_nonneg_right preferredResponseBound_lt.le (norm_nonneg _)
      _ ≤ 200 * ((1 / 2) * ‖v‖) := mul_le_mul_of_nonneg_left hLoad₀ (by norm_num)
      _ = _ := by ring
  have hReferenceResidual : ‖B₀ v - A₀ (preferredResponse A₀ B₀ 26 v)‖ ≤ 27 / 2000 * ‖v‖ := by
    rw [preferredResponse_residual]
    calc
      _ ≤ responseRho * ‖B₀ v‖ := hResidual₀ _
      _ ≤ (27 / 1000) * ‖B₀ v‖ := mul_le_mul_of_nonneg_right responseRho_lt.le (norm_nonneg _)
      _ ≤ (27 / 1000) * ((1 / 2) * ‖v‖) := mul_le_mul_of_nonneg_left hLoad₀ (by norm_num)
      _ = _ := by ring
  exact responseScore_sub_ge_312 A₀ A₁ B₀ B₁ D₀ D₁ _ _ hSymm hPos v hu hD hB hAction26
    hReferenceResponse hReferenceResidual (preferredResponse_sub_norm_le_400 A₀ A₁ B₀ B₁ v
      hPropagator₁ hu hB hActions)

end PreferredResponse

section SpectralBounds

private theorem abs_eval_U_le {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) :
    |(Chebyshev.U ℝ k).eval x| ≤ (k : ℝ) + 1 := by
  have hTwo : |(2 : ℝ)| = 2 := by norm_num
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    simp only [Nat.cast_one, Chebyshev.U_one, eval_mul, eval_ofNat, eval_X, abs_mul, hTwo]
    linarith only [hx]
  | more k ih _ =>
    rw [Int.natCast_add, Nat.cast_ofNat, Chebyshev.U_eq_two_mul_T_add_U,
      eval_add, eval_mul, eval_ofNat]
    calc
      _ ≤ 2 * |(Chebyshev.T ℝ ((k : ℤ) + 2)).eval x| + |(Chebyshev.U ℝ k).eval x| := by
        simpa only [abs_mul, hTwo] using abs_add_le (2 * (Chebyshev.T ℝ ((k : ℤ) + 2)).eval x)
          ((Chebyshev.U ℝ k).eval x)
      _ ≤ 2 * 1 + ((k : ℝ) + 1) := add_le_add
        (mul_le_mul_of_nonneg_left (Chebyshev.abs_eval_T_real_le_one _ hx) (by norm_num)) ih
      _ = _ := by push_cast; ring

variable [FiniteDimensional ℝ H]

private theorem eigenvalues_mem_response_interval {A : H →ₗ[ℝ] H} (hSymm : A.IsSymmetric)
    (hLower : ∀ w, (1 / 200 : ℝ) * ‖w‖ ^ 2 ≤ inner ℝ (A w) w)
    (hUpper : ∀ w, inner ℝ (A w) w ≤ (73 / 100 : ℝ) * ‖w‖ ^ 2)
    (i : Fin (Module.finrank ℝ H)) : hSymm.eigenvalues rfl i ∈ Set.Icc (1 / 200) (73 / 100) := by
  let e := hSymm.eigenvectorBasis rfl
  have hEnergy : inner ℝ (A (e i)) (e i) = hSymm.eigenvalues rfl i := by
    change inner ℝ (A (hSymm.eigenvectorBasis rfl i)) (e i) = _
    rw [hSymm.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
      e.norm_eq_one, one_pow, mul_one]
    rfl
  exact ⟨by simpa [hEnergy, e.norm_eq_one] using hLower (e i),
    by simpa [hEnergy, e.norm_eq_one] using hUpper (e i)⟩

private theorem polynomial_apply_norm_le {A : H →ₗ[ℝ] H} (hSymm : A.IsSymmetric)
    (p : ℝ[X]) {c : ℝ} (hc : 0 ≤ c)
    (hEval : ∀ i, |p.eval (hSymm.eigenvalues rfl i)| ≤ c) (w : H) :
    ‖p.aeval A w‖ ≤ c * ‖w‖ := by
  let e := hSymm.eigenvectorBasis rfl
  have hCoord (i : Fin (Module.finrank ℝ H)) :
      e.repr (p.aeval A w) i = p.eval (hSymm.eigenvalues rfl i) * e.repr w i := by
    have hEigen (j : Fin (Module.finrank ℝ H)) :
        p.aeval A (e j) = p.eval (hSymm.eigenvalues rfl j) • e j :=
      Module.End.aeval_apply_of_hasEigenvector (hSymm.hasEigenvector_eigenvectorBasis rfl j)
    conv_lhs => rw [← e.sum_repr w, map_sum, e.repr_apply_apply, inner_sum]
    simp_rw [map_smul, hEigen]
    rw [Finset.sum_eq_single i]
    · simp [real_inner_smul_right, mul_comm]
    · intro j _ hji
      simp [real_inner_smul_right, e.inner_eq_zero hji.symm]
    · simp
  have hNorm (u : H) : ‖u‖ ^ 2 = ∑ i, (e.repr u i) ^ 2 := by
    simpa only [e.repr_apply_apply, Real.norm_eq_abs, sq_abs] using (e.sum_sq_norm_inner_right u).symm
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [mul_pow, hNorm (p.aeval A w), hNorm w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hCoord, mul_pow, ← sq_abs (p.eval (hSymm.eigenvalues rfl i))]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hc).mpr (hEval i)) (sq_nonneg _)

/-- Spectral interval bounds imply a linear-in-lag propagator bound in finite dimension. -/
theorem preferredResponsePropagator_norm_le {A : H →ₗ[ℝ] H} (hSymm : A.IsSymmetric)
    (hLower : ∀ w, (1 / 200 : ℝ) * ‖w‖ ^ 2 ≤ inner ℝ (A w) w)
    (hUpper : ∀ w, inner ℝ (A w) w ≤ (73 / 100 : ℝ) * ‖w‖ ^ 2) (k : ℕ) (w : H) :
    ‖responsePropagator (responseArgument A) k w‖ ≤ (k + 1 : ℝ) * ‖w‖ := by
  unfold responsePropagator responseArgument
  rw [← aeval_comp]
  apply polynomial_apply_norm_le hSymm _ (by positivity) _ w
  intro i
  rw [eval_comp, responseArgumentPolynomial, eval_sub, eval_C, eval_mul, eval_C, eval_X]
  apply abs_eval_U_le
  rw [abs_le]
  obtain ⟨hLower', hUpper'⟩ := eigenvalues_mem_response_interval hSymm hLower hUpper i
  exact ⟨by linarith only [hUpper'], by linarith only [hLower']⟩

/-- The registered residual estimate follows from the same spectral interval in finite dimension. -/
theorem preferredResponseResidual_norm_le {A : H →ₗ[ℝ] H} (hSymm : A.IsSymmetric)
    (hLower : ∀ w, (1 / 200 : ℝ) * ‖w‖ ^ 2 ≤ inner ℝ (A w) w)
    (hUpper : ∀ w, inner ℝ (A w) w ≤ (73 / 100 : ℝ) * ‖w‖ ^ 2) (w : H) :
    ‖((chebyshevResidualPolynomial 26 (1 / 200) (73 / 100)).aeval A) w‖ ≤ responseRho * ‖w‖ := by
  apply polynomial_apply_norm_le hSymm _ (inv_nonneg.mpr (responseDenominator_pos 26).le) _ w
  intro i
  have h := abs_chebyshevResidualPolynomial_eval_le 26 (by norm_num) (by norm_num)
    (eigenvalues_mem_response_interval hSymm hLower hUpper i)
  rw [registeredDenominator_eq] at h
  simpa only [one_div, responseRho] using h

/-- Finite-dimensional score transfer from joint directional defects in the registered interval. -/
theorem preferredResponseScore_sub_ge_312
    (A₀ A₁ : H →ₗ[ℝ] H) (B₀ B₁ : F →ₗ[ℝ] H) (D₀ D₁ : F →ₗ[ℝ] F)
    (hSymm₀ : A₀.IsSymmetric) (hSymm₁ : A₁.IsSymmetric)
    (hLower₀ : ∀ w, (1 / 200 : ℝ) * ‖w‖ ^ 2 ≤ inner ℝ (A₀ w) w)
    (hUpper₀ : ∀ w, inner ℝ (A₀ w) w ≤ (73 / 100 : ℝ) * ‖w‖ ^ 2)
    (hLower₁ : ∀ w, (1 / 200 : ℝ) * ‖w‖ ^ 2 ≤ inner ℝ (A₁ w) w)
    (hUpper₁ : ∀ w, inner ℝ (A₁ w) w ≤ (73 / 100 : ℝ) * ‖w‖ ^ 2)
    (v : F) {u : ℝ} (hu : 0 ≤ u)
    (hLoad₀ : ‖B₀ v‖ ≤ (1 / 2) * ‖v‖)
    (hD : |inner ℝ ((D₁ - D₀) v) v| ≤ u * ‖v‖ ^ 2)
    (hB : ‖(B₁ - B₀) v‖ ≤ u * ‖v‖)
    (hActions : ∀ j ∈ Finset.range 25,
      ‖(A₁ - A₀) (preferredResponse A₀ B₀ (j + 1) v)‖ ≤ u * ‖v‖)
    (hAction26 : ‖(A₁ - A₀) (preferredResponse A₀ B₀ 26 v)‖ ≤ u * ‖v‖) :
    -(312 * u + 1600 * u ^ 2) * ‖v‖ ^ 2 ≤
      responseScore A₁ B₁ D₁ (preferredResponse A₁ B₁ 26) v -
        responseScore A₀ B₀ D₀ (preferredResponse A₀ B₀ 26) v := by
  apply preferredResponseScore_sub_ge_312_of_propagators A₀ A₁ B₀ B₁ D₀ D₁ hSymm₁
    (fun w => (by positivity : 0 ≤ (1 / 200 : ℝ) * ‖w‖ ^ 2).trans (hLower₁ w))
    (fun k _ => preferredResponsePropagator_norm_le hSymm₀ hLower₀ hUpper₀ k)
    (fun k _ => preferredResponsePropagator_norm_le hSymm₁ hLower₁ hUpper₁ k)
    (preferredResponseResidual_norm_le hSymm₀ hLower₀ hUpper₀)
    v hu hLoad₀ hD hB hActions hAction26

end SpectralBounds

end

end Navier.RegisteredSchur

/-- info: 'Navier.RegisteredSchur.responseScore_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.responseScore_sub_eq

/-- info: 'Navier.RegisteredSchur.responseScore_sub_ge_312' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.responseScore_sub_ge_312

/-- info: 'Navier.RegisteredSchur.preferredResponseScore_sub_ge_312_of_propagators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.preferredResponseScore_sub_ge_312_of_propagators

/-- info: 'Navier.RegisteredSchur.preferredResponseScore_sub_ge_312' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.preferredResponseScore_sub_ge_312
