import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Witness

/-! The shifted weak form `‖P u‖² - α‖u‖²` on an orthogonal core and tail pair, its square
completion along the tail field and the weighted Schur margin. Budget W is a rational
instance with a conforming detector supplying the tail and cross inputs. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The shifted form of a sum has the projected pairing as its only mixed term. -/
theorem shifted_form_add (X : Submodule ℝ E) [X.HasOrthogonalProjection] {x y : E}
    (horth : inner ℝ x y = 0) (α : ℝ) :
    ‖X.starProjection (x + y)‖ ^ 2 - α * ‖x + y‖ ^ 2 =
      (‖X.starProjection x‖ ^ 2 - α * ‖x‖ ^ 2) + 2 * inner ℝ (X.starProjection x) y +
        (‖X.starProjection y‖ ^ 2 - α * ‖y‖ ^ 2) := by
  rw [norm_sq_projection_add, norm_sq_add_of_inner_eq_zero horth]
  ring

/-- Square completion along one tail field, scaled by its shifted energy `D(y)`. -/
theorem schur_square_completion (X : Submodule ℝ E) [X.HasOrthogonalProjection] {x y : E}
    (horth : inner ℝ x y = 0) (α : ℝ) :
    (‖X.starProjection y‖ ^ 2 - α * ‖y‖ ^ 2) *
        (‖X.starProjection (x + y)‖ ^ 2 - α * ‖x + y‖ ^ 2) =
      ((‖X.starProjection y‖ ^ 2 - α * ‖y‖ ^ 2) * (‖X.starProjection x‖ ^ 2 - α * ‖x‖ ^ 2) -
          inner ℝ (X.starProjection x) y ^ 2) +
        (‖X.starProjection y‖ ^ 2 - α * ‖y‖ ^ 2 + inner ℝ (X.starProjection x) y) ^ 2 := by
  rw [shifted_form_add X horth]
  ring

/-- Core room `δ` above `α` and a weighted cross load `γ` against `D(y) ≥ 0` leave the margin
`δ - γ²` on the core. -/
theorem weighted_schur_form (X : Submodule ℝ E) [X.HasOrthogonalProjection] {x y : E}
    (horth : inner ℝ x y = 0) {α δ γ : ℝ}
    (hcore : (α + δ) * ‖x‖ ^ 2 ≤ ‖X.starProjection x‖ ^ 2)
    (htail : 0 ≤ ‖X.starProjection y‖ ^ 2 - α * ‖y‖ ^ 2)
    (hcross : inner ℝ (X.starProjection x) y ^ 2 ≤
      γ ^ 2 * ‖x‖ ^ 2 * (‖X.starProjection y‖ ^ 2 - α * ‖y‖ ^ 2)) :
    α * ‖x + y‖ ^ 2 + (δ - γ ^ 2) * ‖x‖ ^ 2 ≤ ‖X.starProjection (x + y)‖ ^ 2 := by
  have h2 := two_mul_abs_le_of_sq_le_mul (by positivity) htail hcross
  have hform := shifted_form_add X horth α
  nlinarith [neg_abs_le (inner ℝ (X.starProjection x) y)]

/-- Budget W at `α = 100/441`. Inherited core floor `1/4`, detector tail shift
`Q ≥ I/20`, weighted detector cross load `1/10` and detector core error `1/6000` give the
Schur margin `131/176400` on the core and the full margin `131/705600`. The tail hypothesis
`htail` is the detector floor `100/441 + 1/20 = 2441/8820` on `y`. It is not available on the
physical order-eight tail under the witness bounds of `refutes_floor_order64`.
`budgetW_tail_fails_order64` in `Refutation` turns those bounds into a tail field
violating `htail`. -/
theorem budgetW_floor {T X : Submodule ℝ E} [T.HasOrthogonalProjection]
    [X.HasOrthogonalProjection] (hT : T ≤ X) {x y : E} (horth : inner ℝ x y = 0)
    (hcore : ‖x‖ ^ 2 ≤ 4 * ‖X.starProjection x‖ ^ 2)
    (htail : ‖y‖ ^ 2 ≤ 20 * (‖T.starProjection y‖ ^ 2 - 100 / 441 * ‖y‖ ^ 2))
    (hcross : 100 * inner ℝ (T.starProjection x) y ^ 2 ≤
      ‖x‖ ^ 2 * (‖T.starProjection y‖ ^ 2 - 100 / 441 * ‖y‖ ^ 2))
    (herror : 6000 * (‖X.starProjection x‖ ^ 2 - ‖T.starProjection x‖ ^ 2) ≤ ‖x‖ ^ 2) :
    100 / 441 * ‖x + y‖ ^ 2 + 131 / 176400 * ‖x‖ ^ 2 ≤ ‖X.starProjection (x + y)‖ ^ 2 ∧
      (100 / 441 + 131 / 705600) * ‖x + y‖ ^ 2 ≤ ‖X.starProjection (x + y)‖ ^ 2 := by
  set Q := ‖T.starProjection y‖ ^ 2 - 100 / 441 * ‖y‖ ^ 2 with hQdef
  set D := ‖X.starProjection y‖ ^ 2 - 100 / 441 * ‖y‖ ^ 2 with hDdef
  set s := inner ℝ (X.starProjection x) y with hsdef
  set b := inner ℝ (T.starProjection x) y with hbdef
  have hQ : 0 ≤ Q := by nlinarith [sq_nonneg ‖y‖]
  have hFx : 0 ≤ ‖X.starProjection x‖ ^ 2 - ‖T.starProjection x‖ ^ 2 := by
    rw [← detector_error_sq hT]
    exact sq_nonneg _
  have hFy : 0 ≤ ‖X.starProjection y‖ ^ 2 - ‖T.starProjection y‖ ^ 2 := by
    rw [← detector_error_sq hT]
    exact sq_nonneg _
  have hXy := norm_sq_projection_le X y
  have hQD : Q ≤ D := by linarith
  have heH : ‖X.starProjection y‖ ^ 2 - ‖T.starProjection y‖ ^ 2 ≤ 6379 / 441 * Q := by
    linarith
  have hd : (s - b) ^ 2 ≤ 1 / 400 * (‖x‖ ^ 2 * Q) := by
    have henc := cross_enclosure_form hT x y
    have hprod := mul_le_mul (show ‖X.starProjection x‖ ^ 2 - ‖T.starProjection x‖ ^ 2 ≤
      ‖x‖ ^ 2 / 6000 by linarith) heH hFy (by positivity)
    nlinarith [mul_nonneg (sq_nonneg ‖x‖) hQ]
  have hs : s ^ 2 ≤ (3 / 20) ^ 2 * ‖x‖ ^ 2 * D := by
    have hxQD := mul_le_mul_of_nonneg_left hQD (sq_nonneg ‖x‖)
    nlinarith [sq_nonneg (b - 2 * (s - b))]
  have hD : 0 ≤ D := hQ.trans hQD
  have hform := shifted_form_add X horth (100 / 441)
  rw [← hsdef, ← hDdef] at hform
  have hsum := norm_sq_add_of_inner_eq_zero horth
  constructor
  · have h := weighted_schur_form X horth (α := 100 / 441) (δ := 41 / 1764) (γ := 3 / 20)
      (by linarith) hD hs
    norm_num at h ⊢
    linarith
  · have h2 := two_mul_abs_le_of_sq_le_mul (s := s) (A := 5423 / 235200 * ‖x‖ ^ 2)
      (B := 5292 / 5423 * D) (by positivity) (by positivity) (by linarith)
    nlinarith [neg_abs_le s]

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
