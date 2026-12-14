import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Schur

/-! Shifted tail bounds for one core field `x` and one orthogonal tail field `y`. The
exact Schur test, the shifted-tail cross bound, and the floor sandwich between a span and its
tail. For a level `α`, `A x = ‖P x‖² - α ‖x‖²` is the core room and `D y = ‖P y‖² - α ‖y‖²`
the shifted tail form. These are abstract real inner product space implications. Nothing here
establishes a tail floor for the physical patch. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact Schur test. For orthogonal `x`, `y` with `0 ≤ A x`, `0 ≤ D y` and
`⟪P x, y⟫² ≤ A x * D y`, the floor `α` holds on `x + y`.
Unlike `weighted_schur_form`, the core enters by its pointwise room `A x`, not a scalar margin.
`Controls.ExactSchur.exact_schur_beats_margin` meets it where every uniform margin is negative. -/
theorem floor_of_exact_schur (X : Submodule ℝ E) [X.HasOrthogonalProjection] {x y : E}
    (horth : inner ℝ x y = 0) {α : ℝ}
    (hroom : 0 ≤ ‖X.starProjection x‖ ^ 2 - α * ‖x‖ ^ 2)
    (htail : 0 ≤ ‖X.starProjection y‖ ^ 2 - α * ‖y‖ ^ 2)
    (hcross : inner ℝ (X.starProjection x) y ^ 2 ≤
      (‖X.starProjection x‖ ^ 2 - α * ‖x‖ ^ 2) * (‖X.starProjection y‖ ^ 2 - α * ‖y‖ ^ 2)) :
    α * ‖x + y‖ ^ 2 ≤ ‖X.starProjection (x + y)‖ ^ 2 := by
  have habs := two_mul_abs_le_of_sq_le_mul hroom htail hcross
  have hform := shifted_form_add X horth α
  linarith [neg_abs_le (inner ℝ (X.starProjection x) y)]

/-- A tail floor `α + σ` with `0 < σ` bounds the missed tail energy `‖y‖² - ‖P y‖²` by
`(1 - α - σ) / σ * D y`. `Controls.Contraction.shifted_tail_requires_shift` refutes it at
`σ = 0`. -/
theorem missed_le_shifted_tail (X : Submodule ℝ E) [X.HasOrthogonalProjection] {y : E}
    {α σ : ℝ} (hσ : 0 < σ) (hy : (α + σ) * ‖y‖ ^ 2 ≤ ‖X.starProjection y‖ ^ 2) :
    ‖y‖ ^ 2 - ‖X.starProjection y‖ ^ 2 ≤
      (1 - α - σ) / σ * (‖X.starProjection y‖ ^ 2 - α * ‖y‖ ^ 2) := by
  have hpy := norm_sq_projection_le X y
  rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
  rcases le_or_gt α 1 with hα | hα
  · nlinarith [mul_nonneg (sub_nonneg.2 hα) (sub_nonneg.2 hy)]
  · have hy0 : ‖y‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    have hp0 : ‖X.starProjection y‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    rw [hy0, hp0]
    simp

/-- For orthogonal `x`, `y`, a tail floor `α + σ` with `0 < σ` bounds the
squared cross pairing by `(1 - α - σ) / σ` times the missed core energy times `D y`.
`Controls.Contraction.shifted_tail_requires_shift` refutes it at `σ = 0`. -/
theorem cross_sq_le_missed_core_mul_shifted_tail (X : Submodule ℝ E)
    [X.HasOrthogonalProjection] {x y : E} (horth : inner ℝ x y = 0) {α σ : ℝ} (hσ : 0 < σ)
    (hy : (α + σ) * ‖y‖ ^ 2 ≤ ‖X.starProjection y‖ ^ 2) :
    inner ℝ (X.starProjection x) y ^ 2 ≤
      (1 - α - σ) / σ * (‖x‖ ^ 2 - ‖X.starProjection x‖ ^ 2) *
        (‖X.starProjection y‖ ^ 2 - α * ‖y‖ ^ 2) := by
  have hcx : 0 ≤ ‖x‖ ^ 2 - ‖X.starProjection x‖ ^ 2 := sub_nonneg.2 (norm_sq_projection_le X x)
  calc inner ℝ (X.starProjection x) y ^ 2
      ≤ (‖x‖ ^ 2 - ‖X.starProjection x‖ ^ 2) * (‖y‖ ^ 2 - ‖X.starProjection y‖ ^ 2) :=
        projection_cross_sq_le X horth
    _ ≤ (‖x‖ ^ 2 - ‖X.starProjection x‖ ^ 2) *
        ((1 - α - σ) / σ * (‖X.starProjection y‖ ^ 2 - α * ‖y‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (missed_le_shifted_tail X hσ hy) hcx
    _ = _ := by ring

/-- For orthogonal `x`, `y`, a core floor `1 - σ` and a tail floor `α + σ`
give `⟪P x, y⟫² ≤ A x * D y`, with no sign or range condition on `α` or `σ`.
Under `0 ≤ σ`, `α + σ ≤ 1` it reaches the floor of `diagonal_floor_transfer` at `a = 1 - σ`,
`b = α + σ` by the Schur route (`floor_of_core_room`). -/
theorem exact_schur_of_core_room (X : Submodule ℝ E) [X.HasOrthogonalProjection] {x y : E}
    (horth : inner ℝ x y = 0) {α σ : ℝ}
    (hx : (1 - σ) * ‖x‖ ^ 2 ≤ ‖X.starProjection x‖ ^ 2)
    (hy : (α + σ) * ‖y‖ ^ 2 ≤ ‖X.starProjection y‖ ^ 2) :
    inner ℝ (X.starProjection x) y ^ 2 ≤
      (‖X.starProjection x‖ ^ 2 - α * ‖x‖ ^ 2) * (‖X.starProjection y‖ ^ 2 - α * ‖y‖ ^ 2) := by
  have hpx := norm_sq_projection_le X x
  have hpy := norm_sq_projection_le X y
  have hx2 := sq_nonneg ‖x‖
  have hy2 := sq_nonneg ‖y‖
  refine (projection_cross_sq_le X horth).trans ?_
  rcases le_or_gt α 1 with hα | hα
  · nlinarith [mul_nonneg (sub_nonneg.2 hα)
      (add_nonneg (mul_nonneg hy2 (sub_nonneg.2 hx)) (mul_nonneg hx2 (sub_nonneg.2 hy)))]
  · rcases le_or_gt (α + σ) 1 with hασ | hασ
    · have hx0 : ‖x‖ ^ 2 = 0 := le_antisymm (by nlinarith) hx2
      have hp0 : ‖X.starProjection x‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      rw [hx0, hp0]
      simp
    · have hy0 : ‖y‖ ^ 2 = 0 := le_antisymm (by nlinarith) hy2
      have hp0 : ‖X.starProjection y‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      rw [hy0, hp0]
      simp

/-- For orthogonal `x`, `y`, a core floor `1 - σ` and a tail floor `α + σ` give the floor `α`
on `x + y` by `exact_schur_of_core_room` and `floor_of_exact_schur`. It is the floor
`(1 - σ) + (α + σ) - 1` of `diagonal_floor_transfer`, whose conditions `a ≤ 1`, `b ≤ 1` are
`0 ≤ σ` and `α + σ ≤ 1`; they make `A x` and `D y` nonnegative. Without them `x = 0` or `y = 0`
would ask the floor `α` from the smaller floor `α + σ` or `1 - σ`. -/
theorem floor_of_core_room (X : Submodule ℝ E) [X.HasOrthogonalProjection] {x y : E}
    (horth : inner ℝ x y = 0) {α σ : ℝ} (hσ : 0 ≤ σ) (hασ : α + σ ≤ 1)
    (hx : (1 - σ) * ‖x‖ ^ 2 ≤ ‖X.starProjection x‖ ^ 2)
    (hy : (α + σ) * ‖y‖ ^ 2 ≤ ‖X.starProjection y‖ ^ 2) :
    α * ‖x + y‖ ^ 2 ≤ ‖X.starProjection (x + y)‖ ^ 2 :=
  floor_of_exact_schur X horth
    (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - σ - α by linarith) (sq_nonneg ‖x‖)])
    (by nlinarith [mul_nonneg hσ (sq_nonneg ‖y‖)]) (exact_schur_of_core_room X horth hx hy)

/-- `diagonal_floor_transfer` on spans. A core `L` with floor `1 - ε`, orthogonal to a tail `H`
with floor `b`, gives the floor `b - ε` on `L ⊔ H`. `0 ≤ ε` and `b ≤ 1` are the conditions
`a ≤ 1`, `b ≤ 1` there; without them `L = ⊥` or `H = ⊥` would ask `b - ε` from the smaller
floor `b` or `1 - ε`. On two axes `Controls.Contraction.diagonal_floor_sharp` has these floors
with equality at `b = 100/441`, `ε = 441/3410000` and a sum with quotient exactly `b - ε`. -/
theorem floor_sup_of_core_defect (X : Submodule ℝ E) [X.HasOrthogonalProjection]
    (L H : Submodule ℝ E) (horth : ∀ x ∈ L, ∀ y ∈ H, inner ℝ x y = 0) {ε b : ℝ} (hε : 0 ≤ ε)
    (hb : b ≤ 1) (hcore : ∀ x ∈ L, (1 - ε) * ‖x‖ ^ 2 ≤ ‖X.starProjection x‖ ^ 2)
    (htail : ∀ y ∈ H, b * ‖y‖ ^ 2 ≤ ‖X.starProjection y‖ ^ 2) :
    ∀ u ∈ L ⊔ H, (b - ε) * ‖u‖ ^ 2 ≤ ‖X.starProjection u‖ ^ 2 := by
  intro u hu
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hu
  have h := diagonal_floor_transfer X (horth x hx y hy) (a := 1 - ε) (b := b) (by linarith) hb
    (hcore x hx) (htail y hy)
  calc (b - ε) * ‖x + y‖ ^ 2 = (1 - ε + b - 1) * ‖x + y‖ ^ 2 := by ring
    _ ≤ _ := h

/-- A floor on the whole span is a floor on the tail. The reverse passage, with a core floor
`1 - ε` and loss `ε`, is `floor_sup_of_core_defect`. -/
theorem floor_tail_of_sup (X : Submodule ℝ E) [X.HasOrthogonalProjection]
    (L H : Submodule ℝ E) {c : ℝ}
    (hsup : ∀ u ∈ L ⊔ H, c * ‖u‖ ^ 2 ≤ ‖X.starProjection u‖ ^ 2) :
    ∀ y ∈ H, c * ‖y‖ ^ 2 ≤ ‖X.starProjection y‖ ^ 2 :=
  fun y hy => hsup y (Submodule.mem_sup_right hy)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
