import Max.BackwardEuler.ImplicitEulerLossRelative
import Max.BackwardEuler.GuardFaceEulerData

/-! # Loss-relative transfer for the guard-face fixture

If every step lasts at most δ, the exact and Euler words admit both
comparisons with constant 2δ in the fixture's energy units.
-/

namespace Max.GuardFaceEuler

set_option autoImplicit false

open LossRelative
open RemeshingProjectionPowers (drop)
open RemeshingQuadraticEnvelope
open RemeshingQuadraticEnvelope.GuardFaceControls (model read_sq_le)
open scoped InnerProductSpace NNReal

abbrev State := EuclideanSpace ℝ (Fin 3)
abbrev Block := Fin 2 × ℝ≥0

noncomputable def exactStep (k : Block) : Module.End ℝ State :=
  exactFlow (lossMatrix k.1) k.2

noncomputable def eulerStep (k : Block) : Module.End ℝ State :=
  implicitEuler (lossMatrix k.1) k.2

/-- The exact word uses the flow and chronology of the guard-face certificate. -/
theorem exact_word_apply (w : List Block) (x : State) :
    (wordMap exactStep w x).ofLp = run model.apply w x.ofLp := by
  induction w generalizing x with
  | nil => rfl
  | cons k w ih => exact ih (exactStep k x)

private theorem exact_adjoint (k : Block) (x y : State) :
    ⟪exactStep k x, y⟫_ℝ = ⟪x, exactStep k y⟫_ℝ :=
  exactFlow_isSymmetric (lossMatrix_psd k.1) k.2 x y

private theorem euler_adjoint (k : Block) (x y : State) :
    ⟪eulerStep k x, y⟫_ℝ = ⟪x, eulerStep k y⟫_ℝ :=
  implicitEuler_isSymmetric (lossMatrix_psd k.1) k.2 x y

private theorem exact_drop_nonneg (k : Block) (x : State) : 0 ≤ drop (exactStep k) x :=
  exactFlow_drop_nonneg (lossMatrix_psd k.1) k.2 x

private theorem euler_drop_nonneg (k : Block) (x : State) : 0 ≤ drop (eulerStep k) x :=
  implicitEuler_drop_nonneg (lossMatrix_psd k.1) k.2 x

private theorem step_scale {h δ : ℝ≥0} (hh : h ≤ δ) :
    (h : ℝ) * 2 ≤ 2 * (δ : ℝ) := by
  rw [mul_comm (h : ℝ) 2]
  exact mul_le_mul_of_nonneg_left (show (h : ℝ) ≤ (δ : ℝ) from hh) (by norm_num)

theorem exact_word_rel (δ : ℝ≥0) (w : List Block) (hw : ∀ k ∈ w, k.2 ≤ δ) :
    Rel (2 * (δ : ℝ)) (wordMap exactStep w) (wordMap eulerStep w) (wordMap exactStep w.reverse) :=
  word_rel exact_adjoint w fun k hk =>
    exactFlow_rel_implicitEuler (lossMatrix_psd k.1) k.2 (eigenvalues_le_two k.1)
      (step_scale (hw k hk))

theorem euler_word_rel (δ : ℝ≥0) (w : List Block) (hw : ∀ k ∈ w, k.2 ≤ δ) :
    Rel (2 * (δ : ℝ)) (wordMap eulerStep w) (wordMap exactStep w) (wordMap eulerStep w.reverse) :=
  word_rel euler_adjoint w fun k hk =>
    implicitEuler_rel_exactFlow (lossMatrix_psd k.1) k.2 (eigenvalues_le_two k.1)
      (step_scale (hw k hk))

private theorem read_sub_eq_inner (x y : State) :
    model.read x.ofLp - model.read y.ofLp = ⟪x - y, observable⟫_ℝ := by
  rw [read_eq_inner, read_eq_inner, inner_sub_left,
    real_inner_comm x observable, real_inner_comm y observable]

/-- An Euler read estimate on the given word transfers to its exact switched flow. -/
theorem exact_read_le_of_euler_read_le (δ : ℝ≥0) (w : List Block) (hw : ∀ k ∈ w, k.2 ≤ δ)
    (x : State) {b : ℝ} (hb : 0 ≤ b)
    (hEuler : |model.read (wordMap eulerStep w x).ofLp - model.read x.ofLp| ≤
      b * Real.sqrt (drop (wordMap eulerStep w) x)) :
    let ε := 2 * (δ : ℝ)
    let y := run model.apply w x.ofLp
    |model.read y - model.read x.ofLp| ≤
      (b + ε) * (Real.sqrt (1 + ε ^ 2) + ε) * Real.sqrt (eval model.gram x.ofLp - eval model.gram y) := by
  rw [read_sub_eq_inner] at hEuler
  dsimp only
  rw [← exact_word_apply w x, read_sub_eq_inner, energy_eq_norm_sq, energy_eq_norm_sq]
  simpa only [drop, norm_observable, mul_one] using (exact_word_rel δ w hw).read_transfer
    (by positivity) hb (word_adjoint exact_adjoint w) x observable
    (word_drop_nonneg euler_drop_nonneg w x) (word_drop_nonneg exact_drop_nonneg w x)
    (word_drop_nonneg exact_drop_nonneg w.reverse) hEuler

/-- The exact guard-face gain of one gives a uniform Euler read bound. -/
theorem euler_read_le (δ : ℝ≥0) (w : List Block) (hw : ∀ k ∈ w, k.2 ≤ δ) (x : State) :
    let ε := 2 * (δ : ℝ)
    |model.read (wordMap eulerStep w x).ofLp - model.read x.ofLp| ≤
      (1 + ε) * (Real.sqrt (1 + ε ^ 2) + ε) * Real.sqrt (drop (wordMap eulerStep w) x) := by
  have hs := read_sq_le w x.ofLp
  rw [← exact_word_apply w x, read_sub_eq_inner, energy_eq_norm_sq, energy_eq_norm_sq] at hs
  have hsource : |⟪wordMap exactStep w x - x, observable⟫_ℝ| ≤
      1 * Real.sqrt (drop (wordMap exactStep w) x) := by
    simpa only [drop, one_mul] using Real.abs_le_sqrt hs
  dsimp only
  rw [read_sub_eq_inner]
  simpa only [norm_observable, mul_one] using (euler_word_rel δ w hw).read_transfer
    (by positivity) (by norm_num) (word_adjoint euler_adjoint w) x observable
    (word_drop_nonneg exact_drop_nonneg w x) (word_drop_nonneg euler_drop_nonneg w x)
    (word_drop_nonneg euler_drop_nonneg w.reverse) hsource

/-- Either zero loss forces the two endpoints to coincide. -/
theorem word_eq_of_zero_loss (δ : ℝ≥0) (w : List Block) (hw : ∀ k ∈ w, k.2 ≤ δ) {x : State}
    (hzero : drop (wordMap exactStep w) x = 0 ∨ drop (wordMap eulerStep w) x = 0) :
    wordMap exactStep w x = wordMap eulerStep w x := by
  rcases hzero with hx | hx
  · exact ((euler_word_rel δ w hw).eq_of_approx_drop_zero hx).symm
  · exact (exact_word_rel δ w hw).eq_of_approx_drop_zero hx

/-- info: 'Max.GuardFaceEuler.exact_read_le_of_euler_read_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_read_le_of_euler_read_le

/-- info: 'Max.GuardFaceEuler.euler_read_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms euler_read_le

end Max.GuardFaceEuler
