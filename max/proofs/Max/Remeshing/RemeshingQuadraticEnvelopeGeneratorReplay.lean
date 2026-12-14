import Max.Remeshing.RemeshingQuadraticEnvelopeFlow
import Max.Remeshing.RemeshingQuadraticEnvelopeFlowSufficient
import Max.Remeshing.RemeshingQuadraticEnvelopeReplay

/-! # Exact rational replay of flow generator rows

The state evolves by `exp(-t • g)` and the read multiplier is fixed. An
augmented vector is `Sum.elim x (fun _ => lam)`, with the state coordinates
on the left and the multiplier at the unique right coordinate. The checker
uses a rational PSD factorization of each derivative comparison residual.
-/

namespace Max.RemeshingQuadraticEnvelope

set_option autoImplicit false

open Matrix
open scoped BigOperators Matrix

variable {ι P : Type*}

/-- A generator comparison uses nonnegative rates and a PSD residual factor. -/
structure GeneratorRow (P ι : Type*) where
  rates : P → ℚ
  residual : PsdFactor (ι ⊕ Unit)

/-- The state generator is `-g` and the multiplier derivative is zero. -/
def liftGenerator (g : Form ι) : Form (ι ⊕ Unit) := fromBlocks (-g) 0 0 0

variable [Fintype ι]

/-- The rational form of the instantaneous derivative of `h` along the flow. -/
def generatorDerivative (g : Form ι) (h : Form (ι ⊕ Unit)) : Form (ι ⊕ Unit) :=
  (liftGenerator g)ᵀ * h + h * liftGenerator g

theorem liftGenerator_apply (g : Form ι) (x : ι → ℝ) (lam : ℝ) :
    (liftGenerator g).map (Rat.castHom ℝ) *ᵥ Sum.elim x (fun _ => lam) =
      Sum.elim (-(g.map (Rat.castHom ℝ) *ᵥ x)) (fun _ => 0) := by
  rw [liftGenerator, fromBlocks_map, Matrix.map_neg _ (map_neg (Rat.castHom ℝ))]
  simp [fromBlocks_mulVec, Function.comp_def, Matrix.neg_mulVec]
  rfl

/-- Evaluation of the derivative form is the product rule on an augmented vector. -/
theorem eval_generatorDerivative (g : Form ι) (h : Form (ι ⊕ Unit)) (y : ι ⊕ Unit → ℝ) :
    let D := (liftGenerator g).map (Rat.castHom ℝ)
    let H := h.map (Rat.castHom ℝ)
    eval (generatorDerivative g h) y = (D *ᵥ y) ⬝ᵥ (H *ᵥ y) + y ⬝ᵥ (H *ᵥ (D *ᵥ y)) := by
  simp only [eval, generatorDerivative, Matrix.map_add _ (map_add (Rat.castHom ℝ)),
    Matrix.map_mul, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec]
  change y ⬝ᵥ (((liftGenerator g).map (Rat.castHom ℝ))ᵀ *ᵥ _) + _ = _
  rw [dotProduct_transpose_mulVec, dotProduct_comm (h.map (Rat.castHom ℝ) *ᵥ y)]

/-- Along the actual matrix exponential, the derivative of a piece is exactly
the evaluation of its rational generator derivative form. -/
theorem eval_hasDerivAt_generator_transition [DecidableEq ι] (g : Form ι)
    (h : Form (ι ⊕ Unit)) (x : ι → ℝ) (lam t : ℝ) :
    HasDerivAt
      (fun s => eval h (Sum.elim (Flow.transition (g.map (Rat.castHom ℝ)) s x) (fun _ => lam)))
      (eval (generatorDerivative g h)
        (Sum.elim (Flow.transition (g.map (Rat.castHom ℝ)) t x) (fun _ => lam))) t := by
  let y : ℝ → ι ⊕ Unit → ℝ := fun s =>
    Sum.elim (Flow.transition (g.map (Rat.castHom ℝ)) s x) (fun _ => lam)
  change HasDerivAt (fun s => eval h (y s)) (eval (generatorDerivative g h) (y t)) t
  have hstate := Flow.transition_hasDerivAt (g.map (Rat.castHom ℝ)) x t
  have hy : HasDerivAt y ((liftGenerator g).map (Rat.castHom ℝ) *ᵥ y t) t := by
    change HasDerivAt y ((liftGenerator g).map (Rat.castHom ℝ) *ᵥ
      Sum.elim (Flow.transition (g.map (Rat.castHom ℝ)) t x) (fun _ => lam)) t
    rw [liftGenerator_apply]
    apply hasDerivAt_pi.mpr
    intro i
    cases i with
    | inl i => exact hasDerivAt_pi.mp hstate i
    | inr _ => exact hasDerivAt_const t lam
  rw [eval_generatorDerivative]
  simpa only [eval, mul_zero, zero_mul, add_zero] using
    Flow.quadratic_payoff_hasDerivAt (h.map (Rat.castHom ℝ)) 0 0 hy

variable [Fintype P]

/-- Residual after subtracting the derivative from the rate-weighted differences. -/
def generatorResidual (g : Form ι) (pieces : P → Form (ι ⊕ Unit)) (i : P)
    (rates : P → ℚ) : Form (ι ⊕ Unit) :=
  (∑ j, rates j • (pieces j - pieces i)) - generatorDerivative g (pieces i)

variable [DecidableEq ι]

def checkGeneratorRow (g : Form ι) (pieces : P → Form (ι ⊕ Unit)) (i : P)
    (row : GeneratorRow P ι) : Bool :=
  decide (∀ j, 0 ≤ row.rates j) &&
    checkPsd (generatorResidual g pieces i row.rates) row.residual

/-- Acceptance gives nonnegative rates and the derivative comparison at every
real augmented vector, including singular directions of the residual. -/
theorem generator_bound_of_checkGeneratorRow {g : Form ι} {pieces : P → Form (ι ⊕ Unit)}
    {i : P} {row : GeneratorRow P ι} (h : checkGeneratorRow g pieces i row = true) :
    (∀ j, 0 ≤ (row.rates j : ℝ)) ∧
    ∀ y : ι ⊕ Unit → ℝ, eval (generatorDerivative g (pieces i)) y ≤
      ∑ j, (row.rates j : ℝ) * (eval (pieces j) y - eval (pieces i) y) := by
  obtain ⟨hr, hf⟩ := Bool.and_eq_true_iff.mp h
  have hr' : ∀ j, 0 ≤ row.rates j := of_decide_eq_true hr
  refine ⟨fun j => by exact_mod_cast hr' j, fun y => ?_⟩
  have hf' : checkPsd ((∑ j, row.rates j • (pieces j - pieces i)) -
      generatorDerivative g (pieces i)) row.residual = true := hf
  simpa only [eval_blend, eval_sub] using eval_le_of_checkPsd hf' y

/-- Nonpositive derivatives at every active piece give descent along the exact flow. -/
theorem maxValue_le_of_activeGeneratorDerivatives [Nonempty P] {g : Form ι}
    {pieces : P → Form (ι ⊕ Unit)}
    (hrows : ∀ i y, (∀ j, eval (pieces j) y ≤ eval (pieces i) y) →
      eval (generatorDerivative g (pieces i)) y ≤ 0)
    (x : ι → ℝ) (lam t : ℝ) (ht : 0 ≤ t) :
    maxValue (fun i y => eval (pieces i) (augment y lam))
        (Flow.transition (g.map (Rat.castHom ℝ)) t x) ≤
      maxValue (fun i y => eval (pieces i) (augment y lam)) x := by
  let payoff := fun i y => eval (pieces i) (augment y lam)
  refine maxValue_flow_le_of_active_deriv_nonpos payoff
    (fun i y => eval (generatorDerivative g (pieces i)) (augment y lam))
    (Flow.transition (g.map (Rat.castHom ℝ))) (Flow.transition_zero _)
    (fun i y s => eval_hasDerivAt_generator_transition g (pieces i) y lam s) ?_ x t ht
  intro i y hi
  exact hrows i _ (fun j => (piece_le_maxValue payoff y j).trans_eq hi.symm)

/-- Accepted rows give envelope descent for every nonnegative duration, with
the read multiplier fixed across the step. -/
theorem maxValue_le_of_checkGeneratorRows [Nonempty P] {g : Form ι}
    {pieces : P → Form (ι ⊕ Unit)} {rows : P → GeneratorRow P ι}
    (hrows : ∀ i, checkGeneratorRow g pieces i (rows i) = true)
    (x : ι → ℝ) (lam t : ℝ) (ht : 0 ≤ t) :
    maxValue (fun i y => eval (pieces i) (Sum.elim y (fun _ => lam)))
        (Flow.transition (g.map (Rat.castHom ℝ)) t x) ≤
      maxValue (fun i y => eval (pieces i) (Sum.elim y (fun _ => lam))) x := by
  refine maxValue_le_of_activeGeneratorDerivatives ?_ x lam t ht
  intro i y hactive
  obtain ⟨hn, hbound⟩ := generator_bound_of_checkGeneratorRow (hrows i)
  exact (hbound y).trans (Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (hn j) (sub_nonpos.mpr (hactive j)))

end Max.RemeshingQuadraticEnvelope

/-- info: 'Max.RemeshingQuadraticEnvelope.generator_bound_of_checkGeneratorRow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.generator_bound_of_checkGeneratorRow

/-- info: 'Max.RemeshingQuadraticEnvelope.maxValue_le_of_checkGeneratorRows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.maxValue_le_of_checkGeneratorRows
