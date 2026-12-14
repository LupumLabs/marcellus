import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorReplay

/-! # Word bounds for a finite generator family

All labels may be used in any order. Each block carries a nonnegative duration,
and the quadratic payoff uses the same multiplier on every block.
-/

namespace Max.RemeshingQuadraticEnvelope

set_option autoImplicit false

open Matrix
open scoped Matrix NNReal

variable {ι L P : Type*}

/-- Coordinate data from the model, including its full squared-energy loss budget. -/
structure GeneratorModel (ι L : Type*) where
  gram : Form ι
  load : ι → ℚ
  generator : L → Form ι
  budget : ℚ

noncomputable def GeneratorModel.apply [Fintype ι] [DecidableEq ι] (m : GeneratorModel ι L)
    (block : L × ℝ≥0) (x : ι → ℝ) : ι → ℝ :=
  Flow.transition ((m.generator block.1).map (Rat.castHom ℝ)) block.2 x

noncomputable def GeneratorModel.read [Fintype ι] (m : GeneratorModel ι L) (x : ι → ℝ) : ℝ :=
  (fun i => (m.load i : ℝ)) ⬝ᵥ x

/-- A finite envelope with one row for each generator and piece. -/
structure GeneratorCertificate (ι L P : Type*) where
  piece : P → Form (ι ⊕ Unit)
  row : L → P → GeneratorRow P ι
  cap : P → PsdFactor (ι ⊕ Unit)
  terminal : Mixture P (ι ⊕ Unit)

variable [Fintype ι] [DecidableEq ι] [Fintype L] [Fintype P]

def checkGeneratorCertificate [Nonempty P] (m : GeneratorModel ι L)
    (c : GeneratorCertificate ι L P) : Bool :=
  decide (0 ≤ m.budget) &&
    decide (∀ l i, checkGeneratorRow (m.generator l) c.piece i (c.row l i) = true) &&
    decide (∀ i, checkPsd (payoffForm m.gram m.load m.budget - c.piece i) (c.cap i) = true) &&
    checkMixture c.piece (payoffForm m.gram m.load 0) c.terminal

omit [Fintype L] in
/-- Exact flow descent, cap rows and a terminal comparison certify the gain. -/
theorem read_sq_le_of_generator_descent [Nonempty P] {m : GeneratorModel ι L}
    {pieces : P → Form (ι ⊕ Unit)} {cap : P → PsdFactor (ι ⊕ Unit)}
    {terminal : Mixture P (ι ⊕ Unit)}
    (hstep : ∀ block y lam,
      maxValue (fun i z => eval (pieces i) (augment z lam)) (m.apply block y) ≤
        maxValue (fun i z => eval (pieces i) (augment z lam)) y)
    (hcap : ∀ i, checkPsd (payoffForm m.gram m.load m.budget - pieces i) (cap i) = true)
    (hterminal : checkMixture pieces (payoffForm m.gram m.load 0) terminal = true)
    (w : List (L × ℝ≥0)) (x : ι → ℝ) :
    (m.read (run m.apply w x) - m.read x) ^ 2 ≤
      (m.budget : ℝ) * (eval m.gram x - eval m.gram (run m.apply w x)) := by
  refine read_sq_le_of_word m.apply (fun i y lam => eval (pieces i) (augment y lam))
    (eval m.gram) m.read ?_ ?_ ?_ w x
  · intro block i y lam
    exact (maxValue_le_maxValue_iff _ _ y (m.apply block y)).mp (hstep block y lam) i
  · intro i y lam
    have hc := eval_le_of_checkPsd (hcap i) (augment y lam)
    simpa only [eval_payoffForm, GeneratorModel.read] using hc
  · intro y lam
    have ht := exists_piece_of_checkMixture hterminal (augment y lam)
    simpa only [eval_payoffForm, Rat.cast_zero, zero_mul, add_zero, GeneratorModel.read] using ht

omit [Fintype L] in
/-- Local proofs on the closed active regions compose along every finite word. -/
theorem read_sq_le_of_activeGeneratorDerivatives [Nonempty P] {m : GeneratorModel ι L}
    {pieces : P → Form (ι ⊕ Unit)} {cap : P → PsdFactor (ι ⊕ Unit)}
    {terminal : Mixture P (ι ⊕ Unit)}
    (hrows : ∀ l i y, (∀ j, eval (pieces j) y ≤ eval (pieces i) y) →
      eval (generatorDerivative (m.generator l) (pieces i)) y ≤ 0)
    (hcap : ∀ i, checkPsd (payoffForm m.gram m.load m.budget - pieces i) (cap i) = true)
    (hterminal : checkMixture pieces (payoffForm m.gram m.load 0) terminal = true)
    (w : List (L × ℝ≥0)) (x : ι → ℝ) :
    (m.read (run m.apply w x) - m.read x) ^ 2 ≤
      (m.budget : ℝ) * (eval m.gram x - eval m.gram (run m.apply w x)) := by
  refine read_sq_le_of_generator_descent ?_ hcap hterminal w x
  intro block y lam
  exact maxValue_le_of_activeGeneratorDerivatives (hrows block.1) y lam block.2 block.2.coe_nonneg

/-- Every finite switching word satisfies the signed read bound at the model's budget. -/
theorem read_sq_le_of_checkGeneratorCertificate [Nonempty P]
    {m : GeneratorModel ι L} {c : GeneratorCertificate ι L P}
    (h : checkGeneratorCertificate m c = true) (w : List (L × ℝ≥0)) (x : ι → ℝ) :
    (m.read (run m.apply w x) - m.read x) ^ 2 ≤
      (m.budget : ℝ) * (eval m.gram x - eval m.gram (run m.apply w x)) := by
  rcases Bool.and_eq_true_iff.mp h with ⟨h, hterminal⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, hcap⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨_, hrows⟩
  refine read_sq_le_of_generator_descent ?_ (of_decide_eq_true hcap) hterminal w x
  intro block y lam
  exact maxValue_le_of_checkGeneratorRows (of_decide_eq_true hrows block.1)
    y lam block.2 block.2.coe_nonneg

end Max.RemeshingQuadraticEnvelope

/-- info: 'Max.RemeshingQuadraticEnvelope.read_sq_le_of_checkGeneratorCertificate'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.read_sq_le_of_checkGeneratorCertificate
