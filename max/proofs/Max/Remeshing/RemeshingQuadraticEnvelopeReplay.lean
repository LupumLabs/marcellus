import Max.Remeshing.RemeshingQuadraticEnvelope
import Max.Remeshing.RemeshingQuadraticEnvelopeWord
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Exact rational replay of a quadratic envelope

The caller supplies the coordinate model and its word graph. Witnesses certify
comparisons against that model, including singular differences. The replay
does not infer the graph or the coordinate model from witness tables.
-/

namespace Max.RemeshingQuadraticEnvelope

set_option autoImplicit false

open Matrix
open scoped Matrix

variable {ι P N L E : Type*}

abbrev Form (ι : Type*) := Matrix ι ι ℚ

private noncomputable abbrev realMatrix {ι κ : Type*} (a : Matrix ι κ ℚ) :=
  a.map (Rat.castHom ℝ)

/-- Evaluate a rational form at a real coordinate vector. -/
noncomputable def eval [Fintype ι] (a : Form ι) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (realMatrix a *ᵥ x)

section Comparison

variable [Fintype ι] [DecidableEq ι]

/-- A weighted sum of squared rows. Zero weights and zero rows are allowed. -/
structure PsdFactor (ι : Type*) where
  weights : ι → ℚ
  rows : Form ι

def checkPsd (a : Form ι) (factor : PsdFactor ι) : Bool :=
  decide ((∀ i, 0 ≤ factor.weights i) ∧ a = factor.rowsᵀ * diagonal factor.weights * factor.rows)

theorem eval_nonneg_of_checkPsd {a : Form ι} {factor : PsdFactor ι}
    (h : checkPsd a factor = true) (x : ι → ℝ) : 0 ≤ eval a x := by
  obtain ⟨hw, he⟩ := of_decide_eq_true h
  have hd : realMatrix (diagonal factor.weights) = diagonal (fun i => (factor.weights i : ℝ)) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  have ha : realMatrix a =
      (realMatrix factor.rows)ᵀ * diagonal (fun i => (factor.weights i : ℝ)) *
        realMatrix factor.rows := by
    rw [he]
    simp only [realMatrix, Matrix.map_mul, hd]
    rfl
  have hp : (diagonal (fun i => (factor.weights i : ℝ))).PosSemidef :=
    PosSemidef.diagonal fun i => by
      change (0 : ℝ) ≤ factor.weights i
      exact_mod_cast hw i
  have hs := (hp.conjTranspose_mul_mul_same (realMatrix factor.rows)).dotProduct_mulVec_nonneg x
  rw [conjTranspose_eq_transpose_of_trivial, ← ha] at hs
  simpa [eval] using hs

omit [DecidableEq ι] in
theorem eval_sub (a b : Form ι) (x : ι → ℝ) : eval (a - b) x = eval a x - eval b x := by
  simp only [eval, Matrix.map_sub _ (map_sub (Rat.castHom ℝ)), sub_mulVec, dotProduct_sub]

theorem eval_le_of_checkPsd {a b : Form ι} {factor : PsdFactor ι}
    (h : checkPsd (b - a) factor = true) (x : ι → ℝ) : eval a x ≤ eval b x := by
  simpa only [eval_sub, sub_nonneg] using eval_nonneg_of_checkPsd h x

/-- The witness combines source pieces and factors the remaining difference. -/
structure Mixture (P ι : Type*) where
  weights : P → ℚ
  residual : PsdFactor ι

variable [Fintype P]

def checkMixture (source : P → Form ι) (lower : Form ι) (row : Mixture P ι) : Bool :=
  decide ((∀ i, 0 ≤ row.weights i) ∧ ∑ i, row.weights i = 1) &&
    checkPsd ((∑ i, row.weights i • source i) - lower) row.residual

omit [DecidableEq ι] in
theorem eval_blend (w : P → ℚ) (source : P → Form ι) (x : ι → ℝ) :
    eval (∑ i, w i • source i) x = ∑ i, (w i : ℝ) * eval (source i) x := by
  have h : realMatrix (∑ i, w i • source i) =
      ∑ i, (w i : ℝ) • realMatrix (source i) := by
    ext i j
    simp [Matrix.sum_apply, smul_eq_mul]
  simp [eval, h, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem exists_piece_of_checkMixture [Nonempty P] {source : P → Form ι} {lower : Form ι}
    {row : Mixture P ι} (h : checkMixture source lower row = true) (x : ι → ℝ) :
    ∃ i, eval lower x ≤ eval (source i) x := by
  obtain ⟨hw, hr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn, hsum⟩ := of_decide_eq_true hw
  have rc : ConvexRow (fun i => eval (source i)) (eval lower) :=
    { weight := fun i => row.weights i
      weight_nonneg := fun i => by exact_mod_cast hn i
      sum_weight := by exact_mod_cast hsum
      slack := eval ((∑ i, row.weights i • source i) - lower)
      slack_nonneg := eval_nonneg_of_checkPsd hr
      identity := fun y => by rw [eval_sub, ← eval_blend]; ring }
  have hmax := rc.le_maxValue x
  simpa only [maxValue, Finset.le_sup'_iff, Finset.mem_univ, true_and] using hmax

end Comparison

/-- The multiplier is carried unchanged by each transition. -/
def liftStep (a : Form ι) : Form (ι ⊕ Unit) := fromBlocks a 0 0 1

private theorem eval_pullback [Fintype ι] (a b : Form ι) (x : ι → ℝ) :
    eval (aᵀ * b * a) x = eval b (realMatrix a *ᵥ x) := by
  simp only [eval, realMatrix, Matrix.map_mul, ← mulVec_mulVec]
  change x ⬝ᵥ ((realMatrix a)ᵀ *ᵥ _) = _
  rw [dotProduct_transpose_mulVec]
  exact dotProduct_comm _ _

/-- Append the read multiplier to the coordinate vector. -/
def augment (x : ι → ℝ) (lam : ℝ) : ι ⊕ Unit → ℝ := Sum.elim x (fun _ => lam)

private theorem liftStep_apply [Fintype ι] (a : Form ι) (x : ι → ℝ) (lam : ℝ) :
    realMatrix (liftStep a) *ᵥ augment x lam = augment (realMatrix a *ᵥ x) lam := by
  simp [realMatrix, liftStep, fromBlocks_map, fromBlocks_mulVec, augment, Function.comp_def]

/-- The anchor payoff with an optional quadratic budget in the multiplier. -/
def payoffForm (gram : Form ι) (load : ι → ℚ) (c : ℚ) : Form (ι ⊕ Unit) :=
  fromBlocks gram (fun i _ => load i) (fun _ i => load i) (fun _ _ => c)

theorem eval_payoffForm [Fintype ι] (gram : Form ι) (load : ι → ℚ) (c : ℚ)
    (x : ι → ℝ) (lam : ℝ) :
    eval (payoffForm gram load c) (augment x lam) =
      eval gram x + 2 * lam * ((fun i => (load i : ℝ)) ⬝ᵥ x) + (c : ℝ) * lam ^ 2 := by
  have hprod : realMatrix (payoffForm gram load c) *ᵥ augment x lam =
      augment (realMatrix gram *ᵥ x + fun i => (load i : ℝ) * lam)
        (((fun i => (load i : ℝ)) ⬝ᵥ x) + (c : ℝ) * lam) := by
    ext i
    cases i <;> simp [realMatrix, payoffForm, augment, mulVec, dotProduct, Fintype.sum_sum_type]
  have hcross : (x ⬝ᵥ fun i => (load i : ℝ) * lam) =
      lam * ((fun i => (load i : ℝ)) ⬝ᵥ x) := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eval, hprod]
  simp only [augment, sumElim_dotProduct_sumElim, dotProduct_add, hcross]
  simp [eval, dotProduct]
  ring

/-- The coordinate model fixes the metric, read, operators and permitted edges. -/
structure Model (ι N L E : Type*) where
  gram : Form ι
  load : ι → ℚ
  step : L → Form ι
  source : E → N
  label : E → L
  target : E → N
  start : N
  accepting : N → Bool
  budget : ℚ

def Model.edge (m : Model ι N L E) (n : N) (l : L) (n' : N) : Prop :=
  ∃ e, m.source e = n ∧ m.label e = l ∧ m.target e = n'

noncomputable def Model.apply [Fintype ι] (m : Model ι N L E) (l : L) (x : ι → ℝ) : ι → ℝ :=
  realMatrix (m.step l) *ᵥ x

noncomputable def Model.read (m : Model ι N L E) [Fintype ι] (x : ι → ℝ) : ℝ :=
  (fun i => (m.load i : ℝ)) ⬝ᵥ x

/-- Witnesses are indexed by model edges, target pieces, and accepting nodes. -/
structure Certificate (ι N E P : Type*) where
  piece : N → P → Form (ι ⊕ Unit)
  jump : E → P → Mixture P (ι ⊕ Unit)
  cap : P → PsdFactor (ι ⊕ Unit)
  terminal : N → Mixture P (ι ⊕ Unit)

variable [Fintype ι] [DecidableEq ι] [Fintype P] [Fintype N] [Fintype E]

def check [Nonempty P] (m : Model ι N L E) (c : Certificate ι N E P) : Bool :=
  decide (0 ≤ m.budget) &&
  decide (∀ e i, checkMixture (c.piece (m.source e))
    ((liftStep (m.step (m.label e)))ᵀ * c.piece (m.target e) i * liftStep (m.step (m.label e)))
    (c.jump e i) = true) &&
  decide (∀ i, checkPsd (payoffForm m.gram m.load m.budget - c.piece m.start i) (c.cap i) = true) &&
  decide (∀ n, m.accepting n = true →
    checkMixture (c.piece n) (payoffForm m.gram m.load 0) (c.terminal n) = true)

/-- Acceptance bounds every word covered by the caller's model graph. -/
theorem read_sq_le_of_check [Nonempty P] {m : Model ι N L E} {c : Certificate ι N E P}
    (h : check m c = true) {w : List L}
    (hw : RemeshingProjectionNested.Accepts m.edge (fun n => m.accepting n = true) m.start w)
    (x : ι → ℝ) :
    (m.read (run m.apply w x) - m.read x) ^ 2 ≤
      (m.budget : ℝ) * (eval m.gram x - eval m.gram (run m.apply w x)) := by
  rcases Bool.and_eq_true_iff.mp h with ⟨h, hterminal⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, hcap⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨_, hjump⟩
  refine read_sq_le_of_accepted m.apply (fun n i y lam => eval (c.piece n i) (augment y lam))
    (eval m.gram) m.read ?_ ?_ ?_ hw x
  · rintro n l m' ⟨e, rfl, rfl, rfl⟩ i y lam
    have he := exists_piece_of_checkMixture (of_decide_eq_true hjump e i) (augment y lam)
    simpa only [eval_pullback, liftStep_apply, Model.apply] using he
  · intro i y lam
    have hc := eval_le_of_checkPsd (of_decide_eq_true hcap i) (augment y lam)
    simpa only [eval_payoffForm, Model.read] using hc
  · intro n hn y lam
    have ht := exists_piece_of_checkMixture (of_decide_eq_true hterminal n hn) (augment y lam)
    simpa only [eval_payoffForm, Rat.cast_zero, zero_mul, add_zero, Model.read] using ht

end Max.RemeshingQuadraticEnvelope
