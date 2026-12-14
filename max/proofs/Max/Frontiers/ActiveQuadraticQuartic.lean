import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorWord

/-! # Exact quartic incompatibility for homogeneous active guards

A possible violation makes the derivative positive and every comparison
nonnegative. An exact zero identity containing the derivative square then
rules out the violation.
-/

namespace Max.ActiveQuadraticQuartic

set_option autoImplicit false

open RemeshingQuadraticEnvelope
open scoped BigOperators Matrix

variable {n P : Type*}

/-- Each factor is nonnegative at an alleged violation. -/
inductive Factor (P : Type*)
  | guard (index : P)
  | derivative

/-- Each summand is a weighted product of two homogeneous quadratics. -/
inductive Term (n P : Type*)
  | square (weight : ℚ) (quadratic : Form n)
  | linearSquareMul (weight : ℚ) (linear : n → ℚ) (factor : Factor P)
  | product (weight : ℚ) (left right : Factor P)

def Term.weight : Term n P → ℚ
  | .square w _ | .linearSquareMul w _ _ | .product w _ _ => w

def Factor.form (p : Form n) (guards : P → Form n) : Factor P → Form n
  | .guard i => guards i
  | .derivative => p

abbrev Coefficients (n : Type*) := n → n → n → n → ℚ

private def oriented (a b : Form n) : Coefficients n :=
  fun i j k l => (a i j + a j i) * (b k l + b l k)

private def swapMiddle (c : Coefficients n) : Coefficients n := fun i j k l => c i k j l

private def swapLast (c : Coefficients n) : Coefficients n := fun i j k l => c i j l k

/-- Sum the three pairings in both orientations. Within each pair both orders
are included by adding the transposed form. -/
def productCoefficients (a b : Form n) : Coefficients n :=
  let paired := oriented a b + oriented b a
  paired + swapMiddle paired + swapLast (swapMiddle paired)

def Term.coefficients (p : Form n) (guards : P → Form n) : Term n P → Coefficients n
  | .square w a => w • productCoefficients a a
  | .linearSquareMul w a f => w • productCoefficients (Matrix.vecMulVec a a) (f.form p guards)
  | .product w f h => w • productCoefficients (f.form p guards) (h.form p guards)

variable [Fintype n]

/-- Check the weight signs and the exact symmetrized coefficient identities. -/
def check [DecidableEq n] (p : Form n) (guards : P → Form n) (terms : List (Term n P)) : Bool :=
  let total := productCoefficients p p + (terms.map (Term.coefficients p guards)).sum
  terms.all (fun t => decide (0 ≤ t.weight)) && decide (∀ i j k l, total i j k l = 0)

private noncomputable def evalQuartic (y : n → ℝ) : Coefficients n →ₗ[ℚ] ℝ where
  toFun c := ∑ i, ∑ j, ∑ k, ∑ l, (c i j k l : ℝ) * (y i * y j * y k * y l)
  map_add' a b := by simp [Rat.cast_add, add_mul, Finset.sum_add_distrib]
  map_smul' w a := by
    simp [Rat.smul_def, Rat.cast_mul, mul_assoc, Finset.mul_sum]

private theorem evalQuartic_swapMiddle (y : n → ℝ) (c : Coefficients n) :
    evalQuartic y (swapMiddle c) = evalQuartic y c := by
  change (∑ i, ∑ j, ∑ k, ∑ l, (c i k j l : ℝ) * (y i * y j * y k * y l)) = _
  change _ = ∑ i, ∑ j, ∑ k, ∑ l, (c i j k l : ℝ) * (y i * y j * y k * y l)
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem evalQuartic_swapLast (y : n → ℝ) (c : Coefficients n) :
    evalQuartic y (swapLast c) = evalQuartic y c := by
  change (∑ i, ∑ j, ∑ k, ∑ l, (c i j l k : ℝ) * (y i * y j * y k * y l)) = _
  change _ = ∑ i, ∑ j, ∑ k, ∑ l, (c i j k l : ℝ) * (y i * y j * y k * y l)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem eval_quadratic (a : Form n) (y : n → ℝ) :
    (∑ i, ∑ j, (a i j : ℝ) * (y i * y j)) = eval a y := by
  simp only [eval, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (a i j : ℝ) * (y i * y j) = y i * ((a i j : ℝ) * y j)
  ring

private theorem eval_symmetric (a : Form n) (y : n → ℝ) :
    (∑ i, ∑ j, ((a i j + a j i : ℚ) : ℝ) * (y i * y j)) = 2 * eval a y := by
  have transposed : (∑ i, ∑ j, (a j i : ℝ) * (y i * y j)) = eval a y := by
    rw [Finset.sum_comm]
    simp_rw [mul_comm (y _) (y _)]
    exact eval_quadratic a y
  rw [show (∑ i, ∑ j, ((a i j + a j i : ℚ) : ℝ) * (y i * y j)) =
      (∑ i, ∑ j, (a i j : ℝ) * (y i * y j)) + (∑ i, ∑ j, (a j i : ℝ) * (y i * y j)) by
    simp only [Rat.cast_add, add_mul, Finset.sum_add_distrib],
    eval_quadratic, transposed]
  ring

private theorem eval_oriented (a b : Form n) (y : n → ℝ) :
    evalQuartic y (oriented a b) = 4 * eval a y * eval b y := by
  calc
    _ = (∑ i, ∑ j, ((a i j + a j i : ℚ) : ℝ) * (y i * y j)) *
        (∑ k, ∑ l, ((b k l + b l k : ℚ) : ℝ) * (y k * y l)) := by
      change (∑ i, ∑ j, ∑ k, ∑ l, (oriented a b i j k l : ℝ) * (y i * y j * y k * y l)) = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      simp only [oriented, Rat.cast_mul]
      ring
    _ = _ := by rw [eval_symmetric, eval_symmetric]; ring

/-- The coefficient evaluation counts the quadratic product once for each of
the 24 permutations of four slots, including repeated indices. -/
private theorem eval_productCoefficients (a b : Form n) (y : n → ℝ) :
    evalQuartic y (productCoefficients a b) = 24 * eval a y * eval b y := by
  simp only [productCoefficients, evalQuartic_swapLast, evalQuartic_swapMiddle, map_add, eval_oriented]
  ring

private theorem factor_nonneg {p : Form n} {guards : P → Form n} {y : n → ℝ}
    (hp : 0 ≤ eval p y) (hg : ∀ i, 0 ≤ eval (guards i) y) (f : Factor P) :
    0 ≤ eval (f.form p guards) y := by
  cases f with
  | guard i => exact hg i
  | derivative => exact hp

private theorem eval_outer_nonneg (a : n → ℚ) (y : n → ℝ) : 0 ≤ eval (Matrix.vecMulVec a a) y := by
  rw [← eval_quadratic]
  calc
    0 ≤ (∑ i, (a i : ℝ) * y i) ^ 2 := sq_nonneg _
    _ = _ := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, Matrix.vecMulVec_apply, Rat.cast_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem term_nonneg {p : Form n} {guards : P → Form n} {y : n → ℝ}
    (hp : 0 ≤ eval p y) (hg : ∀ i, 0 ≤ eval (guards i) y) (t : Term n P) (hw : 0 ≤ t.weight) :
    0 ≤ evalQuartic y (t.coefficients p guards) := by
  have weight_nonneg : 0 ≤ (t.weight : ℝ) := by exact_mod_cast hw
  cases t with
  | square w a =>
    simp only [Term.weight] at weight_nonneg
    rw [Term.coefficients, map_smul, eval_productCoefficients, Rat.smul_def, mul_assoc, ← sq]
    exact mul_nonneg weight_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
  | linearSquareMul w a f =>
    simp only [Term.weight] at weight_nonneg
    rw [Term.coefficients, map_smul, eval_productCoefficients, Rat.smul_def]
    exact mul_nonneg weight_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (eval_outer_nonneg a y)) (factor_nonneg hp hg f))
  | product w f h =>
    simp only [Term.weight] at weight_nonneg
    rw [Term.coefficients, map_smul, eval_productCoefficients, Rat.smul_def]
    exact mul_nonneg weight_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (factor_nonneg hp hg f)) (factor_nonneg hp hg h))

/-- The closed guard inequalities suffice, including points where some guards vanish. -/
theorem eval_nonpos_of_check [DecidableEq n] {p : Form n} {guards : P → Form n}
    {terms : List (Term n P)} (h : check p guards terms = true) (y : n → ℝ)
    (hg : ∀ i, 0 ≤ eval (guards i) y) : eval p y ≤ 0 := by
  obtain ⟨hw, hidentity⟩ := Bool.and_eq_true_iff.mp h
  have zeroCoeffs : productCoefficients p p + (terms.map (Term.coefficients p guards)).sum = 0 := by
    funext i j k l
    exact of_decide_eq_true hidentity i j k l
  have evaluated := congrArg (evalQuartic y) zeroCoeffs
  simp only [map_add, map_list_sum, List.map_map, map_zero, eval_productCoefficients] at evaluated
  by_contra hle
  have hp := lt_of_not_ge hle
  have hs : 0 ≤ (terms.map (evalQuartic y ∘ Term.coefficients p guards)).sum := by
    apply List.sum_nonneg
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact term_nonneg hp.le hg t (of_decide_eq_true ((List.all_eq_true.mp hw) t ht))
  exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) hp) hp) hs)) evaluated

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Recompute the derivative and comparisons from the selected model row. -/
def checkActiveRow (g : Form ι) (pieces : P → Form (ι ⊕ Unit)) (i : P)
    (terms : List (Term (ι ⊕ Unit) P)) : Bool :=
  check (generatorDerivative g (pieces i)) (fun j => pieces i - pieces j) terms

theorem derivative_nonpos_of_checkActiveRow {g : Form ι} {pieces : P → Form (ι ⊕ Unit)}
    {i : P} {terms : List (Term (ι ⊕ Unit) P)} (h : checkActiveRow g pieces i terms = true)
    (y : ι ⊕ Unit → ℝ) (active : ∀ j, eval (pieces j) y ≤ eval (pieces i) y) :
    eval (generatorDerivative g (pieces i)) y ≤ 0 := by
  apply eval_nonpos_of_check h
  intro j
  rw [eval_sub]
  exact sub_nonneg.mpr (active j)

/-- info: 'Max.ActiveQuadraticQuartic.derivative_nonpos_of_checkActiveRow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms derivative_nonpos_of_checkActiveRow

end Max.ActiveQuadraticQuartic
