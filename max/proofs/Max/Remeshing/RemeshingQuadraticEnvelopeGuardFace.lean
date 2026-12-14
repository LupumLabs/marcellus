import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorWord

/-! # Exact replay on an active guard face

If a piece has a globally dominating piece, activity forces the two values
to agree. A factored difference gives linear equations on that face. A row
can use these equations in its derivative comparison while keeping both PSD
obligations in the existing rational format.
-/

namespace Max.RemeshingQuadraticEnvelope

set_option autoImplicit false

open Matrix
open scoped Matrix NNReal

variable {ι P L : Type*}

/-- The face factor certifies the dominating difference. The multiplier
combines its vanishing rows with linear forms to cancel a derivative cross term. -/
structure GuardFaceRow (P ι : Type*) where
  dominator : P
  face : PsdFactor (ι ⊕ Unit)
  multiplier : Form (ι ⊕ Unit)
  residual : PsdFactor (ι ⊕ Unit)

/-- Both row formats prove nonpositive derivatives on the closed active set. -/
inductive ActiveGeneratorRow (P ι : Type*) where
  | rate (row : GeneratorRow P ι)
  | guardFace (row : GuardFaceRow P ι)

section Face

variable {n : Type*} [Fintype n] [DecidableEq n]

private def guardFaceRows (f : PsdFactor n) : Form n := diagonal f.weights * f.rows

/-- With `C` the weighted face rows, this form vanishes wherever `C *ᵥ y = 0`. -/
def guardFaceCorrection (f : PsdFactor n) (multiplier : Form n) : Form n :=
  (guardFaceRows f)ᵀ * multiplier + multiplierᵀ * guardFaceRows f

private theorem guardFaceRows_mulVec_eq_zero {a : Form n} {f : PsdFactor n}
    (h : checkPsd a f = true) (y : n → ℝ) (hzero : eval a y = 0) :
    (guardFaceRows f).map (Rat.castHom ℝ) *ᵥ y = 0 := by
  obtain ⟨hn, ha⟩ := of_decide_eq_true h
  let weight : n → ℝ := fun i => f.weights i
  let values := (f.rows.map (Rat.castHom ℝ)) *ᵥ y
  have hweight : ∀ i, 0 ≤ weight i := fun i => by
    change 0 ≤ (f.weights i : ℝ)
    exact_mod_cast hn i
  have hdiag : (diagonal f.weights).map (Rat.castHom ℝ) = diagonal weight := by
    ext i j
    by_cases h : i = j <;> simp [h, weight]
  have hvalues : eval a y = ∑ i, values i * (weight i * values i) := by
    rw [ha]
    simp only [eval, Matrix.map_mul, transpose_map, hdiag, ← mulVec_mulVec,
      dotProduct_transpose_mulVec]
    change (diagonal weight *ᵥ values) ⬝ᵥ values = _
    rw [dotProduct_comm]
    simp only [dotProduct, Matrix.mulVec_diagonal]
  have hsum : ∑ i, values i * (weight i * values i) = 0 := hvalues.symm.trans hzero
  have hnterm (j : n) : 0 ≤ values j * (weight j * values j) := by
    rw [show values j * (weight j * values j) = weight j * (values j * values j) by ring]
    exact mul_nonneg (hweight j) (mul_self_nonneg _)
  funext i
  have hterm : values i * (weight i * values i) = 0 :=
    congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hnterm).mp hsum) i
  simp only [guardFaceRows, Matrix.map_mul, hdiag, ← mulVec_mulVec, Matrix.mulVec_diagonal,
    Pi.zero_apply]
  rcases mul_eq_zero.mp hterm with hv | hw
  · change weight i * values i = 0
    simp [hv]
  · exact hw

private theorem eval_guardFaceCorrection_of_zero {f : PsdFactor n} {multiplier : Form n}
    (y : n → ℝ) (hzero : (guardFaceRows f).map (Rat.castHom ℝ) *ᵥ y = 0) :
    eval (guardFaceCorrection f multiplier) y = 0 := by
  simp only [guardFaceCorrection, eval, Matrix.map_add _ (map_add (Rat.castHom ℝ)),
    Matrix.map_mul, transpose_map, add_mulVec, dotProduct_add, ← mulVec_mulVec,
    dotProduct_transpose_mulVec, hzero, zero_dotProduct, dotProduct_zero, add_zero]

end Face

variable [Fintype ι] [DecidableEq ι]

/-- Check a dominating difference and the derivative after eliminating its face equations. -/
def checkGuardFaceRow (g : Form ι) (pieces : P → Form (ι ⊕ Unit)) (i : P)
    (row : GuardFaceRow P ι) : Bool :=
  checkPsd (pieces row.dominator - pieces i) row.face &&
    checkPsd (guardFaceCorrection row.face row.multiplier - generatorDerivative g (pieces i))
      row.residual

/-- It suffices for the candidate piece to beat the selected dominator at this input. -/
theorem derivative_nonpos_of_checkGuardFaceRow {g : Form ι} {pieces : P → Form (ι ⊕ Unit)}
    {i : P} {row : GuardFaceRow P ι} (h : checkGuardFaceRow g pieces i row = true)
    (y : ι ⊕ Unit → ℝ) (hactive : eval (pieces row.dominator) y ≤ eval (pieces i) y) :
    eval (generatorDerivative g (pieces i)) y ≤ 0 := by
  obtain ⟨hface, hresidual⟩ := Bool.and_eq_true_iff.mp h
  have hzero : eval (pieces row.dominator - pieces i) y = 0 :=
    le_antisymm (by simpa only [eval_sub, sub_nonpos] using hactive)
      (eval_nonneg_of_checkPsd hface y)
  have hkernel := guardFaceRows_mulVec_eq_zero hface y hzero
  calc
    _ ≤ eval (guardFaceCorrection row.face row.multiplier) y := eval_le_of_checkPsd hresidual y
    _ = 0 := eval_guardFaceCorrection_of_zero y hkernel

variable [Fintype P]

def checkActiveGeneratorRow (g : Form ι) (pieces : P → Form (ι ⊕ Unit)) (i : P) :
    ActiveGeneratorRow P ι → Bool
  | .rate row => checkGeneratorRow g pieces i row
  | .guardFace row => checkGuardFaceRow g pieces i row

theorem derivative_nonpos_of_checkActiveGeneratorRow {g : Form ι} {pieces : P → Form (ι ⊕ Unit)}
    {i : P} {row : ActiveGeneratorRow P ι} (h : checkActiveGeneratorRow g pieces i row = true)
    (y : ι ⊕ Unit → ℝ) (hactive : ∀ j, eval (pieces j) y ≤ eval (pieces i) y) :
    eval (generatorDerivative g (pieces i)) y ≤ 0 := by
  cases row with
  | rate row =>
    obtain ⟨hn, hbound⟩ := generator_bound_of_checkGeneratorRow h
    exact (hbound y).trans (Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hn j) (sub_nonpos.mpr (hactive j)))
  | guardFace row => exact derivative_nonpos_of_checkGuardFaceRow h y (hactive row.dominator)

/-- A mixed set of checked rows gives descent for every exact flow duration. -/
theorem maxValue_le_of_checkActiveGeneratorRows [Nonempty P] {g : Form ι}
    {pieces : P → Form (ι ⊕ Unit)} {rows : P → ActiveGeneratorRow P ι}
    (hrows : ∀ i, checkActiveGeneratorRow g pieces i (rows i) = true)
    (x : ι → ℝ) (lam t : ℝ) (ht : 0 ≤ t) :
    maxValue (fun i y => eval (pieces i) (augment y lam))
        (Flow.transition (g.map (Rat.castHom ℝ)) t x) ≤
      maxValue (fun i y => eval (pieces i) (augment y lam)) x :=
  maxValue_le_of_activeGeneratorDerivatives
    (fun i y active => derivative_nonpos_of_checkActiveGeneratorRow (hrows i) y active) x lam t ht

/-- Checked local rows, global caps and the terminal comparison certify every word. -/
theorem read_sq_le_of_checkActiveGeneratorRows [Nonempty P] {m : GeneratorModel ι L}
    {pieces : P → Form (ι ⊕ Unit)} {rows : L → P → ActiveGeneratorRow P ι}
    {cap : P → PsdFactor (ι ⊕ Unit)} {terminal : Mixture P (ι ⊕ Unit)}
    (hrows : ∀ l i, checkActiveGeneratorRow (m.generator l) pieces i (rows l i) = true)
    (hcap : ∀ i, checkPsd (payoffForm m.gram m.load m.budget - pieces i) (cap i) = true)
    (hterminal : checkMixture pieces (payoffForm m.gram m.load 0) terminal = true)
    (w : List (L × ℝ≥0)) (x : ι → ℝ) :
    (m.read (run m.apply w x) - m.read x) ^ 2 ≤
      (m.budget : ℝ) * (eval m.gram x - eval m.gram (run m.apply w x)) :=
  read_sq_le_of_activeGeneratorDerivatives
    (fun l i y active => derivative_nonpos_of_checkActiveGeneratorRow (hrows l i) y active) hcap hterminal w x

end Max.RemeshingQuadraticEnvelope

/-- info: 'Max.RemeshingQuadraticEnvelope.read_sq_le_of_checkActiveGeneratorRows'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.read_sq_le_of_checkActiveGeneratorRows
