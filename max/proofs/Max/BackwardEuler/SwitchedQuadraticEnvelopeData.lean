import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorWord

/-! # The six-piece switched model

The state coordinates are `u`, `v`, `w` and the augmented coordinate is `λ`.
Mode indices 0 and 1 are the report's modes 1 and 2 respectively.
-/

namespace Max.SwitchedQuadraticEnvelope

set_option autoImplicit false

open Matrix RemeshingQuadraticEnvelope
open scoped Matrix

abbrev Coord := Fin 3
abbrev Aug := Coord ⊕ Unit
abbrev Mode := Fin 2
abbrev Piece := Fin 6

def four {K : Type*} (u v w lam : K) : Aug → K := Sum.elim ![u, v, w] (fun _ => lam)

def gram : Form Coord := (3 : ℚ) • (1 : Form Coord)

def load : Coord → ℚ := ![1, 0, 1]

def generator : Mode → Form Coord :=
  ![!![1, 0, 0; 0, 0, 0; 0, 0, 1], !![1/2, 0, 1/2; 0, 1, 0; 1/2, 0, 1/2]]

def model : GeneratorModel Coord Mode := ⟨gram, load, generator, 3⟩

def anchor : Form Aug := payoffForm gram load 0

def readPiece : Form Aug := four (four (3/2) 0 (-3/2) 0) (four 0 3 0 0)
  (four (-3/2) 0 (3/2) 0) 0

def guardUV : Form Aug := four (four 0 (1/2) 0 0) (four (1/2) 0 0 0) 0 0

def guardVW : Form Aug := four 0 (four 0 0 (1/2) 0) (four 0 (1/2) 0 0) 0

def guardCircle : Form Aug := diagonal (four (-1) 1 (-1) 0)

def jPieceAt (tau : ℚ) : Form Aug := four (four tau 0 (1/2) 0) (four 0 1 0 0)
  (four (1/2) 0 tau 0) (four 0 0 0 1)

/-- The piece formulas are shared by the fixed fixture and the rate-complete endpoint. -/
def piecesAt (tau : ℚ) : Piece → Form Aug :=
  let j := jPieceAt tau
  ![anchor, readPiece, j, j - guardUV, j - guardVW, j - guardCircle]

/-- The fixed piece order is `Q`, `Hr`, `J`, `Ju`, `Jw`, `Jc`. -/
def pieces : Piece → Form Aug := piecesAt (2/5)

abbrev jPiece : Form Aug := pieces 2

abbrev juPiece : Form Aug := pieces 3

abbrev jwPiece : Form Aug := pieces 4

abbrev jcPiece : Form Aug := pieces 5

theorem pieces_symmetric (i : Piece) : (pieces i).IsSymm := by
  fin_cases i <;> decide +kernel

theorem generator_projection (m : Mode) :
    (generator m).IsSymm ∧ generator m * generator m = generator m := by
  fin_cases m <;> decide +kernel

theorem generators_commute : generator 0 * generator 1 = generator 1 * generator 0 := by
  decide +kernel

theorem read_generator_eigenvector (m : Mode) : generator m *ᵥ load = load := by
  fin_cases m <;> decide +kernel

theorem gram_posDef : (gram.map (Rat.castHom ℝ)).PosDef := by
  have h : gram.map (Rat.castHom ℝ) = diagonal (fun _ : Coord => (3 : ℝ)) := by
    ext i j
    by_cases hij : i = j <;> norm_num [gram, Matrix.one_apply, Matrix.diagonal_apply, hij]
  rw [h]
  exact PosDef.diagonal fun _ => by norm_num

private def lossFactor (m : Mode) : PsdFactor Coord :=
  ⟨![3, if m = 0 then 3 else 3/2, 0],
    if m = 0 then ![![1, 0, 0], ![0, 0, 1], 0] else ![![0, 1, 0], ![1, 0, 1], 0]⟩

/-- The supplied metric times each generator is positive semidefinite. -/
theorem loss_checked (m : Mode) : checkPsd (gram * generator m) (lossFactor m) = true := by
  fin_cases m <;> decide +kernel

def fixedDirection : Mode → Coord → ℚ := ![![0, 1, 0], ![1, 0, -1]]

/-- Each real kernel is the line spanned by the indicated null vector. -/
theorem kernel_eq_line (m : Mode) (x : Coord → ℝ) :
    (generator m).map (Rat.castHom ℝ) *ᵥ x = 0 ↔
      ∃ t : ℝ, x = t • (fun j => (fixedDirection m j : ℝ)) := by
  constructor
  · intro h
    have hu := congrFun h 0
    have hv := congrFun h 1
    have hw := congrFun h 2
    fin_cases m <;> norm_num [generator, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two] at hu hv hw
    · refine ⟨x 1, ?_⟩
      funext j
      fin_cases j <;> norm_num [fixedDirection, Matrix.cons_val_two] <;> assumption
    · refine ⟨x 0, ?_⟩
      funext j
      fin_cases j <;> norm_num [fixedDirection, Matrix.cons_val_two]
      · exact hv
      · change x 2 = -x 0
        linarith only [hu]
  · rintro ⟨t, rfl⟩
    funext j
    fin_cases m <;> fin_cases j <;> norm_num [generator, fixedDirection, mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

theorem distinct_generator_kernels :
    ∃ x : Coord → ℝ, (generator 0).map (Rat.castHom ℝ) *ᵥ x = 0 ∧
      (generator 1).map (Rat.castHom ℝ) *ᵥ x ≠ 0 := by
  refine ⟨![0, 1, 0], ?_, ?_⟩
  · funext j
    fin_cases j <;> norm_num [generator, mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  · intro h
    have h1 := congrFun h (1 : Coord)
    norm_num [generator, mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two] at h1

private def lambdaAxis : Aug → ℚ := four 0 0 0 1

private def lambdaShift : Aug → ℚ := four (1/2) 0 (1/2) 1

private def plusAxis : Aug → ℚ := four 1 0 1 0

private def minusAxis : Aug → ℚ := four 1 0 (-1) 0

private def vAxis : Aug → ℚ := four 0 1 0 0

/-- Exact weighted-square factors of `Q + 3 λ² - H` on the admissible cap range. -/
def capFactorsAt (tau : ℚ) (_htau : tau ≤ 1 / 2) : Piece → PsdFactor Aug :=
  let r := 19/8 - tau
  let r' := 5/2 - tau - 1/r
  ![⟨four 3 0 0 0, four lambdaAxis 0 0 0⟩,
    ⟨four (3/2) (7/3) 0 0, four (four 1 0 1 (2/3)) lambdaAxis 0 0⟩,
    ⟨four 2 (3/4 - tau/2) (7/4 - tau/2) 2, four lambdaShift plusAxis minusAxis vAxis⟩,
    ⟨four 2 2 r r', four lambdaShift (four (1/4) 1 0 0) (four 1 0 (-1/r) 0)
      (four 0 0 1 0)⟩,
    ⟨four 2 2 r r', four lambdaShift (four 0 1 (1/4) 0) (four (-1/r) 0 1 0)
      (four 1 0 0 0)⟩,
    ⟨four 2 (1/4 - tau/2) (5/4 - tau/2) 3, four lambdaShift plusAxis minusAxis vAxis⟩]

def capFactors : Piece → PsdFactor Aug := capFactorsAt (2/5) (by norm_num)

theorem cap_checked (i : Piece) :
    checkPsd (payoffForm model.gram model.load model.budget - pieces i) (capFactors i) = true := by
  fin_cases i <;> decide +kernel

def terminal : Mixture Piece Aug := ⟨![1, 0, 0, 0, 0, 0], ⟨0, 0⟩⟩

theorem terminal_checked :
    checkMixture pieces (payoffForm model.gram model.load 0) terminal = true := by
  decide +kernel

/-- The evaluation table uses the supplied coordinate order. -/
noncomputable def pieceValue (i : Piece) (u v w lam : ℝ) : ℝ :=
  match i.val with
  | 0 => 3*(u^2 + v^2 + w^2) + 2*lam*(u+w)
  | 1 => 3*v^2 + (3/2)*(u-w)^2
  | 2 => (2/5)*(u^2+w^2) + u*w + v^2 + lam^2
  | 3 => (2/5)*(u^2+w^2) + u*w + v^2 + lam^2 - u*v
  | 4 => (2/5)*(u^2+w^2) + u*w + v^2 + lam^2 - v*w
  | _ => (7/5)*(u^2+w^2) + u*w + lam^2

theorem piece_eval (i : Piece) (y : Aug → ℝ) :
    eval (pieces i) y = pieceValue i (y (.inl 0)) (y (.inl 1)) (y (.inl 2)) (y (.inr ())) := by
  fin_cases i <;> norm_num [eval, pieces, piecesAt, pieceValue, anchor, payoffForm, gram, load,
    readPiece, jPieceAt, guardUV, guardVW, guardCircle, four, mulVec,
    dotProduct, smul_eq_mul, Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.one_apply,
    Matrix.diagonal_apply, Matrix.cons_val] <;> simp +decide <;> ring

theorem guard_eval (y : Aug → ℝ) :
    eval (pieces 2 - pieces 3) y = y (.inl 0) * y (.inl 1) ∧
    eval (pieces 2 - pieces 4) y = y (.inl 1) * y (.inl 2) ∧
    eval (pieces 2 - pieces 5) y = y (.inl 1)^2 - y (.inl 0)^2 - y (.inl 2)^2 := by
  simp only [eval_sub, piece_eval]
  norm_num [pieceValue]
  ring

/-- The negatives of the two generator derivatives, in piece order. -/
noncomputable def negativeDerivativeValue (m : Mode) (i : Piece) (u v w lam : ℝ) : ℝ :=
  let a := u+w
  let b := u-w
  let n := u^2+w^2
  match m.val, i.val with
  | 0, 0 => 6*n + 2*lam*a
  | 0, 1 => 3*b^2
  | 0, 2 => (4/5)*n + 2*u*w
  | 0, 3 => (4/5)*n + 2*u*w - u*v
  | 0, 4 => (4/5)*n + 2*u*w - v*w
  | 0, _ => (19/10)*a^2 + (9/10)*b^2
  | _, 0 => 3*a^2 + 6*v^2 + 2*lam*a
  | _, 1 => 6*v^2
  | _, 2 => (9/10)*a^2 + 2*v^2
  | _, 3 => (9/10)*a^2 + 2*v^2 - (3*u+w)*v/2
  | _, 4 => (9/10)*a^2 + 2*v^2 - (u+3*w)*v/2
  | _, _ => (19/10)*a^2

theorem negative_derivative_eval (m : Mode) (i : Piece) (y : Aug → ℝ) :
    -eval (generatorDerivative (generator m) (pieces i)) y =
      negativeDerivativeValue m i (y (.inl 0)) (y (.inl 1)) (y (.inl 2)) (y (.inr ())) := by
  rw [eval_generatorDerivative]
  fin_cases m <;> fin_cases i <;> norm_num [negativeDerivativeValue, generator, liftGenerator,
    pieces, piecesAt, anchor, payoffForm, gram, load, readPiece, jPieceAt,
    guardUV, guardVW, guardCircle, four, mulVec, dotProduct, smul_eq_mul, Fintype.sum_sum_type,
    Fin.sum_univ_three, Matrix.one_apply, Matrix.diagonal_apply, Matrix.cons_val] <;>
    simp +decide <;> ring

end Max.SwitchedQuadraticEnvelope
