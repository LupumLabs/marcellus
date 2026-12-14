import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Max.Remeshing.SimplexBernsteinDiamondComparisonBounds
import Max.Remeshing.SimplexBernsteinDiamondComparisons
import Max.Remeshing.SimplexBernsteinDiamondCross
import Max.Remeshing.SimplexBernsteinDiamondPositive

/-!
# Order inequalities for the diamond frames

The cross Gram `gram s t` of the two jump coordinates is read from the data of
`Max.SimplexBernsteinDiamondData`. The other functions are stated by formulas: the frame vectors
`frameU a = (-41/60 + a^2/8, -1)` and `frameV a = R(gram a a *ᵥ frameU a)` with
`R(x, y) = (-y, x)`, the frame `frame a` with columns `frameU a` and `frameV a`, the fields
`weight a = (4 + 10 a^2, -6 + 11 a^2)` and `weightMinus a = weight a - (5/4, 0)`, and the load
`load a` of the read. `gram_eq` identifies `gram s t` with
`(jump s)ᵀ (moment t - moment s momentInverse moment t) jump t` for all real `s`, `t`, where
`moment a` is the stated closed form of `∫_a^1 ∫_0^1 Y Fᵀ F dY dw` and `momentInverse` is the
inverse of `moment (-1)` (`moment_mul_momentInverse`). Lean checks the stated data and identities,
not the integrals behind `moment` and `readMoment`, and not the geometric derivation of the Gram
formula. In that derivation the cross Gram is this formula for `s ≤ t` and its transpose for
`t < s`; `crossGram` puts the two cases together, and `crossGram_swap` is the transpose relation.

For `-1/4 ≤ a ≤ 1/4`, `frameU_gram_frameU_ge` and `frameV_gram_frameV_ge` bound the diagonal
forms below by positive constants, and `frameU_gram_frameV` gives orthogonality for every real
`a`. For `-1/4 ≤ s ≤ t ≤ 1/4`, the entries of `crossFrame s t = (frame s)ᵀ gram s t frame t` are
nonnegative, the diagonal entries are at least positive constants, and the off-diagonal entries
are at least positive constants times `t - s`. With the same hypotheses, the forward and reverse
differences `forwardDiff k s t` and `reverseDiff k s t` are at least positive constants times
`t - s` for `k = weight` and `k = weightMinus`, and nonnegative for every
`mixedWeight θ = (1 - θ) weight + θ weightMinus` with `0 ≤ θ ≤ 1`. For such `θ`, `step_nonneg`,
`step_forward` and `step_backward` restate these for a step from any center `a` to any center
`b` of `[-1/4, 1/4]` with `crossGram`. `start_weight` and `start_weightMinus` give the values at
`0` of `(frame a)ᵀ (gram a a k a)`, and `start_weight_ge` and `start_weightMinus_ge` bound them
below by positive constants for `-1/4 ≤ a ≤ 1/4`.

`load_identity`, `loadScale_pos` and `shiftDenominator_pos` hold for every real `a`, and
`startShift a ≥ 0` for every real `a`. For `|a| ≤ 1/4`, `startShift a ≤ 5/4`,
`startScale a > 0`, and `load_eq_shift` writes `12 • load a` as `startScale a` times
`gram a a *ᵥ (weight a - (startShift a, 0))`. `weight_sub_shift` writes `weight a - (z, 0)`, for
all real `a` and `z`, as the combination of `weight a` and `weightMinus a` with weight `4 z / 5` on
`weightMinus a`. `frameVec a` lists the two frame vectors; `frameVec_cross`, `frameVec_forward`
and `frameVec_reverse` rewrite the matrix forms as dot products such as
`frameVec s i ⬝ᵥ (gram s t *ᵥ frameVec t j)`, `frameVec_orthogonal` holds for every real `a`,
`frameVec_pos` holds for `-1/4 ≤ a ≤ 1/4`, and for `|a| ≤ 1/4` `load_eq_mixed` writes `load a` as
`startScale a / 12` times `gram a a *ᵥ mixedWeight θ a` with `θ = 4 startShift a / 5` in
`[0, 1]`.

Controls. `crossFrame_01_eq_gap` writes `crossFrame s t 0 1` as `t - s` times a quotient for all
real `s`, `t`; the quotient is `-1427/838860800` at `(1/2, 1/2)` (`cross01Quotient_corner`), and
`crossFrame (499/1000) (1/2) 0 1 < 0` (`crossFrame_01_neg`), so the sign conditions fail on the
doubled triangle `-1/2 ≤ s ≤ t ≤ 1/2`. For every real `a` and every field `k`,
`forwardDiff k a a`, `reverseDiff k a a` and the off-diagonal entries of `crossFrame a a` vanish;
hence no positive constant bounds `forwardDiff weight s t 0` below on `-1/4 ≤ s ≤ t ≤ 1/4`, and the
check `certifyAffine d 4 (-1, 2, 0) (-1, 2, 2)` of the undivided difference `forward0` with any
bound `m > 0` is `false` for every `d`. At `a = 1/4`, `startShift a > 0` and `load a` is not a
multiple of `gram a a *ᵥ weight a` (`weight_alone_fails`).
-/

namespace Max.SimplexBernsteinDiamond

open Matrix Max.SimplexBernstein Max.SimplexBernsteinDiamondData

set_option autoImplicit false

/-! ## Definitions -/

/-- `∑ p j a^j`, the value at `a` of the polynomial with coefficients `p` by increasing powers. -/
noncomputable def value (p : List ℚ) (a : ℝ) : ℝ := rowEval (Rat.castHom ℝ) p a

/-- The stated closed form `M(a)` of `∫_a^1 ∫_0^1 Y Fᵀ F dY dw` with
`F = [(1, 0), (0, 1), (-Y, w Y)]`, for every real `a`; Lean does not check the integral. -/
noncomputable def moment (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 - a) / 2, 0, -(1 - a) / 3; 0, (1 - a) / 2, (1 - a ^ 2) / 6;
    -(1 - a) / 3, (1 - a ^ 2) / 6, 1 / 3 - a / 4 - a ^ 3 / 12]

/-- The rational matrix `!![3, 0, 3; 0, 1, 0; 3, 0, 9/2]`, the inverse of `moment (-1)`
(`moment_mul_momentInverse`). -/
noncomputable def momentInverse : Matrix (Fin 3) (Fin 3) ℝ := !![3, 0, 3; 0, 1, 0; 3, 0, 9 / 2]

/-- `N_a = !![1, 0; -a, 0; 0, 1]`, for every real `a`. -/
noncomputable def jump (a : ℝ) : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; -a, 0; 0, 1]

/-- The matrix of the data polynomials `gram00`, `gram01`, `gram10`, `gram11` at `(s, t)`, for all
real `s` and `t` (`gram_eq`); in the derivation it is the cross Gram for `s ≤ t`. -/
noncomputable def gram (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![eval gram00 s t, eval gram01 s t; eval gram10 s t, eval gram11 s t]

/-- The cross Gram for any order of the parameters: `gram a b` for `a ≤ b`, else the transpose
of `gram b a`. -/
noncomputable def crossGram (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if a ≤ b then gram a b else (gram b a)ᵀ

/-- `u_a = (-41/60 + a^2/8, -1)`, for every real `a`. -/
noncomputable def frameU (a : ℝ) : Fin 2 → ℝ := ![-41 / 60 + a ^ 2 / 8, -1]

/-- `v_a = R(gram a a *ᵥ frameU a)` with `R(x, y) = (-y, x)`, for every real `a`. -/
noncomputable def frameV (a : ℝ) : Fin 2 → ℝ :=
  ![-(gram a a *ᵥ frameU a) 1, (gram a a *ᵥ frameU a) 0]

/-- The matrix with columns `frameU a` and `frameV a`, for every real `a`. -/
noncomputable def frame (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![frameU a 0, frameV a 0; frameU a 1, frameV a 1]

/-- `h_a = (4 + 10 a^2, -6 + 11 a^2)`, for every real `a`. -/
noncomputable def weight (a : ℝ) : Fin 2 → ℝ := ![4 + 10 * a ^ 2, -6 + 11 * a ^ 2]

/-- `h_a^- = h_a - (5/4, 0)`, for every real `a`. -/
noncomputable def weightMinus (a : ℝ) : Fin 2 → ℝ := weight a - ![5 / 4, 0]

/-- `weight a - (5 θ / 4, 0)`, which is `(1 - θ) weight a + θ weightMinus a` for all real `θ` and
`a` (`mixedWeight_eq`). -/
noncomputable def mixedWeight (θ a : ℝ) : Fin 2 → ℝ := weight a - ![5 * θ / 4, 0]

/-- `(frame s)ᵀ gram s t frame t`, for all real `s` and `t`. -/
noncomputable def crossFrame (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (frame s)ᵀ * gram s t * frame t

/-- `(frame t)ᵀ (gram t t k_t - (gram s t)ᵀ k_s)`, for every `k` and all real `s` and `t`. -/
noncomputable def forwardDiff (k : ℝ → Fin 2 → ℝ) (s t : ℝ) : Fin 2 → ℝ :=
  (frame t)ᵀ *ᵥ (gram t t *ᵥ k t - (gram s t)ᵀ *ᵥ k s)

/-- `(frame s)ᵀ (gram s s k_s - gram s t k_t)`, for every `k` and all real `s` and `t`. -/
noncomputable def reverseDiff (k : ℝ → Fin 2 → ℝ) (s t : ℝ) : Fin 2 → ℝ :=
  (frame s)ᵀ *ᵥ (gram s s *ᵥ k s - gram s t *ᵥ k t)

/-- The stated closed form `r(a) = ((1 - a^2)/6, 0, -(1 - a^2)/8)` of
`∫_a^1 ∫_0^1 Y Fᵀ (w Y, 0) dY dw`, for every real `a`; Lean does not check the integral. -/
noncomputable def readMoment (a : ℝ) : Fin 3 → ℝ := ![(1 - a ^ 2) / 6, 0, -(1 - a ^ 2) / 8]

/-- `f_a = N_aᵀ (r(a) - M(a) M(-1)⁻¹ r(-1))` from `jump`, `readMoment`, `moment` and
`momentInverse`, for every real `a` (`load_eq`). -/
noncomputable def load (a : ℝ) : Fin 2 → ℝ :=
  (jump a)ᵀ *ᵥ (readMoment a - moment a *ᵥ (momentInverse *ᵥ readMoment (-1)))

/-- `z_a = a^2 (81 a^4 + 77 a^2 + 178) / (6 (3 a^4 - a^2 + 2))`, for every real `a`; the
denominator is positive (`shiftDenominator_pos`). -/
noncomputable def startShift (a : ℝ) : ℝ :=
  a ^ 2 * (81 * a ^ 4 + 77 * a ^ 2 + 178) / (6 * (3 * a ^ 4 - a ^ 2 + 2))

/-- `24 (3 a^4 - a^2 + 2) / ((a^6 + 4 a^4 + 3 a^2 + 8) (6 - 11 a^2))`, which is `0` where
`6 - 11 a^2 = 0` since division by zero is zero. -/
noncomputable def startScale (a : ℝ) : ℝ :=
  24 * (3 * a ^ 4 - a ^ 2 + 2) / ((a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8) * (6 - 11 * a ^ 2))

/-! ## Reading the data -/

private theorem eval_eq {A B : List (List ℚ)} (h : zeroTable (sub A B) = true) (x z : ℝ) :
    eval A x z = eval B x z :=
  eval_eq_of_zeroTable h x z

private theorem eval_zero {A : List (List ℚ)} (h : zeroTable A = true) (x z : ℝ) :
    eval A x z = 0 :=
  evalWith_eq_zero_of_zeroTable _ A h x z

private theorem eval_liftS (p : List ℚ) (x z : ℝ) : eval (liftS p) x z = value p x :=
  evalWith_liftS _ p x z

private theorem eval_liftT (p : List ℚ) (x z : ℝ) : eval (liftT p) x z = value p z :=
  evalWith_liftT _ p x z

private theorem eval_mul (P Q : List (List ℚ)) (x z : ℝ) :
    eval (mul P Q) x z = eval P x z * eval Q x z :=
  evalWith_mul _ P Q x z

private theorem eval_sub (P Q : List (List ℚ)) (x z : ℝ) :
    eval (sub P Q) x z = eval P x z - eval Q x z :=
  evalWith_sub _ P Q x z

private theorem eval_add (P Q : List (List ℚ)) (x z : ℝ) :
    eval (add P Q) x z = eval P x z + eval Q x z :=
  evalWith_add _ P Q x z

private theorem eval_smul (c : ℚ) (P : List (List ℚ)) (x z : ℝ) :
    eval (smul c P) x z = c * eval P x z := by
  simp [eval, evalWith_smul]

private theorem eval_sumTables (l : List (List (List ℚ))) (x z : ℝ) :
    eval (sumTables l) x z = (l.map fun P => eval P x z).sum :=
  evalWith_sumTables _ l x z

private theorem eval_gramDiag (i j : ℕ) (a z : ℝ) :
    eval (gramDiag i j) a z = eval (gramAt i j) a a := by
  rw [gramDiag, eval_liftS, value, rowEval_diagonal]
  rfl

private theorem value_diagonal (P : List (List ℚ)) (a : ℝ) :
    value (diagonal P) a = eval P a a :=
  rowEval_diagonal _ P a

private theorem eval_gap (Q : List (List ℚ)) (s t : ℝ) :
    eval (mulAffine gap Q) s t = (t - s) * eval Q s t := by
  rw [eval_mulAffine]
  simp only [gap]
  push_cast
  ring

@[simp] private theorem gram_00 (s t : ℝ) : gram s t 0 0 = eval gram00 s t := rfl
@[simp] private theorem gram_01 (s t : ℝ) : gram s t 0 1 = eval gram01 s t := rfl
@[simp] private theorem gram_10 (s t : ℝ) : gram s t 1 0 = eval gram10 s t := rfl
@[simp] private theorem gram_11 (s t : ℝ) : gram s t 1 1 = eval gram11 s t := rfl

@[simp] private theorem frame_00 (a : ℝ) : frame a 0 0 = frameU a 0 := rfl
@[simp] private theorem frame_01 (a : ℝ) : frame a 0 1 = frameV a 0 := rfl
@[simp] private theorem frame_10 (a : ℝ) : frame a 1 0 = frameU a 1 := rfl
@[simp] private theorem frame_11 (a : ℝ) : frame a 1 1 = frameV a 1 := rfl

private theorem eval_gram01_diag (a : ℝ) : eval gram01 a a = eval gram10 a a := by
  have h := eval_eq gramDiag_symm a 0
  rw [eval_gramDiag, eval_gramDiag] at h
  exact h

theorem gram_diag_symm (a : ℝ) : gram a a 0 1 = gram a a 1 0 := eval_gram01_diag a

theorem gram_symm (a : ℝ) : (gram a a)ᵀ = gram a a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transpose_apply, eval_gram01_diag]

private theorem value_frameU0 (a : ℝ) : value frameU0 a = frameU a 0 := by
  simp [value, frameU0, frameU, rowEval]
  ring

private theorem value_frameU1 (a : ℝ) : value frameU1 a = frameU a 1 := by
  simp [value, frameU1, frameU, rowEval]

private theorem value_frameV0 (a : ℝ) : value frameV0 a = frameV a 0 := by
  have h := eval_zero frameV0_identity a 0
  simp only [eval_add, eval_mul, eval_liftS, eval_gramDiag, gramAt, value_frameU0,
    value_frameU1] at h
  simp only [frameV, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, gram_10,
    gram_11]
  linarith

private theorem value_frameV1 (a : ℝ) : value frameV1 a = frameV a 1 := by
  have h := eval_eq frameV1_identity a 0
  simp only [eval_add, eval_mul, eval_liftS, eval_gramDiag, gramAt, value_frameU0,
    value_frameU1] at h
  simp only [frameV, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, gram_00, gram_01]
  linarith

private theorem value_weight0 (a : ℝ) : value weight0 a = weight a 0 := by
  simp [value, weight0, weight, rowEval]
  ring

private theorem value_weight1 (a : ℝ) : value weight1 a = weight a 1 := by
  simp [value, weight1, weight, rowEval]
  ring

private theorem value_weightMinus0 (a : ℝ) : value weightMinus0 a = weightMinus a 0 := by
  simp [value, weightMinus0, weightMinus, weight, rowEval]
  ring

private theorem value_weightMinus1 (a : ℝ) : value weightMinus1 a = weightMinus a 1 := by
  simp [value, weightMinus1, weightMinus, weight, rowEval]
  ring

private theorem crossFrame_eq (i j : Fin 2) (s t : ℝ) :
    crossFrame s t i j = eval (crossExpr i j) s t := by
  fin_cases i <;> fin_cases j <;>
  simp [crossFrame, crossExpr, Matrix.mul_apply, Fin.sum_univ_two, eval_sumTables, eval_mul,
    eval_liftS, eval_liftT, frameAt, gramAt, value_frameU0, value_frameU1, value_frameV0,
    value_frameV1] <;> ring

private theorem forwardDiff_weight_eq (i : Fin 2) (s t : ℝ) :
    forwardDiff weight s t i = eval (forwardExpr weightAt i) s t := by
  fin_cases i <;>
  simp [forwardDiff, forwardExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    eval_sumTables, eval_mul, eval_sub, eval_liftS, eval_liftT, value_diagonal, frameAt, gramAt,
    weightAt, value_frameU0, value_frameU1, value_frameV0, value_frameV1, value_weight0,
    value_weight1]

private theorem forwardDiff_weightMinus_eq (i : Fin 2) (s t : ℝ) :
    forwardDiff weightMinus s t i = eval (forwardExpr weightMinusAt i) s t := by
  fin_cases i <;>
  simp [forwardDiff, forwardExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    eval_sumTables, eval_mul, eval_sub, eval_liftS, eval_liftT, value_diagonal, frameAt, gramAt,
    weightMinusAt, value_frameU0, value_frameU1, value_frameV0, value_frameV1,
    value_weightMinus0, value_weightMinus1]

private theorem reverseDiff_weight_eq (i : Fin 2) (s t : ℝ) :
    reverseDiff weight s t i = eval (reverseExpr weightAt i) s t := by
  fin_cases i <;>
  simp [reverseDiff, reverseExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    eval_sumTables, eval_mul, eval_sub, eval_liftS, eval_liftT, eval_gramDiag, frameAt, gramAt,
    weightAt, value_frameU0, value_frameU1, value_frameV0, value_frameV1, value_weight0,
    value_weight1]

private theorem reverseDiff_weightMinus_eq (i : Fin 2) (s t : ℝ) :
    reverseDiff weightMinus s t i = eval (reverseExpr weightMinusAt i) s t := by
  fin_cases i <;>
  simp [reverseDiff, reverseExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    eval_sumTables, eval_mul, eval_sub, eval_liftS, eval_liftT, eval_gramDiag, frameAt, gramAt,
    weightMinusAt, value_frameU0, value_frameU1, value_frameV0, value_frameV1,
    value_weightMinus0, value_weightMinus1]

private theorem start_weight_eq (i : Fin 2) (a z : ℝ) :
    ((frame a)ᵀ *ᵥ (gram a a *ᵥ weight a)) i = eval (startExpr weightAt i) a z := by
  fin_cases i <;>
  simp [startExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply, eval_sumTables,
    eval_mul, eval_liftS, eval_gramDiag, frameAt, gramAt, weightAt, value_frameU0,
    value_frameU1, value_frameV0, value_frameV1, value_weight0, value_weight1]

private theorem start_weightMinus_eq (i : Fin 2) (a z : ℝ) :
    ((frame a)ᵀ *ᵥ (gram a a *ᵥ weightMinus a)) i = eval (startExpr weightMinusAt i) a z := by
  fin_cases i <;>
  simp [startExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply, eval_sumTables,
    eval_mul, eval_liftS, eval_gramDiag, frameAt, gramAt, weightMinusAt, value_frameU0,
    value_frameU1, value_frameV0, value_frameV1, value_weightMinus0, value_weightMinus1]

private theorem frameU_gram_eq (a z : ℝ) :
    frameU a ⬝ᵥ (gram a a *ᵥ frameU a) = eval (frameGramExpr 0) a z := by
  simp [frameGramExpr, mulVec, dotProduct, Fin.sum_univ_two, eval_sumTables, eval_mul,
    eval_liftS, eval_gramDiag, frameAt, gramAt, value_frameU0, value_frameU1]
  ring

private theorem frameV_gram_eq (a z : ℝ) :
    frameV a ⬝ᵥ (gram a a *ᵥ frameV a) = eval (frameGramExpr 1) a z := by
  simp [frameGramExpr, mulVec, dotProduct, Fin.sum_univ_two, eval_sumTables, eval_mul,
    eval_liftS, eval_gramDiag, frameAt, gramAt, value_frameV0, value_frameV1]
  ring

/-! ## The Gram formula -/

theorem moment_mul_momentInverse : moment (-1) * momentInverse = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [moment, momentInverse, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private theorem eval_middle (k l : Fin 3) (s t : ℝ) :
    eval (middle k l) s t = (moment t - moment s * momentInverse * moment t) k l := by
  fin_cases k <;> fin_cases l <;>
  simp [middle, eval_sub, eval_sumTables, eval_smul, eval_mul, eval_liftS, eval_liftT, value,
    momentAt, momentInverseAt, momentTable, momentInverseTable, rowEval, moment,
    momentInverse] <;> ring

/-- `gram s t` is `N_sᵀ (M(t) - M(s) M(-1)⁻¹ M(t)) N_t`, for all real `s` and `t`. -/
theorem gram_eq (s t : ℝ) :
    gram s t = (jump s)ᵀ * (moment t - moment s * momentInverse * moment t) * jump t := by
  set X := moment t - moment s * momentInverse * moment t
  have h00 := eval_eq gram00_identity s t
  have h01 := eval_eq gram01_identity s t
  have h10 := eval_eq gram10_identity s t
  have h11 := eval_eq gram11_identity s t
  simp only [gramExpr00, gramExpr01, gramExpr10, gramExpr11, eval_sumTables, eval_sub, eval_smul,
    eval_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h00 h01 h10 h11
  have vs : eval varS s t = s := by simp [varS, eval, evalWith, rowEval]
  have vt : eval varT s t = t := by simp [varT, eval, evalWith, rowEval]
  have m00 : eval (middle 0 0) s t = X 0 0 := eval_middle 0 0 s t
  have m01 : eval (middle 0 1) s t = X 0 1 := eval_middle 0 1 s t
  have m02 : eval (middle 0 2) s t = X 0 2 := eval_middle 0 2 s t
  have m10 : eval (middle 1 0) s t = X 1 0 := eval_middle 1 0 s t
  have m11 : eval (middle 1 1) s t = X 1 1 := eval_middle 1 1 s t
  have m12 : eval (middle 1 2) s t = X 1 2 := eval_middle 1 2 s t
  have m20 : eval (middle 2 0) s t = X 2 0 := eval_middle 2 0 s t
  have m21 : eval (middle 2 1) s t = X 2 1 := eval_middle 2 1 s t
  have m22 : eval (middle 2 2) s t = X 2 2 := eval_middle 2 2 s t
  rw [vs, vt, m00, m01, m10, m11] at h00
  rw [vs, m02, m12] at h01
  rw [vt, m20, m21] at h10
  rw [m22] at h11
  have e00 : gram s t 0 0 = ((jump s)ᵀ * X * jump t) 0 0 := by
    rw [gram_00, h00]
    simp [jump, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply]
    ring
  have e01 : gram s t 0 1 = ((jump s)ᵀ * X * jump t) 0 1 := by
    rw [gram_01, h01]
    simp [jump, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply]
    ring
  have e10 : gram s t 1 0 = ((jump s)ᵀ * X * jump t) 1 0 := by
    rw [gram_10, h10]
    simp [jump, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply]
    ring
  have e11 : gram s t 1 1 = ((jump s)ᵀ * X * jump t) 1 1 := by
    rw [gram_11, h11]
    simp [jump, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply]
  ext i j
  fin_cases i <;> fin_cases j
  exacts [e00, e01, e10, e11]

/-! ## Frames -/

/-- `u_a` and `v_a` are orthogonal for `gram a a`, for every real `a`. -/
theorem frameU_gram_frameV (a : ℝ) : frameU a ⬝ᵥ (gram a a *ᵥ frameV a) = 0 := by
  have h := gram_diag_symm a
  simp only [frameV, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h ⊢
  rw [h]
  ring

/-- The frame diagonalizes `gram a a`, for every real `a`. -/
theorem frame_gram_frame (a : ℝ) :
    (frame a)ᵀ * gram a a * frame a =
      !![frameU a ⬝ᵥ (gram a a *ᵥ frameU a), 0; 0, frameV a ⬝ᵥ (gram a a *ᵥ frameV a)] := by
  have orth := frameU_gram_frameV a
  have h := gram_diag_symm a
  simp only [mulVec, dotProduct, Fin.sum_univ_two] at orth
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, Fin.zero_eta, Fin.isValue,
    Fin.mk_one, frame_00, frame_01, frame_10, frame_11, mulVec, dotProduct, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  · ring
  · linear_combination orth
  · linear_combination orth + (frameU a 1 * frameV a 0 - frameU a 0 * frameV a 1) * h
  · ring

theorem frameU_gram_frameU_ge {a : ℝ} (ha : -1 / 4 ≤ a) (ha' : a ≤ 1 / 4) :
    69389627 / 2684354560 ≤ frameU a ⬝ᵥ (gram a a *ᵥ frameU a) := by
  have h := le_eval_signed_of_bernstein frameUGram_fits (le_of_leastEntry frameUGram_least) ha
    le_rfl ha'
  rw [eval_eq frameUGram_identity, ← frameU_gram_eq] at h
  unfold frameUGramBound at h
  push_cast at h
  exact h

theorem frameV_gram_frameV_ge {a : ℝ} (ha : -1 / 4 ≤ a) (ha' : a ≤ 1 / 4) :
    11657804284135 / 72057594037927936 ≤ frameV a ⬝ᵥ (gram a a *ᵥ frameV a) := by
  have h := le_eval_signed_of_bernstein frameVGram_fits (le_of_leastEntry frameVGram_least) ha
    le_rfl ha'
  rw [eval_eq frameVGram_identity, ← frameV_gram_eq] at h
  unfold frameVGramBound at h
  push_cast at h
  exact h

/-! ## Cross entries on the signed triangle -/

theorem crossFrame_00_ge {s t : ℝ} (hs : -1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    47502981 / 2684354560 ≤ crossFrame s t 0 0 := by
  have h := le_eval_signed_of_bernstein cross00_fits (le_of_leastEntry cross00_least) hs hst ht
  have e : crossFrame s t 0 0 = eval (crossExpr 0 0) s t := crossFrame_eq 0 0 s t
  rw [eval_eq cross00_identity, ← e] at h
  unfold cross00Bound at h
  push_cast at h
  exact h

theorem crossFrame_11_ge {s t : ℝ} (hs : -1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    6692669761023 / 72057594037927936 ≤ crossFrame s t 1 1 := by
  have h := le_eval_signed_of_bernstein cross11_fits (le_of_leastEntry cross11_least) hs hst ht
  have e : crossFrame s t 1 1 = eval (crossExpr 1 1) s t := crossFrame_eq 1 1 s t
  rw [eval_eq cross11_identity, ← e] at h
  unfold cross11Bound at h
  push_cast at h
  exact h

theorem crossFrame_01_ge {s t : ℝ} (hs : -1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    9463113 / 274877906944 * (t - s) ≤ crossFrame s t 0 1 := by
  have h := le_eval_signed_of_bernstein cross01Quotient_fits
    (le_of_leastEntry cross01Quotient_least) hs hst ht
  have e : crossFrame s t 0 1 = eval (crossExpr 0 1) s t := crossFrame_eq 0 1 s t
  rw [e, ← eval_eq cross01_identity, ← eval_eq cross01_quotient, eval_gap]
  unfold cross01QuotientBound at h
  push_cast at h
  nlinarith

theorem crossFrame_10_ge {s t : ℝ} (hs : -1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    9463113 / 274877906944 * (t - s) ≤ crossFrame s t 1 0 := by
  have h := le_eval_signed_of_bernstein cross10Quotient_fits
    (le_of_leastEntry cross10Quotient_least) hs hst ht
  have e : crossFrame s t 1 0 = eval (crossExpr 1 0) s t := crossFrame_eq 1 0 s t
  rw [e, ← eval_eq cross10_identity, ← eval_eq cross10_quotient, eval_gap]
  unfold cross10QuotientBound at h
  push_cast at h
  nlinarith

/-- Every entry of `crossFrame s t` is nonnegative for `-1/4 ≤ s ≤ t ≤ 1/4`. -/
theorem crossFrame_nonneg {s t : ℝ} (hs : -1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4)
    (i j : Fin 2) : 0 ≤ crossFrame s t i j := by
  have gap : 0 ≤ t - s := by linarith
  fin_cases i <;> fin_cases j
  · exact le_trans (by norm_num) (crossFrame_00_ge hs hst ht)
  · exact le_trans (mul_nonneg (by norm_num) gap) (crossFrame_01_ge hs hst ht)
  · exact le_trans (mul_nonneg (by norm_num) gap) (crossFrame_10_ge hs hst ht)
  · exact le_trans (by norm_num) (crossFrame_11_ge hs hst ht)

/-! ## Comparison differences on the signed triangle -/

private theorem gap_bound {Q U : List (List ℚ)} {b : ℚ} {d : ℕ}
    (quotient : zeroTable (sub (mulAffine gap Q) U) = true) (fits : Fits d Q)
    (least : leastEntry (bernsteinAffine d 4 (-1, 2, 0) (-1, 2, 2) Q) = some b) {s t : ℝ}
    (hs : -1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) : (b : ℝ) * (t - s) ≤ eval U s t := by
  rw [← eval_eq quotient, eval_gap]
  have h := le_eval_signed_of_bernstein fits (le_of_leastEntry least) hs hst ht
  have : 0 ≤ t - s := by linarith
  nlinarith

theorem forwardDiff_weight_ge {s t : ℝ} (hs : -1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    1301317 / 100663296 * (t - s) ≤ forwardDiff weight s t 0 ∧
      8805422863 / 206158430208 * (t - s) ≤ forwardDiff weight s t 1 := by
  have h0 := gap_bound forward0_quotient forward0Quotient_fits forward0Quotient_least hs hst ht
  have h1 := gap_bound forward1_quotient forward1Quotient_fits forward1Quotient_least hs hst ht
  have e0 : forwardDiff weight s t 0 = eval (forwardExpr weightAt 0) s t :=
    forwardDiff_weight_eq 0 s t
  have e1 : forwardDiff weight s t 1 = eval (forwardExpr weightAt 1) s t :=
    forwardDiff_weight_eq 1 s t
  rw [eval_eq forward0_identity, ← e0] at h0
  rw [eval_eq forward1_identity, ← e1] at h1
  unfold forward0QuotientBound at h0
  unfold forward1QuotientBound at h1
  push_cast at h0 h1
  exact ⟨h0, h1⟩

theorem reverseDiff_weight_ge {s t : ℝ} (hs : -1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    1301317 / 100663296 * (t - s) ≤ reverseDiff weight s t 0 ∧
      8805422863 / 206158430208 * (t - s) ≤ reverseDiff weight s t 1 := by
  have h0 := gap_bound reverse0_quotient reverse0Quotient_fits reverse0Quotient_least hs hst ht
  have h1 := gap_bound reverse1_quotient reverse1Quotient_fits reverse1Quotient_least hs hst ht
  have e0 : reverseDiff weight s t 0 = eval (reverseExpr weightAt 0) s t :=
    reverseDiff_weight_eq 0 s t
  have e1 : reverseDiff weight s t 1 = eval (reverseExpr weightAt 1) s t :=
    reverseDiff_weight_eq 1 s t
  rw [eval_eq reverse0_identity, ← e0] at h0
  rw [eval_eq reverse1_identity, ← e1] at h1
  unfold reverse0QuotientBound at h0
  unfold reverse1QuotientBound at h1
  push_cast at h0 h1
  exact ⟨h0, h1⟩

theorem forwardDiff_weightMinus_ge {s t : ℝ} (hs : -1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    593183639 / 31708938240 * (t - s) ≤ forwardDiff weightMinus s t 0 ∧
      7429428823 / 206158430208 * (t - s) ≤ forwardDiff weightMinus s t 1 := by
  have h0 := gap_bound forwardMinus0_quotient forwardMinus0Quotient_fits
    forwardMinus0Quotient_least hs hst ht
  have h1 := gap_bound forwardMinus1_quotient forwardMinus1Quotient_fits
    forwardMinus1Quotient_least hs hst ht
  have e0 : forwardDiff weightMinus s t 0 = eval (forwardExpr weightMinusAt 0) s t :=
    forwardDiff_weightMinus_eq 0 s t
  have e1 : forwardDiff weightMinus s t 1 = eval (forwardExpr weightMinusAt 1) s t :=
    forwardDiff_weightMinus_eq 1 s t
  rw [eval_eq forwardMinus0_identity, ← e0] at h0
  rw [eval_eq forwardMinus1_identity, ← e1] at h1
  unfold forwardMinus0QuotientBound at h0
  unfold forwardMinus1QuotientBound at h1
  push_cast at h0 h1
  exact ⟨h0, h1⟩

theorem reverseDiff_weightMinus_ge {s t : ℝ} (hs : -1 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 4) :
    593183639 / 31708938240 * (t - s) ≤ reverseDiff weightMinus s t 0 ∧
      7429428823 / 206158430208 * (t - s) ≤ reverseDiff weightMinus s t 1 := by
  have h0 := gap_bound reverseMinus0_quotient reverseMinus0Quotient_fits
    reverseMinus0Quotient_least hs hst ht
  have h1 := gap_bound reverseMinus1_quotient reverseMinus1Quotient_fits
    reverseMinus1Quotient_least hs hst ht
  have e0 : reverseDiff weightMinus s t 0 = eval (reverseExpr weightMinusAt 0) s t :=
    reverseDiff_weightMinus_eq 0 s t
  have e1 : reverseDiff weightMinus s t 1 = eval (reverseExpr weightMinusAt 1) s t :=
    reverseDiff_weightMinus_eq 1 s t
  rw [eval_eq reverseMinus0_identity, ← e0] at h0
  rw [eval_eq reverseMinus1_identity, ← e1] at h1
  unfold reverseMinus0QuotientBound at h0
  unfold reverseMinus1QuotientBound at h1
  push_cast at h0 h1
  exact ⟨h0, h1⟩

theorem mixedWeight_eq (θ a : ℝ) :
    mixedWeight θ a = (1 - θ) • weight a + θ • weightMinus a := by
  funext i
  fin_cases i <;> simp [mixedWeight, weightMinus, weight] <;> ring

theorem mixedWeight_zero : mixedWeight 0 = weight := by
  funext a i
  fin_cases i <;> simp [mixedWeight, weight]

theorem mixedWeight_one : mixedWeight 1 = weightMinus := by
  funext a i
  fin_cases i <;> simp [mixedWeight, weightMinus, weight]

private theorem forwardDiff_mixed (θ s t : ℝ) (i : Fin 2) :
    forwardDiff (mixedWeight θ) s t i =
      (1 - θ) * forwardDiff weight s t i + θ * forwardDiff weightMinus s t i := by
  fin_cases i <;>
  simp [forwardDiff, mulVec, dotProduct, Fin.sum_univ_two, mixedWeight, weightMinus, weight,
    transpose_apply] <;> ring

private theorem reverseDiff_mixed (θ s t : ℝ) (i : Fin 2) :
    reverseDiff (mixedWeight θ) s t i =
      (1 - θ) * reverseDiff weight s t i + θ * reverseDiff weightMinus s t i := by
  fin_cases i <;>
  simp [reverseDiff, mulVec, dotProduct, Fin.sum_univ_two, mixedWeight, weightMinus, weight,
    transpose_apply] <;> ring

/-- The forward differences for `mixedWeight θ`, `0 ≤ θ ≤ 1`, are nonnegative on
`-1/4 ≤ s ≤ t ≤ 1/4`. -/
theorem forwardDiff_mixed_nonneg {θ s t : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hs : -1 / 4 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1 / 4) (i : Fin 2) : 0 ≤ forwardDiff (mixedWeight θ) s t i := by
  have gap : 0 ≤ t - s := by linarith
  obtain ⟨a0, a1⟩ := forwardDiff_weight_ge hs hst ht
  obtain ⟨b0, b1⟩ := forwardDiff_weightMinus_ge hs hst ht
  rw [forwardDiff_mixed]
  have one : 0 ≤ 1 - θ := by linarith
  fin_cases i
  · have p : 0 ≤ forwardDiff weight s t 0 := by nlinarith
    have q : 0 ≤ forwardDiff weightMinus s t 0 := by nlinarith
    exact add_nonneg (mul_nonneg one p) (mul_nonneg hθ q)
  · have p : 0 ≤ forwardDiff weight s t 1 := by nlinarith
    have q : 0 ≤ forwardDiff weightMinus s t 1 := by nlinarith
    exact add_nonneg (mul_nonneg one p) (mul_nonneg hθ q)

/-- The reverse differences for `mixedWeight θ`, `0 ≤ θ ≤ 1`, are nonnegative on
`-1/4 ≤ s ≤ t ≤ 1/4`. -/
theorem reverseDiff_mixed_nonneg {θ s t : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hs : -1 / 4 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1 / 4) (i : Fin 2) : 0 ≤ reverseDiff (mixedWeight θ) s t i := by
  have gap : 0 ≤ t - s := by linarith
  obtain ⟨a0, a1⟩ := reverseDiff_weight_ge hs hst ht
  obtain ⟨b0, b1⟩ := reverseDiff_weightMinus_ge hs hst ht
  rw [reverseDiff_mixed]
  have one : 0 ≤ 1 - θ := by linarith
  fin_cases i
  · have p : 0 ≤ reverseDiff weight s t 0 := by nlinarith
    have q : 0 ≤ reverseDiff weightMinus s t 0 := by nlinarith
    exact add_nonneg (mul_nonneg one p) (mul_nonneg hθ q)
  · have p : 0 ≤ reverseDiff weight s t 1 := by nlinarith
    have q : 0 ≤ reverseDiff weightMinus s t 1 := by nlinarith
    exact add_nonneg (mul_nonneg one p) (mul_nonneg hθ q)

/-! ## Steps between any two centers -/

theorem crossGram_of_le {a b : ℝ} (h : a ≤ b) : crossGram a b = gram a b := if_pos h

theorem crossGram_of_lt {a b : ℝ} (h : b < a) : crossGram a b = (gram b a)ᵀ :=
  if_neg (not_le.mpr h)

/-- `crossGram b a` is the transpose of `crossGram a b`, for all real `a` and `b`. -/
theorem crossGram_swap (a b : ℝ) : crossGram b a = (crossGram a b)ᵀ := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [crossGram_of_lt h, crossGram_of_le h.le]
  · rw [crossGram_of_le le_rfl, gram_symm]
  · rw [crossGram_of_le h.le, crossGram_of_lt h, transpose_transpose]

/-- The step from center `a` to center `b` has nonnegative entries in the frames, for `a` and `b`
in `[-1/4, 1/4]`. -/
theorem step_nonneg {a b : ℝ} (ha : -1 / 4 ≤ a) (ha' : a ≤ 1 / 4) (hb : -1 / 4 ≤ b)
    (hb' : b ≤ 1 / 4) (i j : Fin 2) : 0 ≤ ((frame b)ᵀ * crossGram b a * frame a) i j := by
  by_cases h : b ≤ a
  · rw [crossGram_of_le h]
    exact crossFrame_nonneg hb h ha' i j
  · rw [crossGram_of_lt (not_le.mp h)]
    have e : (frame b)ᵀ * (gram a b)ᵀ * frame a = (crossFrame a b)ᵀ := by
      simp [crossFrame, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, transpose_apply]
    exact crossFrame_nonneg ha (not_le.mp h).le hb' j i

/-- The forward inequality of the step from center `a` to center `b` for `mixedWeight θ`, for
`0 ≤ θ ≤ 1` and `a`, `b` in `[-1/4, 1/4]`. -/
theorem step_forward {θ a b : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : -1 / 4 ≤ a) (ha' : a ≤ 1 / 4)
    (hb : -1 / 4 ≤ b) (hb' : b ≤ 1 / 4) (i : Fin 2) :
    0 ≤ ((frame b)ᵀ *ᵥ (gram b b *ᵥ mixedWeight θ b -
      crossGram b a *ᵥ mixedWeight θ a)) i := by
  by_cases h : b ≤ a
  · rw [crossGram_of_le h]
    exact reverseDiff_mixed_nonneg hθ hθ' hb h ha' i
  · rw [crossGram_of_lt (not_le.mp h)]
    exact forwardDiff_mixed_nonneg hθ hθ' ha (not_le.mp h).le hb' i

/-- The backward inequality of the step from center `a` to center `b` for `mixedWeight θ`, for
`0 ≤ θ ≤ 1` and `a`, `b` in `[-1/4, 1/4]`. -/
theorem step_backward {θ a b : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : -1 / 4 ≤ a) (ha' : a ≤ 1 / 4)
    (hb : -1 / 4 ≤ b) (hb' : b ≤ 1 / 4) (i : Fin 2) :
    0 ≤ ((frame a)ᵀ *ᵥ (gram a a *ᵥ mixedWeight θ a -
      crossGram a b *ᵥ mixedWeight θ b)) i := by
  by_cases h : a ≤ b
  · rw [crossGram_of_le h]
    exact reverseDiff_mixed_nonneg hθ hθ' ha h hb' i
  · rw [crossGram_of_lt (not_le.mp h)]
    exact forwardDiff_mixed_nonneg hθ hθ' hb (not_le.mp h).le ha' i

/-! ## The start -/

theorem gram_zero : gram 0 0 = !![1 / 4, -1 / 6; -1 / 6, 5 / 36] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [gram, eval, evalWith, rowEval, gram00, gram01, gram10, gram11]

theorem start_weight : (frame 0)ᵀ *ᵥ (gram 0 0 *ᵥ weight 0) = ![2 / 15, 9 / 160] := by
  have e0 : ((frame 0)ᵀ *ᵥ (gram 0 0 *ᵥ weight 0)) 0 = eval (startExpr weightAt 0) 0 0 :=
    start_weight_eq 0 0 0
  have e1 : ((frame 0)ᵀ *ᵥ (gram 0 0 *ᵥ weight 0)) 1 = eval (startExpr weightAt 1) 0 0 :=
    start_weight_eq 1 0 0
  rw [← eval_eq start0_identity, eval_liftS] at e0
  rw [← eval_eq start1_identity, eval_liftS] at e1
  simp only [value, start0, start1, rowEval] at e0 e1
  funext i
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, e0]; norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, e1]; norm_num

theorem start_weightMinus :
    (frame 0)ᵀ *ᵥ (gram 0 0 *ᵥ weightMinus 0) = ![133 / 960, 137 / 2880] := by
  have e0 : ((frame 0)ᵀ *ᵥ (gram 0 0 *ᵥ weightMinus 0)) 0 =
      eval (startExpr weightMinusAt 0) 0 0 := start_weightMinus_eq 0 0 0
  have e1 : ((frame 0)ᵀ *ᵥ (gram 0 0 *ᵥ weightMinus 0)) 1 =
      eval (startExpr weightMinusAt 1) 0 0 := start_weightMinus_eq 1 0 0
  rw [← eval_eq startMinus0_identity, eval_liftS] at e0
  rw [← eval_eq startMinus1_identity, eval_liftS] at e1
  simp only [value, startMinus0, startMinus1, rowEval] at e0 e1
  funext i
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, e0]; norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, e1]; norm_num

theorem start_weight_ge {a : ℝ} (ha : -1 / 4 ≤ a) (ha' : a ≤ 1 / 4) :
    51988613 / 402653184 ≤ ((frame a)ᵀ *ᵥ (gram a a *ᵥ weight a)) 0 ∧
      42391861625 / 824633720832 ≤ ((frame a)ᵀ *ᵥ (gram a a *ᵥ weight a)) 1 := by
  have h0 := le_eval_signed_of_bernstein start0_fits (le_of_leastEntry start0_least) ha le_rfl ha'
  have h1 := le_eval_signed_of_bernstein start1_fits (le_of_leastEntry start1_least) ha le_rfl ha'
  have e0 : ((frame a)ᵀ *ᵥ (gram a a *ᵥ weight a)) 0 = eval (startExpr weightAt 0) a a :=
    start_weight_eq 0 a a
  have e1 : ((frame a)ᵀ *ᵥ (gram a a *ᵥ weight a)) 1 = eval (startExpr weightAt 1) a a :=
    start_weight_eq 1 a a
  rw [eval_eq start0_identity, ← e0] at h0
  rw [eval_eq start1_identity, ← e1] at h1
  unfold start0Bound at h0
  unfold start1Bound at h1
  push_cast at h0 h1
  exact ⟨h0, h1⟩

theorem start_weightMinus_ge {a : ℝ} (ha : -1 / 4 ≤ a) (ha' : a ≤ 1 / 4) :
    52491773 / 402653184 ≤ ((frame a)ᵀ *ᵥ (gram a a *ᵥ weightMinus a)) 0 ∧
      35940469625 / 824633720832 ≤ ((frame a)ᵀ *ᵥ (gram a a *ᵥ weightMinus a)) 1 := by
  have h0 := le_eval_signed_of_bernstein startMinus0_fits (le_of_leastEntry startMinus0_least) ha
    le_rfl ha'
  have h1 := le_eval_signed_of_bernstein startMinus1_fits (le_of_leastEntry startMinus1_least) ha
    le_rfl ha'
  have e0 : ((frame a)ᵀ *ᵥ (gram a a *ᵥ weightMinus a)) 0 =
      eval (startExpr weightMinusAt 0) a a := start_weightMinus_eq 0 a a
  have e1 : ((frame a)ᵀ *ᵥ (gram a a *ᵥ weightMinus a)) 1 =
      eval (startExpr weightMinusAt 1) a a := start_weightMinus_eq 1 a a
  rw [eval_eq startMinus0_identity, ← e0] at h0
  rw [eval_eq startMinus1_identity, ← e1] at h1
  unfold startMinus0Bound at h0
  unfold startMinus1Bound at h1
  push_cast at h0 h1
  exact ⟨h0, h1⟩

/-! ## The read at every start -/

theorem load_eq (a : ℝ) : load a = ![(1 - a ^ 2) / 6, -(1 - a ^ 2) / 8] := by
  funext i
  fin_cases i <;>
  simp [load, jump, readMoment, moment, momentInverse, mulVec, dotProduct, Fin.sum_univ_three,
    transpose_apply]

theorem gram_zero_weight : gram 0 0 *ᵥ weight 0 = (12 : ℝ) • load 0 := by
  rw [gram_zero, load_eq]
  funext i
  fin_cases i <;> simp [weight, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- `d_a • 12 f_a = G_a (4 (1 - a^2) (9 a^2 + 8), -24 (3 a^4 - a^2 + 2))`, for every real `a`. -/
theorem load_identity (a : ℝ) :
    (a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8) • ((12 : ℝ) • load a) =
      gram a a *ᵥ ![4 * (1 - a ^ 2) * (9 * a ^ 2 + 8), -24 * (3 * a ^ 4 - a ^ 2 + 2)] := by
  have h0 := eval_zero load0_identity a 0
  have h1 := eval_zero load1_identity a 0
  simp only [loadDefect, eval_sub, eval_smul, eval_mul, eval_liftS, eval_sumTables, eval_gramDiag,
    gramAt, loadAt, loadTarget, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0 h1
  simp only [value, loadScale, load0, load1, rowEval, eq_ratCast] at h0 h1
  push_cast at h0 h1
  rw [load_eq]
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination h0
  · linear_combination h1

theorem loadScale_pos (a : ℝ) : 0 < a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8 := by positivity

theorem shiftDenominator_pos (a : ℝ) : 0 < 3 * a ^ 4 - a ^ 2 + 2 := by
  nlinarith [sq_nonneg (a ^ 2 - 1 / 6)]

theorem startShift_nonneg (a : ℝ) : 0 ≤ startShift a := by
  have den : 0 < 3 * a ^ 4 - a ^ 2 + 2 := by nlinarith [sq_nonneg (a ^ 2 - 1 / 6)]
  unfold startShift
  positivity

theorem startShift_le {a : ℝ} (ha : |a| ≤ 1 / 4) : startShift a ≤ 5 / 4 := by
  have den : 0 < 3 * a ^ 4 - a ^ 2 + 2 := by nlinarith [sq_nonneg (a ^ 2 - 1 / 6)]
  obtain ⟨lo, hi⟩ := abs_le.mp ha
  have a2 : a ^ 2 ≤ 1 / 16 := by nlinarith
  have a2' : 0 ≤ a ^ 2 := sq_nonneg a
  have a4 : a ^ 4 ≤ 1 / 256 := by nlinarith
  have a6 : a ^ 6 ≤ 1 / 4096 := by nlinarith
  unfold startShift
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem startScale_pos {a : ℝ} (ha : |a| ≤ 1 / 4) : 0 < startScale a := by
  have num : 0 < 3 * a ^ 4 - a ^ 2 + 2 := by nlinarith [sq_nonneg (a ^ 2 - 1 / 6)]
  obtain ⟨lo, hi⟩ := abs_le.mp ha
  have a2 : a ^ 2 ≤ 1 / 16 := by nlinarith
  have gap : 0 < 6 - 11 * a ^ 2 := by linarith
  unfold startScale
  positivity

/-- For `|a| ≤ 1/4`, `12 • load a` is `startScale a` times
`gram a a *ᵥ (weight a - (startShift a, 0))`. -/
theorem load_eq_shift {a : ℝ} (ha : |a| ≤ 1 / 4) :
    (12 : ℝ) • load a = startScale a • (gram a a *ᵥ (weight a - ![startShift a, 0])) := by
  have num : 0 < 3 * a ^ 4 - a ^ 2 + 2 := by nlinarith [sq_nonneg (a ^ 2 - 1 / 6)]
  obtain ⟨lo, hi⟩ := abs_le.mp ha
  have a2 : a ^ 2 ≤ 1 / 16 := by nlinarith
  have gap : 0 < 6 - 11 * a ^ 2 := by linarith
  have scale : 0 < a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8 := by positivity
  have hn : 3 * a ^ 4 - a ^ 2 + 2 ≠ 0 := num.ne'
  have hg : 6 - 11 * a ^ 2 ≠ 0 := gap.ne'
  obtain ⟨c, hc⟩ : ∃ c, c = 24 * (3 * a ^ 4 - a ^ 2 + 2) / (6 - 11 * a ^ 2) := ⟨_, rfl⟩
  have w0 : 4 * (1 - a ^ 2) * (9 * a ^ 2 + 8) = c * (4 + 10 * a ^ 2 - startShift a) := by
    have h6 : 6 * (3 * a ^ 4 - a ^ 2 + 2) ≠ 0 := by positivity
    have z : startShift a * (6 * (3 * a ^ 4 - a ^ 2 + 2)) =
        a ^ 2 * (81 * a ^ 4 + 77 * a ^ 2 + 178) := by
      rw [startShift, div_mul_cancel₀ _ h6]
    rw [hc, eq_comm, div_mul_eq_mul_div, div_eq_iff hg]
    linear_combination (-4 : ℝ) * z
  have w1 : -24 * (3 * a ^ 4 - a ^ 2 + 2) = c * (-6 + 11 * a ^ 2) := by
    rw [hc, div_mul_eq_mul_div, eq_div_iff hg]
    ring
  have w : ![4 * (1 - a ^ 2) * (9 * a ^ 2 + 8), -24 * (3 * a ^ 4 - a ^ 2 + 2)] =
      c • (weight a - ![startShift a, 0]) := by
    funext i
    fin_cases i
    · simp [weight, w0]
    · simp [weight, w1]
  have id := load_identity a
  rw [w, mulVec_smul, smul_smul] at id
  have key : (12 : ℝ) • load a =
      (a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8)⁻¹ • (c • (gram a a *ᵥ (weight a - ![startShift a, 0])))
      := by
    rw [← id, smul_smul, inv_mul_cancel_left₀ scale.ne']
  rw [key, smul_smul]
  congr 1
  rw [hc, startScale]
  field_simp

/-- `h_a - (z, 0)` is the combination of `h_a` and `h_a^-` with weight `4 z / 5` on `h_a^-`, for
all real `a` and `z`. -/
theorem weight_sub_shift (a z : ℝ) :
    weight a - ![z, 0] = (1 - 4 * z / 5) • weight a + (4 * z / 5) • weightMinus a := by
  funext i
  fin_cases i <;> simp [weight, weightMinus] <;> ring

/-! ## Frame vectors -/

/-- `![frameU a, frameV a]`: `frameVec a 0 = frameU a` and `frameVec a 1 = frameV a`, for every
real `a`. -/
noncomputable def frameVec (a : ℝ) : Fin 2 → Fin 2 → ℝ := ![frameU a, frameV a]

theorem frameVec_cross (s t : ℝ) (i j : Fin 2) :
    frameVec s i ⬝ᵥ (gram s t *ᵥ frameVec t j) = crossFrame s t i j := by
  fin_cases i <;> fin_cases j <;>
  simp [frameVec, crossFrame, frame, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two,
    transpose_apply] <;> ring

theorem frameVec_forward (k : ℝ → Fin 2 → ℝ) (s t : ℝ) (i : Fin 2) :
    frameVec t i ⬝ᵥ (gram t t *ᵥ k t - (gram s t)ᵀ *ᵥ k s) = forwardDiff k s t i := by
  fin_cases i <;> simp [frameVec, forwardDiff, frame, mulVec, dotProduct, Fin.sum_univ_two,
    transpose_apply]

theorem frameVec_reverse (k : ℝ → Fin 2 → ℝ) (s t : ℝ) (i : Fin 2) :
    frameVec s i ⬝ᵥ (gram s s *ᵥ k s - gram s t *ᵥ k t) = reverseDiff k s t i := by
  fin_cases i <;> simp [frameVec, reverseDiff, frame, mulVec, dotProduct, Fin.sum_univ_two,
    transpose_apply]

theorem frameVec_orthogonal (a : ℝ) : frameVec a 0 ⬝ᵥ (gram a a *ᵥ frameVec a 1) = 0 :=
  frameU_gram_frameV a

theorem frameVec_pos {a : ℝ} (ha : -1 / 4 ≤ a) (ha' : a ≤ 1 / 4) (i : Fin 2) :
    0 < frameVec a i ⬝ᵥ (gram a a *ᵥ frameVec a i) := by
  fin_cases i
  · exact lt_of_lt_of_le (by norm_num) (frameU_gram_frameU_ge ha ha')
  · exact lt_of_lt_of_le (by norm_num) (frameV_gram_frameV_ge ha ha')

/-- For `|a| ≤ 1/4` the load is `startScale a / 12` times `gram a a *ᵥ mixedWeight θ a` with
`θ = 4 startShift a / 5`, and `0 ≤ θ ≤ 1`. -/
theorem load_eq_mixed {a : ℝ} (ha : |a| ≤ 1 / 4) :
    load a = (startScale a / 12) • (gram a a *ᵥ mixedWeight (4 * startShift a / 5) a) ∧
      0 ≤ 4 * startShift a / 5 ∧ 4 * startShift a / 5 ≤ 1 := by
  have shift : mixedWeight (4 * startShift a / 5) a = weight a - ![startShift a, 0] := by
    funext i
    fin_cases i
    · simp only [mixedWeight]
      simp
      ring
    · simp [mixedWeight]
  have h := load_eq_shift ha
  refine ⟨?_, by linarith [startShift_nonneg a], by linarith [startShift_le ha]⟩
  rw [shift, div_eq_mul_inv, mul_comm, ← smul_smul, ← h, smul_smul]
  norm_num

/-! ## Controls -/

/-- The off-diagonal cross entry `(0, 1)` is `t - s` times the quotient of the data, for all real
`s` and `t`. -/
theorem crossFrame_01_eq_gap (s t : ℝ) :
    crossFrame s t 0 1 = (t - s) * eval cross01Quotient s t := by
  have e : crossFrame s t 0 1 = eval (crossExpr 0 1) s t := crossFrame_eq 0 1 s t
  rw [e, ← eval_eq cross01_identity, ← eval_eq cross01_quotient, eval_gap]

/-- At the corner `(1/2, 1/2)` of the doubled triangle the quotient is negative. -/
theorem cross01Quotient_corner : eval cross01Quotient (1 / 2) (1 / 2) = -1427 / 838860800 := by
  have h : evalRat cross01Quotient (1 / 2) (1 / 2) = -1427 / 838860800 := by decide +kernel
  have := eval_ratCast cross01Quotient (1 / 2) (1 / 2)
  rw [h] at this
  push_cast at this
  exact this

/-- The sign condition on the cross entry `(0, 1)` fails at `s = 499/1000 < t = 1/2`, inside the
doubled triangle `-1/2 ≤ s ≤ t ≤ 1/2`. -/
theorem crossFrame_01_neg : crossFrame (499 / 1000) (1 / 2) 0 1 < 0 := by
  have e : crossFrame (499 / 1000) (1 / 2) 0 1 = eval (crossExpr 0 1) (499 / 1000) (1 / 2) :=
    crossFrame_eq 0 1 _ _
  have h : evalRat cross01 (499 / 1000) (1 / 2) < 0 := by decide +kernel
  have c := eval_ratCast cross01 (499 / 1000) (1 / 2)
  push_cast at c
  rw [e, ← eval_eq cross01_identity, c]
  exact_mod_cast h

/-- The forward differences vanish at `s = t`, for every field `k` and every real `a`. -/
theorem forwardDiff_diag (k : ℝ → Fin 2 → ℝ) (a : ℝ) : forwardDiff k a a = 0 := by
  simp [forwardDiff, gram_symm]

/-- The reverse differences vanish at `s = t`, for every field `k` and every real `a`. -/
theorem reverseDiff_diag (k : ℝ → Fin 2 → ℝ) (a : ℝ) : reverseDiff k a a = 0 := by
  simp [reverseDiff]

/-- The off-diagonal cross entries vanish at `s = t`, for every real `a`. -/
theorem crossFrame_offDiag_diag (a : ℝ) : crossFrame a a 0 1 = 0 ∧ crossFrame a a 1 0 = 0 := by
  have h := frame_gram_frame a
  unfold crossFrame
  exact ⟨by simpa using congrFun (congrFun h 0) 1, by simpa using congrFun (congrFun h 1) 0⟩

/-- No positive constant bounds the forward difference `0` below on the signed triangle. -/
theorem forwardDiff_no_positive_bound :
    ¬ ∃ m : ℝ, 0 < m ∧
      ∀ s t : ℝ, -1 / 4 ≤ s → s ≤ t → t ≤ 1 / 4 → m ≤ forwardDiff weight s t 0 := by
  rintro ⟨m, hm, h⟩
  have := h 0 0 (by norm_num) le_rfl (by norm_num)
  rw [forwardDiff_diag] at this
  simp at this
  linarith

/-- For every degree `d` and every `m > 0`, the check of the undivided forward difference `0` with
the bound `m` on the signed triangle is `false`. -/
theorem forward0_certifyAffine_false (d : ℕ) {m : ℚ} (hm : 0 < m) :
    certifyAffine d 4 (-1, 2, 0) (-1, 2, 2) forward0 m = false := by
  by_contra h
  have bound := le_eval_signed (Bool.eq_true_of_not_eq_false h) (s := 0) (t := 0) (by norm_num)
    le_rfl (by norm_num)
  have e : forwardDiff weight 0 0 0 = eval (forwardExpr weightAt 0) 0 0 :=
    forwardDiff_weight_eq 0 0 0
  rw [eval_eq forward0_identity, ← e, forwardDiff_diag] at bound
  have : (0 : ℝ) < m := by exact_mod_cast hm
  simp at bound
  linarith

/-- At `a = 1/4` the shift is positive, and the load is not a multiple of
`gram a a *ᵥ weight a`. -/
theorem weight_alone_fails :
    0 < startShift (1 / 4) ∧
      ¬ ∃ c : ℝ, load (1 / 4) = c • (gram (1 / 4) (1 / 4) *ᵥ weight (1 / 4)) := by
  refine ⟨by norm_num [startShift], ?_⟩
  rintro ⟨c, hc⟩
  have g : ∀ P : List (List ℚ), eval P (1 / 4) (1 / 4) = (evalRat P (1 / 4) (1 / 4) : ℝ) := by
    intro P
    have := eval_ratCast P (1 / 4) (1 / 4)
    push_cast at this
    exact this
  have g00 : evalRat gram00 (1 / 4) (1 / 4) = 7935 / 32768 := by decide +kernel
  have g01 : evalRat gram01 (1 / 4) (1 / 4) = -10655 / 65536 := by decide +kernel
  have g10 : evalRat gram10 (1 / 4) (1 / 4) = -10655 / 65536 := by decide +kernel
  have g11 : evalRat gram11 (1 / 4) (1 / 4) = 17695 / 131072 := by decide +kernel
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  simp only [load_eq, mulVec, dotProduct, Fin.sum_univ_two, weight, gram_00, gram_01, gram_10,
    gram_11, g, g00, g01, g10, g11, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e0 e1
  push_cast at e0 e1
  nlinarith [e0, e1]

end Max.SimplexBernsteinDiamond

/-- info: 'Max.SimplexBernsteinDiamond.moment_mul_momentInverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.moment_mul_momentInverse

/-- info: 'Max.SimplexBernsteinDiamond.gram_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.gram_eq

/-- info: 'Max.SimplexBernsteinDiamond.gram_symm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.gram_symm

/-- info: 'Max.SimplexBernsteinDiamond.frameU_gram_frameV' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.frameU_gram_frameV

/-- info: 'Max.SimplexBernsteinDiamond.frame_gram_frame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.frame_gram_frame

/-- info: 'Max.SimplexBernsteinDiamond.frameU_gram_frameU_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.frameU_gram_frameU_ge

/-- info: 'Max.SimplexBernsteinDiamond.frameV_gram_frameV_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.frameV_gram_frameV_ge

/-- info: 'Max.SimplexBernsteinDiamond.crossFrame_00_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.crossFrame_00_ge

/-- info: 'Max.SimplexBernsteinDiamond.crossFrame_11_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.crossFrame_11_ge

/-- info: 'Max.SimplexBernsteinDiamond.crossFrame_01_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.crossFrame_01_ge

/-- info: 'Max.SimplexBernsteinDiamond.crossFrame_10_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.crossFrame_10_ge

/-- info: 'Max.SimplexBernsteinDiamond.crossFrame_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.crossFrame_nonneg

/-- info: 'Max.SimplexBernsteinDiamond.forwardDiff_weight_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.forwardDiff_weight_ge

/-- info: 'Max.SimplexBernsteinDiamond.reverseDiff_weight_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.reverseDiff_weight_ge

/-- info: 'Max.SimplexBernsteinDiamond.forwardDiff_weightMinus_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.forwardDiff_weightMinus_ge

/-- info: 'Max.SimplexBernsteinDiamond.reverseDiff_weightMinus_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.reverseDiff_weightMinus_ge

/-- info: 'Max.SimplexBernsteinDiamond.forwardDiff_mixed_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.forwardDiff_mixed_nonneg

/-- info: 'Max.SimplexBernsteinDiamond.reverseDiff_mixed_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.reverseDiff_mixed_nonneg

/-- info: 'Max.SimplexBernsteinDiamond.crossGram_swap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.crossGram_swap

/-- info: 'Max.SimplexBernsteinDiamond.step_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.step_nonneg

/-- info: 'Max.SimplexBernsteinDiamond.step_forward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.step_forward

/-- info: 'Max.SimplexBernsteinDiamond.step_backward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.step_backward

/-- info: 'Max.SimplexBernsteinDiamond.start_weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.start_weight

/-- info: 'Max.SimplexBernsteinDiamond.start_weightMinus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.start_weightMinus

/-- info: 'Max.SimplexBernsteinDiamond.start_weight_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.start_weight_ge

/-- info: 'Max.SimplexBernsteinDiamond.start_weightMinus_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.start_weightMinus_ge

/-- info: 'Max.SimplexBernsteinDiamond.gram_zero_weight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.gram_zero_weight

/-- info: 'Max.SimplexBernsteinDiamond.load_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.load_identity

/-- info: 'Max.SimplexBernsteinDiamond.startShift_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.startShift_le

/-- info: 'Max.SimplexBernsteinDiamond.startScale_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.startScale_pos

/-- info: 'Max.SimplexBernsteinDiamond.load_eq_shift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.load_eq_shift

/-- info: 'Max.SimplexBernsteinDiamond.load_eq_mixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.load_eq_mixed

/-- info: 'Max.SimplexBernsteinDiamond.frameVec_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.frameVec_pos

/-- info: 'Max.SimplexBernsteinDiamond.weight_sub_shift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.weight_sub_shift

/-- info: 'Max.SimplexBernsteinDiamond.crossFrame_01_eq_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.crossFrame_01_eq_gap

/-- info: 'Max.SimplexBernsteinDiamond.cross01Quotient_corner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.cross01Quotient_corner

/-- info: 'Max.SimplexBernsteinDiamond.crossFrame_01_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.crossFrame_01_neg

/-- info: 'Max.SimplexBernsteinDiamond.forwardDiff_diag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.forwardDiff_diag

/-- info: 'Max.SimplexBernsteinDiamond.reverseDiff_diag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.reverseDiff_diag

/-- info: 'Max.SimplexBernsteinDiamond.crossFrame_offDiag_diag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.crossFrame_offDiag_diag

/-- info: 'Max.SimplexBernsteinDiamond.forwardDiff_no_positive_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.forwardDiff_no_positive_bound

/-- info: 'Max.SimplexBernsteinDiamond.forward0_certifyAffine_false' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.forward0_certifyAffine_false

/-- info: 'Max.SimplexBernsteinDiamond.weight_alone_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamond.weight_alone_fails
