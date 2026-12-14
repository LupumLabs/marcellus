import Max.Remeshing.SimplexBernsteinDiamond
import Max.Remeshing.SimplexBernsteinDiamondWideBounds

/-!
# Order inequalities for the diamond frames on the wider interval

The cross Gram `gram s t`, its two-sided form `crossGram`, the load `load a` and the identity
`load_identity` are those of `Max.SimplexBernsteinDiamond`. The other functions are stated by
formulas: the frame vectors `wideU a = (-139/200 + a^2/8, -1)` and
`wideV a = R(gram a a *ᵥ wideU a)` with `R(x, y) = (-y, x)`, the frame `wideFrame a` with columns
`wideU a` and `wideV a`, the fields `fieldH a = (1, -7271/500 + 10141/1000 a^2)` and
`fieldHp a = (1 - 1671/1000 a^2 + 4123/1000 a^4, -749/500 + 1789/500 a^2 - 1037/125 a^4 +
7269/1000 a^6)`, the direction `qDir a = ((1 - a^2) (9 a^2 + 8), -6 (3 a^4 - a^2 + 2))`, the
brackets `detHq a = det[fieldH a, qDir a]` and `detqHp a = det[qDir a, fieldHp a]`, and
`fieldDet a = det[fieldH a, fieldHp a]`. Each sign statement below reads a bound of
`Max.SimplexBernsteinDiamondWideBounds` through the identities of
`Max.SimplexBernsteinDiamondWideIdentities` and `Max.SimplexBernsteinDiamondWideComparisons`. Lean
checks those identities, not the integrals behind the moment data.

For every real `a`, `wideU_gram_wideV` gives orthogonality. For `-1/2 ≤ a ≤ 1/2`,
`wideU_gram_wideU_ge` and `wideV_gram_wideV_ge` bound the diagonal forms below by positive
constants, the start forms `(wideFrame a)ᵀ (gram a a k a)` for `k = fieldH` and `k = fieldHp` are at
least positive constants (`start_fieldH_ge`, `start_fieldHp_ge`), and `detHq a` and
`detqHp a` are at least positive constants (`detHq_ge`, `detqHp_ge`). For
`-1/2 ≤ s ≤ t ≤ 1/2`, every entry of `wideCross s t = (wideFrame s)ᵀ gram s t wideFrame t` is
nonnegative (`wideCross_nonneg`), and the forward and reverse differences `wideForward k s t` and
`wideReverse k s t` are nonnegative for `k = fieldH` and `k = fieldHp`. `wideVec a` lists the two
frame vectors, and `wideVec_cross`, `wideVec_forward` and `wideVec_reverse` rewrite the matrix
forms as dot products.

The start. For every real `a`, `bracket_combination` gives
`detqHp a • fieldH a + detHq a • fieldHp a = fieldDet a • qDir a`, and `gram_qDir` gives
`gram a a *ᵥ qDir a = 3 d_a • load a` with `d_a = a^6 + 4 a^4 + 3 a^2 + 8`. For
`-1/2 ≤ a ≤ 1/2`, `fieldDet a ≠ 0` (`fieldDet_ne`), `startTheta a = detHq a / (detHq a +
detqHp a)` lies strictly between `0` and `1`, and `load_eq_wideMixed` writes `load a` as
`wideScale a` times `gram a a *ᵥ ((1 - startTheta a) • fieldH a + startTheta a • fieldHp a)`.

Controls. In the frame of `Max.SimplexBernsteinDiamond`, `crossFrame (499/1000) (1/2) 0 1 < 0`
(`crossFrame_01_neg`); in the frame here `0 < wideCross (499/1000) (1/2) 0 1`
(`wideCross_01_old_step`), so the step that stops the old certificate before `1/2` satisfies the
cross condition here. `wideForward_fieldHp_fails` gives
`wideForward fieldHp (-51/100) (-1/2) 0 < 0`: for these frames and fields the forward condition for
`fieldHp` fails for the pair `(-51/100, -1/2)`, so the sign conditions of this certificate do not
hold on any parameter set that contains `-51/100` and `-1/2`. That is a limit of this certificate,
not of the bound.
-/

namespace Max.SimplexBernsteinDiamondWide

open Matrix Max.SimplexBernstein Max.SimplexBernsteinDiamond
open Max.SimplexBernsteinDiamondData (gramAt gramDiag gap gram00 gram01 gram10 gram11)
open Max.SimplexBernsteinDiamondWideData

set_option autoImplicit false

/-! ## Definitions -/

/-- `u_a = (-139/200 + a^2/8, -1)`, for every real `a`. -/
noncomputable def wideU (a : ℝ) : Fin 2 → ℝ := ![-139 / 200 + a ^ 2 / 8, -1]

/-- `v_a = R(gram a a *ᵥ wideU a)` with `R(x, y) = (-y, x)`, for every real `a`. -/
noncomputable def wideV (a : ℝ) : Fin 2 → ℝ :=
  ![-(gram a a *ᵥ wideU a) 1, (gram a a *ᵥ wideU a) 0]

/-- The matrix with columns `wideU a` and `wideV a`, for every real `a`. -/
noncomputable def wideFrame (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![wideU a 0, wideV a 0; wideU a 1, wideV a 1]

/-- `![wideU a, wideV a]`, for every real `a`. -/
noncomputable def wideVec (a : ℝ) : Fin 2 → Fin 2 → ℝ := ![wideU a, wideV a]

/-- `h_a = (1, -7271/500 + 10141/1000 a^2)`, for every real `a`. -/
noncomputable def fieldH (a : ℝ) : Fin 2 → ℝ := ![1, -7271 / 500 + 10141 / 1000 * a ^ 2]

/-- `hp_a = (1 - 1671/1000 a^2 + 4123/1000 a^4,
-749/500 + 1789/500 a^2 - 1037/125 a^4 + 7269/1000 a^6)`, for every real `a`. -/
noncomputable def fieldHp (a : ℝ) : Fin 2 → ℝ :=
  ![1 - 1671 / 1000 * a ^ 2 + 4123 / 1000 * a ^ 4,
    -749 / 500 + 1789 / 500 * a ^ 2 - 1037 / 125 * a ^ 4 + 7269 / 1000 * a ^ 6]

/-- `q_a = ((1 - a^2) (9 a^2 + 8), -6 (3 a^4 - a^2 + 2))`, for every real `a`. -/
noncomputable def qDir (a : ℝ) : Fin 2 → ℝ :=
  ![(1 - a ^ 2) * (9 * a ^ 2 + 8), -6 * (3 * a ^ 4 - a ^ 2 + 2)]

/-- `det[h_a, q_a]`, for every real `a`. -/
noncomputable def detHq (a : ℝ) : ℝ := fieldH a 0 * qDir a 1 - fieldH a 1 * qDir a 0

/-- `det[q_a, hp_a]`, for every real `a`. -/
noncomputable def detqHp (a : ℝ) : ℝ := qDir a 0 * fieldHp a 1 - qDir a 1 * fieldHp a 0

/-- `det[h_a, hp_a]`, for every real `a`. -/
noncomputable def fieldDet (a : ℝ) : ℝ := fieldH a 0 * fieldHp a 1 - fieldH a 1 * fieldHp a 0

/-- `detHq a / (detHq a + detqHp a)`, the weight of `fieldHp` at the start `a`. -/
noncomputable def startTheta (a : ℝ) : ℝ := detHq a / (detHq a + detqHp a)

/-- `(detHq a + detqHp a) / (3 d_a fieldDet a)` with `d_a = a^6 + 4 a^4 + 3 a^2 + 8`, which
is `0` where the denominator vanishes since division by zero is zero. -/
noncomputable def wideScale (a : ℝ) : ℝ :=
  (detHq a + detqHp a) / (3 * (a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8) * fieldDet a)

/-- `(wideFrame s)ᵀ gram s t wideFrame t`, for all real `s` and `t`. -/
noncomputable def wideCross (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (wideFrame s)ᵀ * gram s t * wideFrame t

/-- `(wideFrame t)ᵀ (gram t t k_t - (gram s t)ᵀ k_s)`, for every `k` and all real `s` and `t`. -/
noncomputable def wideForward (k : ℝ → Fin 2 → ℝ) (s t : ℝ) : Fin 2 → ℝ :=
  (wideFrame t)ᵀ *ᵥ (gram t t *ᵥ k t - (gram s t)ᵀ *ᵥ k s)

/-- `(wideFrame s)ᵀ (gram s s k_s - gram s t k_t)`, for every `k` and all real `s` and `t`. -/
noncomputable def wideReverse (k : ℝ → Fin 2 → ℝ) (s t : ℝ) : Fin 2 → ℝ :=
  (wideFrame s)ᵀ *ᵥ (gram s s *ᵥ k s - gram s t *ᵥ k t)

/-! ## Reading the data -/

private theorem eval_eq {A B : List (List ℚ)} (h : zeroTable (sub A B) = true) (x z : ℝ) :
    eval A x z = eval B x z :=
  eval_eq_of_zeroTable h x z

private theorem eval_zero {A : List (List ℚ)} (h : zeroTable A = true) (x z : ℝ) :
    eval A x z = 0 :=
  evalWith_eq_zero_of_zeroTable _ A h x z

private theorem eval_liftS' (p : List ℚ) (x z : ℝ) : eval (liftS p) x z = value p x :=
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

private theorem eval_sumTables (l : List (List (List ℚ))) (x z : ℝ) :
    eval (sumTables l) x z = (l.map fun P => eval P x z).sum :=
  evalWith_sumTables _ l x z

private theorem eval_gramDiag (i j : ℕ) (a z : ℝ) :
    eval (gramDiag i j) a z = eval (gramAt i j) a a := by
  rw [gramDiag, eval_liftS', value, rowEval_diagonal]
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

@[simp] private theorem frame_00 (a : ℝ) : wideFrame a 0 0 = wideU a 0 := rfl
@[simp] private theorem frame_01 (a : ℝ) : wideFrame a 0 1 = wideV a 0 := rfl
@[simp] private theorem frame_10 (a : ℝ) : wideFrame a 1 0 = wideU a 1 := rfl
@[simp] private theorem frame_11 (a : ℝ) : wideFrame a 1 1 = wideV a 1 := rfl

private theorem value_frameU0 (a : ℝ) : value frameU0 a = wideU a 0 := by
  simp [value, frameU0, wideU, rowEval]
  ring

private theorem value_frameU1 (a : ℝ) : value frameU1 a = wideU a 1 := by
  simp [value, frameU1, wideU, rowEval]

private theorem value_frameV0 (a : ℝ) : value frameV0 a = wideV a 0 := by
  have h := eval_zero frameV0_identity a 0
  simp only [eval_add, eval_mul, eval_liftS', eval_gramDiag, gramAt, value_frameU0,
    value_frameU1] at h
  simp only [wideV, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, gram_10,
    gram_11]
  linarith

private theorem value_frameV1 (a : ℝ) : value frameV1 a = wideV a 1 := by
  have h := eval_eq frameV1_identity a 0
  simp only [eval_add, eval_mul, eval_liftS', eval_gramDiag, gramAt, value_frameU0,
    value_frameU1] at h
  simp only [wideV, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, gram_00, gram_01]
  linarith

private theorem value_weightH0 (a : ℝ) : value weightH0 a = fieldH a 0 := by
  simp [value, weightH0, fieldH, rowEval]

private theorem value_weightH1 (a : ℝ) : value weightH1 a = fieldH a 1 := by
  simp [value, weightH1, fieldH, rowEval]
  ring

private theorem value_weightHp0 (a : ℝ) : value weightHp0 a = fieldHp a 0 := by
  simp [value, weightHp0, fieldHp, rowEval]
  ring

private theorem value_weightHp1 (a : ℝ) : value weightHp1 a = fieldHp a 1 := by
  simp [value, weightHp1, fieldHp, rowEval]
  ring

private theorem value_ghatDir0 (a : ℝ) : value ghatDir0 a = qDir a 0 := by
  simp [value, ghatDir0, qDir, rowEval]
  ring

private theorem value_ghatDir1 (a : ℝ) : value ghatDir1 a = qDir a 1 := by
  simp [value, ghatDir1, qDir, rowEval]
  ring

private theorem wideCross_eq (i j : Fin 2) (s t : ℝ) :
    wideCross s t i j = eval (crossExpr i j) s t := by
  fin_cases i <;> fin_cases j <;>
  simp [wideCross, crossExpr, Matrix.mul_apply, Fin.sum_univ_two, eval_sumTables, eval_mul,
    eval_liftS', eval_liftT, frameAt, gramAt, value_frameU0, value_frameU1, value_frameV0,
    value_frameV1] <;> ring

private theorem wideForward_fieldH_eq (i : Fin 2) (s t : ℝ) :
    wideForward fieldH s t i = eval (forwardExpr weightHAt i) s t := by
  fin_cases i <;>
  simp [wideForward, forwardExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    eval_sumTables, eval_mul, eval_sub, eval_liftS', eval_liftT, value_diagonal, frameAt, gramAt,
    weightHAt, value_frameU0, value_frameU1, value_frameV0, value_frameV1, value_weightH0,
    value_weightH1]

private theorem wideForward_fieldHp_eq (i : Fin 2) (s t : ℝ) :
    wideForward fieldHp s t i = eval (forwardExpr weightHpAt i) s t := by
  fin_cases i <;>
  simp [wideForward, forwardExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    eval_sumTables, eval_mul, eval_sub, eval_liftS', eval_liftT, value_diagonal, frameAt, gramAt,
    weightHpAt, value_frameU0, value_frameU1, value_frameV0, value_frameV1, value_weightHp0,
    value_weightHp1]

private theorem wideReverse_fieldH_eq (i : Fin 2) (s t : ℝ) :
    wideReverse fieldH s t i = eval (reverseExpr weightHAt i) s t := by
  fin_cases i <;>
  simp [wideReverse, reverseExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    eval_sumTables, eval_mul, eval_sub, eval_liftS', eval_liftT, eval_gramDiag, frameAt, gramAt,
    weightHAt, value_frameU0, value_frameU1, value_frameV0, value_frameV1, value_weightH0,
    value_weightH1]

private theorem wideReverse_fieldHp_eq (i : Fin 2) (s t : ℝ) :
    wideReverse fieldHp s t i = eval (reverseExpr weightHpAt i) s t := by
  fin_cases i <;>
  simp [wideReverse, reverseExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    eval_sumTables, eval_mul, eval_sub, eval_liftS', eval_liftT, eval_gramDiag, frameAt, gramAt,
    weightHpAt, value_frameU0, value_frameU1, value_frameV0, value_frameV1, value_weightHp0,
    value_weightHp1]

private theorem start_fieldH_eq (i : Fin 2) (a z : ℝ) :
    ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ fieldH a)) i = eval (startExpr weightHAt i) a z := by
  fin_cases i <;>
  simp [startExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply, eval_sumTables,
    eval_mul, eval_liftS', eval_gramDiag, frameAt, gramAt, weightHAt, value_frameU0,
    value_frameU1, value_frameV0, value_frameV1, value_weightH0, value_weightH1]

private theorem start_fieldHp_eq (i : Fin 2) (a z : ℝ) :
    ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ fieldHp a)) i = eval (startExpr weightHpAt i) a z := by
  fin_cases i <;>
  simp [startExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply, eval_sumTables,
    eval_mul, eval_liftS', eval_gramDiag, frameAt, gramAt, weightHpAt, value_frameU0,
    value_frameU1, value_frameV0, value_frameV1, value_weightHp0, value_weightHp1]

private theorem wideU_gram_eq (a z : ℝ) :
    wideU a ⬝ᵥ (gram a a *ᵥ wideU a) = eval (frameGramExpr 0) a z := by
  simp [frameGramExpr, mulVec, dotProduct, Fin.sum_univ_two, eval_sumTables, eval_mul,
    eval_liftS', eval_gramDiag, frameAt, gramAt, value_frameU0, value_frameU1]
  ring

private theorem wideV_gram_eq (a z : ℝ) :
    wideV a ⬝ᵥ (gram a a *ᵥ wideV a) = eval (frameGramExpr 1) a z := by
  simp [frameGramExpr, mulVec, dotProduct, Fin.sum_univ_two, eval_sumTables, eval_mul,
    eval_liftS', eval_gramDiag, frameAt, gramAt, value_frameV0, value_frameV1]
  ring

private theorem detHq_eq (a z : ℝ) :
    detHq a = eval (detExpr weightH0 weightH1 ghatDir0 ghatDir1) a z := by
  simp [detHq, detExpr, eval_sub, eval_mul, eval_liftS', value_weightH0, value_weightH1,
    value_ghatDir0, value_ghatDir1]

private theorem detqHp_eq (a z : ℝ) :
    detqHp a = eval (detExpr ghatDir0 ghatDir1 weightHp0 weightHp1) a z := by
  simp [detqHp, detExpr, eval_sub, eval_mul, eval_liftS', value_weightHp0, value_weightHp1,
    value_ghatDir0, value_ghatDir1]

/-! ## Frames -/

/-- `u_a` and `v_a` are orthogonal for `gram a a`, for every real `a`. -/
theorem wideU_gram_wideV (a : ℝ) : wideU a ⬝ᵥ (gram a a *ᵥ wideV a) = 0 := by
  have h := gram_diag_symm a
  simp only [wideV, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h ⊢
  rw [h]
  ring

theorem wideU_gram_wideU_ge {a : ℝ} (ha : -1 / 2 ≤ a) (ha' : a ≤ 1 / 2) :
    (frameUGramBound : ℝ) ≤ wideU a ⬝ᵥ (gram a a *ᵥ wideU a) := by
  have h := frameUGram_ge ha ha'
  rw [← eval_liftS frameUGram a a, eval_eq frameUGram_identity a a, ← wideU_gram_eq] at h
  exact h

theorem wideV_gram_wideV_ge {a : ℝ} (ha : -1 / 2 ≤ a) (ha' : a ≤ 1 / 2) :
    (frameVGramBound : ℝ) ≤ wideV a ⬝ᵥ (gram a a *ᵥ wideV a) := by
  have h := frameVGram_ge ha ha'
  rw [← eval_liftS frameVGram a a, eval_eq frameVGram_identity a a, ← wideV_gram_eq] at h
  exact h

/-! ## Cross entries -/

theorem wideCross_00_ge {s t : ℝ} (hs : -1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    (cross00Bound : ℝ) ≤ wideCross s t 0 0 := by
  have e : wideCross s t 0 0 = eval (crossExpr 0 0) s t := wideCross_eq 0 0 s t
  rw [e, ← eval_eq cross00_identity]
  exact cross00_ge hs hst ht

theorem wideCross_11_ge {s t : ℝ} (hs : -1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    (cross11Bound : ℝ) ≤ wideCross s t 1 1 := by
  have e : wideCross s t 1 1 = eval (crossExpr 1 1) s t := wideCross_eq 1 1 s t
  rw [e, ← eval_eq cross11_identity]
  exact cross11_ge hs hst ht

/-- The cross entry `(0, 1)` is `t - s` times the quotient of the data, for all real `s`, `t`. -/
theorem wideCross_01_eq_gap (s t : ℝ) :
    wideCross s t 0 1 = (t - s) * eval cross01Quotient s t := by
  have e : wideCross s t 0 1 = eval (crossExpr 0 1) s t := wideCross_eq 0 1 s t
  rw [e, ← eval_eq cross01_identity, ← eval_eq cross01_quotient, eval_gap]

/-- The cross entry `(1, 0)` is `t - s` times the quotient of the data, for all real `s`, `t`. -/
theorem wideCross_10_eq_gap (s t : ℝ) :
    wideCross s t 1 0 = (t - s) * eval cross10Quotient s t := by
  have e : wideCross s t 1 0 = eval (crossExpr 1 0) s t := wideCross_eq 1 0 s t
  rw [e, ← eval_eq cross10_identity, ← eval_eq cross10_quotient, eval_gap]

theorem wideCross_01_ge {s t : ℝ} (hs : -1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    (cross01QuotientBound : ℝ) * (t - s) ≤ wideCross s t 0 1 := by
  rw [wideCross_01_eq_gap]
  have h := cross01Quotient_ge hs hst ht
  have : 0 ≤ t - s := by linarith
  nlinarith

theorem wideCross_10_ge {s t : ℝ} (hs : -1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    (cross10QuotientBound : ℝ) * (t - s) ≤ wideCross s t 1 0 := by
  rw [wideCross_10_eq_gap]
  have h := cross10Quotient_ge hs hst ht
  have : 0 ≤ t - s := by linarith
  nlinarith

/-- Every entry of `wideCross s t` is nonnegative for `-1/2 ≤ s ≤ t ≤ 1/2`. -/
theorem wideCross_nonneg {s t : ℝ} (hs : -1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2)
    (i j : Fin 2) : 0 ≤ wideCross s t i j := by
  obtain ⟨p00, p01, p10, p11, -⟩ := bounds_pos
  have gap : 0 ≤ t - s := by linarith
  have c00 : (0 : ℝ) < cross00Bound := by exact_mod_cast p00
  have c01 : (0 : ℝ) < cross01QuotientBound := by exact_mod_cast p01
  have c10 : (0 : ℝ) < cross10QuotientBound := by exact_mod_cast p10
  have c11 : (0 : ℝ) < cross11Bound := by exact_mod_cast p11
  fin_cases i <;> fin_cases j
  · exact c00.le.trans (wideCross_00_ge hs hst ht)
  · exact (mul_nonneg c01.le gap).trans (wideCross_01_ge hs hst ht)
  · exact (mul_nonneg c10.le gap).trans (wideCross_10_ge hs hst ht)
  · exact c11.le.trans (wideCross_11_ge hs hst ht)

/-! ## Comparison differences -/

private theorem gap_nonneg {Q U : List (List ℚ)} {b : ℚ} (hb : 0 < b)
    (quotient : zeroTable (sub (mulAffine gap Q) U) = true) {s t : ℝ} (hst : s ≤ t)
    (bound : (b : ℝ) ≤ eval Q s t) : 0 ≤ eval U s t := by
  rw [← eval_eq quotient, eval_gap]
  have : (0 : ℝ) < b := by exact_mod_cast hb
  exact mul_nonneg (by linarith) (by linarith)

/-- The forward differences for `fieldH` are nonnegative on `-1/2 ≤ s ≤ t ≤ 1/2`. -/
theorem wideForward_fieldH_nonneg {s t : ℝ} (hs : -1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2)
    (i : Fin 2) : 0 ≤ wideForward fieldH s t i := by
  obtain ⟨-, -, -, -, p0, p1, -⟩ := bounds_pos
  have e0 : wideForward fieldH s t 0 = eval (forwardExpr weightHAt 0) s t :=
    wideForward_fieldH_eq 0 s t
  have e1 : wideForward fieldH s t 1 = eval (forwardExpr weightHAt 1) s t :=
    wideForward_fieldH_eq 1 s t
  have h0 : 0 ≤ wideForward fieldH s t 0 := by
    rw [e0, ← eval_eq forwardH0_identity]
    exact gap_nonneg p0 forwardH0_quotient hst (forwardH0Quotient_ge hs hst ht)
  have h1 : 0 ≤ wideForward fieldH s t 1 := by
    rw [e1, ← eval_eq forwardH1_identity]
    exact gap_nonneg p1 forwardH1_quotient hst (forwardH1Quotient_ge hs hst ht)
  fin_cases i
  exacts [h0, h1]

/-- The reverse differences for `fieldH` are nonnegative on `-1/2 ≤ s ≤ t ≤ 1/2`. -/
theorem wideReverse_fieldH_nonneg {s t : ℝ} (hs : -1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2)
    (i : Fin 2) : 0 ≤ wideReverse fieldH s t i := by
  obtain ⟨-, -, -, -, -, -, p0, p1, -⟩ := bounds_pos
  have e0 : wideReverse fieldH s t 0 = eval (reverseExpr weightHAt 0) s t :=
    wideReverse_fieldH_eq 0 s t
  have e1 : wideReverse fieldH s t 1 = eval (reverseExpr weightHAt 1) s t :=
    wideReverse_fieldH_eq 1 s t
  have h0 : 0 ≤ wideReverse fieldH s t 0 := by
    rw [e0, ← eval_eq reverseH0_identity]
    exact gap_nonneg p0 reverseH0_quotient hst (reverseH0Quotient_ge hs hst ht)
  have h1 : 0 ≤ wideReverse fieldH s t 1 := by
    rw [e1, ← eval_eq reverseH1_identity]
    exact gap_nonneg p1 reverseH1_quotient hst (reverseH1Quotient_ge hs hst ht)
  fin_cases i
  exacts [h0, h1]

/-- The forward differences for `fieldHp` are nonnegative on `-1/2 ≤ s ≤ t ≤ 1/2`. -/
theorem wideForward_fieldHp_nonneg {s t : ℝ} (hs : -1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2)
    (i : Fin 2) : 0 ≤ wideForward fieldHp s t i := by
  obtain ⟨-, -, -, -, -, -, -, -, p0, p1, -⟩ := bounds_pos
  have e0 : wideForward fieldHp s t 0 = eval (forwardExpr weightHpAt 0) s t :=
    wideForward_fieldHp_eq 0 s t
  have e1 : wideForward fieldHp s t 1 = eval (forwardExpr weightHpAt 1) s t :=
    wideForward_fieldHp_eq 1 s t
  have h0 : 0 ≤ wideForward fieldHp s t 0 := by
    rw [e0, ← eval_eq forwardHp0_identity]
    exact gap_nonneg p0 forwardHp0_quotient hst (forwardHp0Quotient_ge hs hst ht)
  have h1 : 0 ≤ wideForward fieldHp s t 1 := by
    rw [e1, ← eval_eq forwardHp1_identity]
    exact gap_nonneg p1 forwardHp1_quotient hst (forwardHp1Quotient_ge hs hst ht)
  fin_cases i
  exacts [h0, h1]

/-- The reverse differences for `fieldHp` are nonnegative on `-1/2 ≤ s ≤ t ≤ 1/2`. -/
theorem wideReverse_fieldHp_nonneg {s t : ℝ} (hs : -1 / 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2)
    (i : Fin 2) : 0 ≤ wideReverse fieldHp s t i := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, p0, p1, -⟩ := bounds_pos
  have e0 : wideReverse fieldHp s t 0 = eval (reverseExpr weightHpAt 0) s t :=
    wideReverse_fieldHp_eq 0 s t
  have e1 : wideReverse fieldHp s t 1 = eval (reverseExpr weightHpAt 1) s t :=
    wideReverse_fieldHp_eq 1 s t
  have h0 : 0 ≤ wideReverse fieldHp s t 0 := by
    rw [e0, ← eval_eq reverseHp0_identity]
    exact gap_nonneg p0 reverseHp0_quotient hst (reverseHp0Quotient_ge hs hst ht)
  have h1 : 0 ≤ wideReverse fieldHp s t 1 := by
    rw [e1, ← eval_eq reverseHp1_identity]
    exact gap_nonneg p1 reverseHp1_quotient hst (reverseHp1Quotient_ge hs hst ht)
  fin_cases i
  exacts [h0, h1]

/-! ## The start -/

theorem start_fieldH_ge {a : ℝ} (ha : -1 / 2 ≤ a) (ha' : a ≤ 1 / 2) :
    (startH0Bound : ℝ) ≤ ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ fieldH a)) 0 ∧
      (startH1Bound : ℝ) ≤ ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ fieldH a)) 1 := by
  have h0 := startH0_ge ha ha'
  have h1 := startH1_ge ha ha'
  have e0 : ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ fieldH a)) 0 = eval (startExpr weightHAt 0) a a :=
    start_fieldH_eq 0 a a
  have e1 : ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ fieldH a)) 1 = eval (startExpr weightHAt 1) a a :=
    start_fieldH_eq 1 a a
  rw [← eval_liftS startH0 a a, eval_eq startH0_identity a a, ← e0] at h0
  rw [← eval_liftS startH1 a a, eval_eq startH1_identity a a, ← e1] at h1
  exact ⟨h0, h1⟩

theorem start_fieldHp_ge {a : ℝ} (ha : -1 / 2 ≤ a) (ha' : a ≤ 1 / 2) :
    (startHp0Bound : ℝ) ≤ ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ fieldHp a)) 0 ∧
      (startHp1Bound : ℝ) ≤ ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ fieldHp a)) 1 := by
  have h0 := startHp0_ge ha ha'
  have h1 := startHp1_ge ha ha'
  have e0 : ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ fieldHp a)) 0 =
      eval (startExpr weightHpAt 0) a a := start_fieldHp_eq 0 a a
  have e1 : ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ fieldHp a)) 1 =
      eval (startExpr weightHpAt 1) a a := start_fieldHp_eq 1 a a
  rw [← eval_liftS startHp0 a a, eval_eq startHp0_identity a a, ← e0] at h0
  rw [← eval_liftS startHp1 a a, eval_eq startHp1_identity a a, ← e1] at h1
  exact ⟨h0, h1⟩

theorem detHq_ge {a : ℝ} (ha : -1 / 2 ≤ a) (ha' : a ≤ 1 / 2) :
    (bracketHBound : ℝ) ≤ detHq a := by
  have h := bracketH_ge ha ha'
  rw [← eval_liftS bracketH a a, eval_eq bracketH_identity a a, ← detHq_eq] at h
  exact h

theorem detqHp_ge {a : ℝ} (ha : -1 / 2 ≤ a) (ha' : a ≤ 1 / 2) :
    (bracketHpBoundT1 : ℝ) ≤ detqHp a := by
  have h := bracketHp_ge ha ha'
  rw [← eval_liftS bracketHp a a, eval_eq bracketHp_identity a a, ← detqHp_eq] at h
  exact h

/-- `detqHp a • fieldH a + detHq a • fieldHp a = fieldDet a • qDir a`, for every real `a`. -/
theorem bracket_combination (a : ℝ) :
    detqHp a • fieldH a + detHq a • fieldHp a = fieldDet a • qDir a := by
  funext i
  fin_cases i <;> simp [detHq, detqHp, fieldDet] <;> ring

/-- `gram a a *ᵥ qDir a = (3 d_a) • load a` with `d_a = a^6 + 4 a^4 + 3 a^2 + 8`, for every real
`a`. -/
theorem gram_qDir (a : ℝ) :
    gram a a *ᵥ qDir a = (3 * (a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8)) • load a := by
  have id := load_identity a
  have four : ![4 * (1 - a ^ 2) * (9 * a ^ 2 + 8), -24 * (3 * a ^ 4 - a ^ 2 + 2)] =
      (4 : ℝ) • qDir a := by
    funext i
    fin_cases i <;> simp [qDir] <;> ring
  rw [four, mulVec_smul, smul_smul] at id
  calc gram a a *ᵥ qDir a = (1 / 4 : ℝ) • ((4 : ℝ) • (gram a a *ᵥ qDir a)) := by
        rw [smul_smul]
        norm_num
    _ = (1 / 4 : ℝ) • (((a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8) * 12) • load a) := by rw [id]
    _ = (3 * (a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8)) • load a := by
        rw [smul_smul]
        congr 1
        ring

/-- For `-1/2 ≤ a ≤ 1/2`, `det[fieldH a, fieldHp a] ≠ 0`. -/
theorem fieldDet_ne {a : ℝ} (ha : -1 / 2 ≤ a) (ha' : a ≤ 1 / 2) : fieldDet a ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, s0, -, sp0, -, b0, b1⟩ := bounds_pos
  intro zero
  have comb := congrArg (fun v => ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ v)) 0) (bracket_combination a)
  simp only [zero, zero_smul, mulVec_zero, Pi.zero_apply, mulVec_add, mulVec_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at comb
  have p := (start_fieldH_ge ha ha').1
  have q := (start_fieldHp_ge ha ha').1
  have r := detHq_ge ha ha'
  have r' := detqHp_ge ha ha'
  have s0' : (0 : ℝ) < startH0Bound := by exact_mod_cast s0
  have sp0' : (0 : ℝ) < startHp0Bound := by exact_mod_cast sp0
  have b0' : (0 : ℝ) < bracketHBound := by exact_mod_cast b0
  have b1' : (0 : ℝ) < bracketHpBoundT1 := by exact_mod_cast b1
  have x1 : 0 < detqHp a := by linarith
  have x2 : 0 < detHq a := by linarith
  have y1 : 0 < ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ fieldH a)) 0 := by linarith
  have y2 : 0 < ((wideFrame a)ᵀ *ᵥ (gram a a *ᵥ fieldHp a)) 0 := by linarith
  have pos := add_pos (mul_pos x1 y1) (mul_pos x2 y2)
  linarith

/-- For `-1/2 ≤ a ≤ 1/2`, `0 < startTheta a < 1` and `load a` is `wideScale a` times
`gram a a *ᵥ ((1 - startTheta a) • fieldH a + startTheta a • fieldHp a)`. -/
theorem load_eq_wideMixed {a : ℝ} (ha : -1 / 2 ≤ a) (ha' : a ≤ 1 / 2) :
    load a = wideScale a •
        (gram a a *ᵥ ((1 - startTheta a) • fieldH a + startTheta a • fieldHp a)) ∧
      0 < startTheta a ∧ startTheta a < 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, b0, b1⟩ := bounds_pos
  have b0' : (0 : ℝ) < bracketHBound := by exact_mod_cast b0
  have b1' : (0 : ℝ) < bracketHpBoundT1 := by exact_mod_cast b1
  have x1 : 0 < detHq a := by linarith [detHq_ge ha ha']
  have x2 : 0 < detqHp a := by linarith [detqHp_ge ha ha']
  have sum : 0 < detHq a + detqHp a := by linarith
  have hB : detHq a + detqHp a ≠ 0 := sum.ne'
  have hD := fieldDet_ne ha ha'
  have hd : 0 < a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8 := loadScale_pos a
  have hd' : a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8 ≠ 0 := hd.ne'
  refine ⟨?_, div_pos x1 sum, (div_lt_one sum).mpr (by linarith)⟩
  have w1 : (detHq a + detqHp a) * (1 - startTheta a) = detqHp a := by
    rw [startTheta]
    field_simp
    ring
  have w2 : (detHq a + detqHp a) * startTheta a = detHq a := by
    rw [startTheta]
    field_simp
  have key : (detHq a + detqHp a) • ((1 - startTheta a) • fieldH a + startTheta a • fieldHp a) =
      fieldDet a • qDir a := by
    rw [smul_add, smul_smul, smul_smul, w1, w2]
    exact bracket_combination a
  have mix : (1 - startTheta a) • fieldH a + startTheta a • fieldHp a =
      (fieldDet a / (detHq a + detqHp a)) • qDir a := by
    calc (1 - startTheta a) • fieldH a + startTheta a • fieldHp a =
          (detHq a + detqHp a)⁻¹ • ((detHq a + detqHp a) •
            ((1 - startTheta a) • fieldH a + startTheta a • fieldHp a)) := by
          rw [smul_smul, inv_mul_cancel₀ hB, one_smul]
      _ = (detHq a + detqHp a)⁻¹ • (fieldDet a • qDir a) := by rw [key]
      _ = (fieldDet a / (detHq a + detqHp a)) • qDir a := by rw [smul_smul, div_eq_inv_mul]
  have one : wideScale a * (fieldDet a / (detHq a + detqHp a)) *
      (3 * (a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8)) = 1 := by
    rw [wideScale]
    field_simp
  calc load a = (wideScale a * (fieldDet a / (detHq a + detqHp a)) *
        (3 * (a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8))) • load a := by rw [one, one_smul]
    _ = wideScale a •
        (gram a a *ᵥ ((1 - startTheta a) • fieldH a + startTheta a • fieldHp a)) := by
      rw [mix, mulVec_smul, gram_qDir, smul_smul, smul_smul]

/-! ## Frame vectors -/

theorem wideVec_cross (s t : ℝ) (i j : Fin 2) :
    wideVec s i ⬝ᵥ (gram s t *ᵥ wideVec t j) = wideCross s t i j := by
  fin_cases i <;> fin_cases j <;>
  simp [wideVec, wideCross, wideFrame, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two,
    transpose_apply] <;> ring

theorem wideVec_forward (k : ℝ → Fin 2 → ℝ) (s t : ℝ) (i : Fin 2) :
    wideVec t i ⬝ᵥ (gram t t *ᵥ k t - (gram s t)ᵀ *ᵥ k s) = wideForward k s t i := by
  fin_cases i <;> simp [wideVec, wideForward, wideFrame, mulVec, dotProduct, Fin.sum_univ_two,
    transpose_apply]

theorem wideVec_reverse (k : ℝ → Fin 2 → ℝ) (s t : ℝ) (i : Fin 2) :
    wideVec s i ⬝ᵥ (gram s s *ᵥ k s - gram s t *ᵥ k t) = wideReverse k s t i := by
  fin_cases i <;> simp [wideVec, wideReverse, wideFrame, mulVec, dotProduct, Fin.sum_univ_two,
    transpose_apply]

theorem wideVec_orthogonal (a : ℝ) : wideVec a 0 ⬝ᵥ (gram a a *ᵥ wideVec a 1) = 0 :=
  wideU_gram_wideV a

theorem wideVec_pos {a : ℝ} (ha : -1 / 2 ≤ a) (ha' : a ≤ 1 / 2) (i : Fin 2) :
    0 < wideVec a i ⬝ᵥ (gram a a *ᵥ wideVec a i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, pu, pv, -⟩ := bounds_pos
  have pu' : (0 : ℝ) < frameUGramBound := by exact_mod_cast pu
  have pv' : (0 : ℝ) < frameVGramBound := by exact_mod_cast pv
  fin_cases i
  · exact lt_of_lt_of_le pu' (wideU_gram_wideU_ge ha ha')
  · exact lt_of_lt_of_le pv' (wideV_gram_wideV_ge ha ha')

/-! ## Controls -/

/-- At the step `(499/1000, 1/2)`, where the frame of `Max.SimplexBernsteinDiamond` gives a
negative cross entry `(0, 1)` (`crossFrame_01_neg`), the cross entry `(0, 1)` in the frame here is
positive. -/
theorem wideCross_01_old_step : 0 < wideCross (499 / 1000) (1 / 2) 0 1 := by
  obtain ⟨-, p01, -⟩ := bounds_pos
  have c : (0 : ℝ) < cross01QuotientBound := by exact_mod_cast p01
  have h := wideCross_01_ge (s := 499 / 1000) (t := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  have g : (0 : ℝ) < 1 / 2 - 499 / 1000 := by norm_num
  exact lt_of_lt_of_le (mul_pos c g) h

/-- For these frames and fields, the forward difference `0` for `fieldHp` at the pair
`(-51/100, -1/2)` is negative, so the forward condition for `fieldHp` fails on every parameter
set that contains `-51/100` and `-1/2`. -/
theorem wideForward_fieldHp_fails : wideForward fieldHp (-51 / 100) (-1 / 2) 0 < 0 := by
  have h : evalRat forwardHp0 (-51 / 100) (-1 / 2) < 0 := by decide +kernel
  have c := eval_ratCast forwardHp0 (-51 / 100) (-1 / 2)
  push_cast at c
  have e : wideForward fieldHp (-51 / 100) (-1 / 2) 0 =
      eval (forwardExpr weightHpAt 0) (-51 / 100) (-1 / 2) := wideForward_fieldHp_eq 0 _ _
  rw [e, ← eval_eq forwardHp0_identity, c]
  exact_mod_cast h

end Max.SimplexBernsteinDiamondWide

/-- info: 'Max.SimplexBernsteinDiamondWide.wideU_gram_wideV' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondWide.wideU_gram_wideV

/-- info: 'Max.SimplexBernsteinDiamondWide.wideCross_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondWide.wideCross_nonneg

/-- info: 'Max.SimplexBernsteinDiamondWide.wideForward_fieldH_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondWide.wideForward_fieldH_nonneg

/-- info: 'Max.SimplexBernsteinDiamondWide.wideReverse_fieldH_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondWide.wideReverse_fieldH_nonneg

/-- info: 'Max.SimplexBernsteinDiamondWide.wideForward_fieldHp_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondWide.wideForward_fieldHp_nonneg

/-- info: 'Max.SimplexBernsteinDiamondWide.wideReverse_fieldHp_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondWide.wideReverse_fieldHp_nonneg

/-- info: 'Max.SimplexBernsteinDiamondWide.wideVec_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondWide.wideVec_pos

/-- info: 'Max.SimplexBernsteinDiamondWide.fieldDet_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondWide.fieldDet_ne

/-- info: 'Max.SimplexBernsteinDiamondWide.load_eq_wideMixed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondWide.load_eq_wideMixed

/-- info: 'Max.SimplexBernsteinDiamondWide.wideCross_01_old_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondWide.wideCross_01_old_step

/-- info: 'Max.SimplexBernsteinDiamondWide.wideForward_fieldHp_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondWide.wideForward_fieldHp_fails
