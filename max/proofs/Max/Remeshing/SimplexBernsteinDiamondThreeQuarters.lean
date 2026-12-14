import Max.Remeshing.SimplexBernsteinDiamondThreeQuartersBounds
import Max.Remeshing.SimplexBernsteinDiamondWide

/-!
# Order inequalities for the diamond frames on the interval `[-3/4, 3/4]`

The cross Gram `gram s t` and the load `load a` are those of `Max.SimplexBernsteinDiamond`, and the
direction `qDir a = ((1 - a^2) (9 a^2 + 8), -6 (3 a^4 - a^2 + 2))` with `gram_qDir` is that of
`Max.SimplexBernsteinDiamondWide`. The other functions are stated here: `frameK a`, the frame
vectors `tqU a = (-frameK a, -1)` and `tqV a`, whose entries are the data polynomials `frameV0`,
`frameV1` of `Max.SimplexBernsteinDiamondThreeQuartersData` at `a`, the frame `tqFrame a` with
columns `tqU a` and `tqV a`, the scale `scaleC a`, `loadD a = a^6 + 4 a^4 + 3 a^2 + 8` and the
field `tqField a = (scaleC a / loadD a) • qDir a`. Each sign statement below reads a bound of
`Max.SimplexBernsteinDiamondThreeQuartersBounds` through the identities of
`Max.SimplexBernsteinDiamondThreeQuartersIdentities` and
`Max.SimplexBernsteinDiamondThreeQuartersComparisons`. Lean checks those identities, not the
integrals behind the moment data.

For every real `a`, `oneSubSq_smul_tqV` gives `(1 - a^2) • tqV a = R(gram a a *ᵥ tqU a)` with
`R(x, y) = (-y, x)`, `tqU_gram_tqV` gives orthogonality, and `tqU_gram_tqU` and `tqV_gram_tqV`
give the diagonal forms as `1 - a^2` and `(1 - a^2) loadD a / 1152` times the polynomial `frameUK`
at `a`.
For `-3/4 ≤ a ≤ 3/4` both forms are positive (`tqVec_pos`), `scaleC a ≥ 10119647/20480000`
(`scaleC_ge`), and `load_eq_tqField` writes `load a` as `(3 scaleC a)⁻¹` times
`gram a a *ᵥ tqField a`; for every real `a`, `gram_tqField` gives
`gram a a *ᵥ tqField a = (3 scaleC a) • load a`.

For all real `s`, `t`, the entries of `tqCross s t = (tqFrame s)ᵀ gram s t tqFrame t` are
`(1 + s) (1 - t)` times the cross polynomials `cross00` and `cross11` of the data on the diagonal
(`tqCross_00_eq`, `tqCross_11_eq`) and `(1 + s) (1 - t) (t - s)` times the quotients
`cross01Quotient` and `cross10Quotient` off it (`tqCross_01_eq`, `tqCross_10_eq`).
`loadD s • tqForward tqField s t` is `forwardPoly s t` (`loadD_smul_tqForward`) and
`loadD t • tqReverse tqField s t` is `reversePoly s t` (`loadD_smul_tqReverse`); each entry of
`forwardPoly s t` is `(t - s) (1 - t)` and each entry of `reversePoly s t` is `(t - s) (1 + s)`
times a comparison quotient of the data (`forwardPoly_eq_gap`, `reversePoly_eq_gap`). For
`-3/4 ≤ s ≤ t ≤ 3/4`, every entry of `tqCross s t` is nonnegative (`tqCross_nonneg`), and so are
the forward and reverse differences `tqForward tqField s t` and `tqReverse tqField s t`
(`tqForward_nonneg`, `tqReverse_nonneg`).
`tqVec a` lists the two frame vectors, and `tqVec_cross`, `tqVec_forward` and `tqVec_reverse`
rewrite the matrix forms as dot products.

Controls. `cross01_diagonal_neg` gives the value of the quotient `cross01Quotient` at
`(19/25, 19/25)`, a negative rational, and `tqCross_01_neg` gives
`tqCross (19/25) (761/1000) 0 1 < 0`: for these frames the cross entry `(0, 1)` is negative at the
pair `(19/25, 761/1000)`.
-/

namespace Max.SimplexBernsteinDiamondThreeQuarters

open Matrix Max.SimplexBernstein
open Max.SimplexBernsteinDiamond (value gram load load_eq gram_diag_symm loadScale_pos)
open Max.SimplexBernsteinDiamondData (gramAt gramDiag gap loadScale loadAt loadTarget gram00
  gram01 gram10 gram11 load0 load1)
open Max.SimplexBernsteinDiamondWide (qDir gram_qDir)
open Max.SimplexBernsteinDiamondThreeQuartersData

set_option autoImplicit false

/-! ## Definitions -/

/-- `k_a = 3461/5000 - 283/2500 a^2 - 33/2500 a^4 + 193/10000 a^6`, for every real `a`. -/
noncomputable def frameK (a : ℝ) : ℝ :=
  3461 / 5000 - 283 / 2500 * a ^ 2 - 33 / 2500 * a ^ 4 + 193 / 10000 * a ^ 6

/-- `u_a = (-frameK a, -1)`, for every real `a`. -/
noncomputable def tqU (a : ℝ) : Fin 2 → ℝ := ![-frameK a, -1]

/-- The vector of the values at `a` of the data polynomials `frameV0` and `frameV1`, for every real
`a`; `oneSubSq_smul_tqV` relates it to `gram a a *ᵥ tqU a`. -/
noncomputable def tqV (a : ℝ) : Fin 2 → ℝ := ![value frameV0 a, value frameV1 a]

/-- The matrix with columns `tqU a` and `tqV a`, for every real `a`. -/
noncomputable def tqFrame (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![tqU a 0, tqV a 0; tqU a 1, tqV a 1]

/-- `![tqU a, tqV a]`, for every real `a`. -/
noncomputable def tqVec (a : ℝ) : Fin 2 → Fin 2 → ℝ := ![tqU a, tqV a]

/-- `c_a = 1 - 341/250 a^2 + 71/20 a^4 - 2709/1000 a^6`, for every real `a`. -/
noncomputable def scaleC (a : ℝ) : ℝ :=
  1 - 341 / 250 * a ^ 2 + 71 / 20 * a ^ 4 - 2709 / 1000 * a ^ 6

/-- `d_a = a^6 + 4 a^4 + 3 a^2 + 8`, for every real `a`. -/
noncomputable def loadD (a : ℝ) : ℝ := a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8

/-- The field `(scaleC a / loadD a) • qDir a`, for every real `a`. -/
noncomputable def tqField (a : ℝ) : Fin 2 → ℝ := (scaleC a / loadD a) • qDir a

/-- `(tqFrame s)ᵀ gram s t tqFrame t`, for all real `s` and `t`. -/
noncomputable def tqCross (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (tqFrame s)ᵀ * gram s t * tqFrame t

/-- `(tqFrame t)ᵀ (gram t t k_t - (gram s t)ᵀ k_s)`, for every `k` and all real `s` and `t`. -/
noncomputable def tqForward (k : ℝ → Fin 2 → ℝ) (s t : ℝ) : Fin 2 → ℝ :=
  (tqFrame t)ᵀ *ᵥ (gram t t *ᵥ k t - (gram s t)ᵀ *ᵥ k s)

/-- `(tqFrame s)ᵀ (gram s s k_s - gram s t k_t)`, for every `k` and all real `s` and `t`. -/
noncomputable def tqReverse (k : ℝ → Fin 2 → ℝ) (s t : ℝ) : Fin 2 → ℝ :=
  (tqFrame s)ᵀ *ᵥ (gram s s *ᵥ k s - gram s t *ᵥ k t)

/-- `(tqFrame t)ᵀ ((3 loadD s scaleC t) • load t - scaleC s • (gram s t)ᵀ qDir s)`, for all real
`s` and `t`. -/
noncomputable def forwardPoly (s t : ℝ) : Fin 2 → ℝ :=
  (tqFrame t)ᵀ *ᵥ ((3 * loadD s * scaleC t) • load t - scaleC s • ((gram s t)ᵀ *ᵥ qDir s))

/-- `(tqFrame s)ᵀ ((3 loadD t scaleC s) • load s - scaleC t • gram s t qDir t)`, for all real `s`
and `t`. -/
noncomputable def reversePoly (s t : ℝ) : Fin 2 → ℝ :=
  (tqFrame s)ᵀ *ᵥ ((3 * loadD t * scaleC s) • load s - scaleC t • (gram s t *ᵥ qDir t))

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

private theorem eval_smul (c : ℚ) (P : List (List ℚ)) (x z : ℝ) :
    eval (smul c P) x z = c * eval P x z :=
  evalWith_smul _ c P x z

private theorem eval_sumTables (l : List (List (List ℚ))) (x z : ℝ) :
    eval (sumTables l) x z = (l.map fun P => eval P x z).sum :=
  evalWith_sumTables _ l x z

private theorem eval_gramDiag (i j : ℕ) (a z : ℝ) :
    eval (gramDiag i j) a z = eval (gramAt i j) a a := by
  rw [gramDiag, eval_liftS', value, rowEval_diagonal]
  rfl

private theorem eval_gap (Q : List (List ℚ)) (s t : ℝ) :
    eval (mulAffine gap Q) s t = (t - s) * eval Q s t := by
  rw [eval_mulAffine]
  simp only [gap]
  push_cast
  ring

private theorem eval_lowerGap (Q : List (List ℚ)) (s t : ℝ) :
    eval (mulAffine lowerGap Q) s t = (1 + s) * eval Q s t := by
  rw [eval_mulAffine]
  simp only [lowerGap]
  push_cast
  ring

private theorem eval_upperGap (Q : List (List ℚ)) (s t : ℝ) :
    eval (mulAffine upperGap Q) s t = (1 - t) * eval Q s t := by
  rw [eval_mulAffine]
  simp only [upperGap]
  push_cast
  ring

@[simp] private theorem gram_00 (s t : ℝ) : gram s t 0 0 = eval gram00 s t := rfl
@[simp] private theorem gram_01 (s t : ℝ) : gram s t 0 1 = eval gram01 s t := rfl
@[simp] private theorem gram_10 (s t : ℝ) : gram s t 1 0 = eval gram10 s t := rfl
@[simp] private theorem gram_11 (s t : ℝ) : gram s t 1 1 = eval gram11 s t := rfl

@[simp] private theorem frame_00 (a : ℝ) : tqFrame a 0 0 = tqU a 0 := rfl
@[simp] private theorem frame_01 (a : ℝ) : tqFrame a 0 1 = tqV a 0 := rfl
@[simp] private theorem frame_10 (a : ℝ) : tqFrame a 1 0 = tqU a 1 := rfl
@[simp] private theorem frame_11 (a : ℝ) : tqFrame a 1 1 = tqV a 1 := rfl

private theorem value_frameU0 (a : ℝ) : value frameU0 a = tqU a 0 := by
  simp [value, frameU0, tqU, frameK, rowEval]
  ring

private theorem value_frameU1 (a : ℝ) : value frameU1 a = tqU a 1 := by
  simp [value, frameU1, tqU, rowEval]

private theorem value_frameV0 (a : ℝ) : value frameV0 a = tqV a 0 := rfl

private theorem value_frameV1 (a : ℝ) : value frameV1 a = tqV a 1 := rfl

private theorem value_scale (a : ℝ) : value scale a = scaleC a := by
  simp [value, scale, scaleC, rowEval]
  ring

private theorem value_loadScale (a : ℝ) : value loadScale a = loadD a := by
  simp [value, loadScale, loadD, rowEval]
  ring

private theorem value_load0 (a : ℝ) : value (loadAt 0) a = load a 0 := by
  simp [value, loadAt, load0, load_eq, rowEval]
  ring

private theorem value_load1 (a : ℝ) : value (loadAt 1) a = load a 1 := by
  simp [value, loadAt, load1, load_eq, rowEval]
  ring

private theorem value_loadTarget0 (a : ℝ) : value (loadTarget 0) a = 4 * qDir a 0 := by
  simp [value, loadTarget, qDir, rowEval]
  ring

private theorem value_loadTarget1 (a : ℝ) : value (loadTarget 1) a = 4 * qDir a 1 := by
  simp [value, loadTarget, qDir, rowEval]
  ring

private theorem value_frameUK (a : ℝ) : value frameUK a = rowEval (Rat.castHom ℝ) frameUK a :=
  rfl

private theorem tqCross_eq (i j : Fin 2) (s t : ℝ) :
    tqCross s t i j = eval (crossExpr i j) s t := by
  fin_cases i <;> fin_cases j <;>
  simp [tqCross, crossExpr, Matrix.mul_apply, Fin.sum_univ_two, eval_sumTables, eval_mul,
    eval_liftS', eval_liftT, frameAt, gramAt, value_frameU0, value_frameU1, value_frameV0,
    value_frameV1] <;> ring

private theorem forwardPoly_eq (i : Fin 2) (s t : ℝ) :
    forwardPoly s t i = eval (forwardExpr i) s t := by
  fin_cases i <;>
  simp [forwardPoly, forwardExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    eval_sumTables, eval_mul, eval_sub, eval_smul, eval_liftS', eval_liftT, frameAt, gramAt,
    value_frameU0, value_frameU1, value_frameV0, value_frameV1, value_scale, value_loadScale,
    value_load0, value_load1, value_loadTarget0, value_loadTarget1] <;> ring

private theorem reversePoly_eq (i : Fin 2) (s t : ℝ) :
    reversePoly s t i = eval (reverseExpr i) s t := by
  fin_cases i <;>
  simp [reversePoly, reverseExpr, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
    eval_sumTables, eval_mul, eval_sub, eval_smul, eval_liftS', eval_liftT, frameAt, gramAt,
    value_frameU0, value_frameU1, value_frameV0, value_frameV1, value_scale, value_loadScale,
    value_load0, value_load1, value_loadTarget0, value_loadTarget1] <;> ring

private theorem tqU_gram_eq (a z : ℝ) :
    tqU a ⬝ᵥ (gram a a *ᵥ tqU a) = eval (frameGramExpr 0) a z := by
  simp [frameGramExpr, mulVec, dotProduct, Fin.sum_univ_two, eval_sumTables, eval_mul,
    eval_liftS', eval_gramDiag, frameAt, gramAt, value_frameU0, value_frameU1]
  ring

private theorem tqV_gram_eq (a z : ℝ) :
    tqV a ⬝ᵥ (gram a a *ᵥ tqV a) = eval (frameGramExpr 1) a z := by
  simp [frameGramExpr, mulVec, dotProduct, Fin.sum_univ_two, eval_sumTables, eval_mul,
    eval_liftS', eval_gramDiag, frameAt, gramAt, value_frameV0, value_frameV1]
  ring

/-! ## Frames -/

/-- `(1 - a^2) • tqV a = R(gram a a *ᵥ tqU a)` with `R(x, y) = (-y, x)`, for every real `a`. -/
theorem oneSubSq_smul_tqV (a : ℝ) :
    (1 - a ^ 2) • tqV a = ![-(gram a a *ᵥ tqU a) 1, (gram a a *ᵥ tqU a) 0] := by
  have h0 := eval_zero frameV0_identity a 0
  have h1 := eval_eq frameV1_identity a 0
  simp only [eval_add, eval_mul, eval_liftS', eval_gramDiag, gramAt, value_frameU0,
    value_frameU1, value_frameV0, value_frameV1] at h0 h1
  have one : value oneSubSq a = 1 - a ^ 2 := by
    simp [value, oneSubSq, rowEval]
    ring
  rw [one] at h0 h1
  funext i
  fin_cases i <;>
  simp [mulVec, dotProduct, Fin.sum_univ_two] <;> linarith

/-- For all real `s` and `t`, `tqCross s t 0 1` is `(1 + s) (1 - t) (t - s)` times the quotient
`cross01Quotient` of the data at `(s, t)`. -/
theorem tqCross_01_eq (s t : ℝ) :
    tqCross s t 0 1 = (1 + s) * (1 - t) * ((t - s) * eval cross01Quotient s t) := by
  have e : tqCross s t 0 1 = eval (crossExpr 0 1) s t := tqCross_eq 0 1 s t
  rw [e, ← eval_eq cross01_identity, eval_lowerGap, eval_upperGap,
    ← eval_eq cross01_quotient, eval_gap]
  ring

/-- For all real `s` and `t`, `tqCross s t 1 0` is `(1 + s) (1 - t) (t - s)` times the quotient
`cross10Quotient` of the data at `(s, t)`. -/
theorem tqCross_10_eq (s t : ℝ) :
    tqCross s t 1 0 = (1 + s) * (1 - t) * ((t - s) * eval cross10Quotient s t) := by
  have e : tqCross s t 1 0 = eval (crossExpr 1 0) s t := tqCross_eq 1 0 s t
  rw [e, ← eval_eq cross10_identity, eval_lowerGap, eval_upperGap,
    ← eval_eq cross10_quotient, eval_gap]
  ring

/-- `tqU a` and `tqV a` are orthogonal for `gram a a`, for every real `a`. -/
theorem tqU_gram_tqV (a : ℝ) : tqU a ⬝ᵥ (gram a a *ᵥ tqV a) = 0 := by
  have h := tqCross_01_eq a a
  simp only [sub_self, zero_mul, mul_zero] at h
  rw [← h]
  simp [tqCross, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- `tqU a ⬝ᵥ (gram a a *ᵥ tqU a) = (1 - a^2) frameUK(a)`, for every real `a`. -/
theorem tqU_gram_tqU (a : ℝ) :
    tqU a ⬝ᵥ (gram a a *ᵥ tqU a) = (1 - a ^ 2) * rowEval (Rat.castHom ℝ) frameUK a := by
  rw [tqU_gram_eq a 0, eval_eq frameUGram_identity, eval_mul, eval_liftS', eval_liftS']
  have one : value oneSubSq a = 1 - a ^ 2 := by
    simp [value, oneSubSq, rowEval]
    ring
  rw [one]
  rfl

/-- `tqV a ⬝ᵥ (gram a a *ᵥ tqV a) = (1 - a^2) loadD a frameUK(a) / 1152`, for every real `a`. -/
theorem tqV_gram_tqV (a : ℝ) :
    tqV a ⬝ᵥ (gram a a *ᵥ tqV a) =
      (1 - a ^ 2) * loadD a * rowEval (Rat.castHom ℝ) frameUK a / 1152 := by
  rw [tqV_gram_eq a 0, eval_eq frameVGram_identity, eval_smul, eval_mul, eval_mul, eval_liftS',
    eval_liftS', eval_liftS', value_loadScale]
  simp [value, oneSubSq, rowEval]
  ring

/-- For `-3/4 ≤ a ≤ 3/4`, `scaleC a` is at least `10119647/20480000`. -/
theorem scaleC_ge {a : ℝ} (ha : -3 / 4 ≤ a) (ha' : a ≤ 3 / 4) :
    (10119647 / 20480000 : ℝ) ≤ scaleC a := by
  have h := scale_ge ha ha'
  rw [← value, value_scale] at h
  simpa [scaleBound] using h

theorem scaleC_pos {a : ℝ} (ha : -3 / 4 ≤ a) (ha' : a ≤ 3 / 4) : 0 < scaleC a :=
  lt_of_lt_of_le (by norm_num) (scaleC_ge ha ha')

theorem loadD_pos (a : ℝ) : 0 < loadD a := loadScale_pos a

/-- `gram a a *ᵥ tqField a = (3 scaleC a) • load a`, for every real `a`. -/
theorem gram_tqField (a : ℝ) : gram a a *ᵥ tqField a = (3 * scaleC a) • load a := by
  have hd : loadD a ≠ 0 := (loadD_pos a).ne'
  rw [tqField, mulVec_smul, gram_qDir, smul_smul]
  congr 1
  change scaleC a / loadD a * (3 * loadD a) = 3 * scaleC a
  field_simp

/-- For `-3/4 ≤ a ≤ 3/4`, `load a = (3 scaleC a)⁻¹ • (gram a a *ᵥ tqField a)`. -/
theorem load_eq_tqField {a : ℝ} (ha : -3 / 4 ≤ a) (ha' : a ≤ 3 / 4) :
    load a = (3 * scaleC a)⁻¹ • (gram a a *ᵥ tqField a) := by
  have hc : 3 * scaleC a ≠ 0 := by nlinarith [scaleC_pos ha ha']
  rw [gram_tqField, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-! ## Cross entries -/

/-- For all real `s` and `t`, `tqCross s t 0 0` is `(1 + s) (1 - t)` times `cross00` at
`(s, t)`. -/
theorem tqCross_00_eq (s t : ℝ) : tqCross s t 0 0 = (1 + s) * (1 - t) * eval cross00 s t := by
  have e : tqCross s t 0 0 = eval (crossExpr 0 0) s t := tqCross_eq 0 0 s t
  rw [e, ← eval_eq cross00_identity, eval_lowerGap, eval_upperGap]
  ring

/-- For all real `s` and `t`, `tqCross s t 1 1` is `(1 + s) (1 - t)` times `cross11` at
`(s, t)`. -/
theorem tqCross_11_eq (s t : ℝ) : tqCross s t 1 1 = (1 + s) * (1 - t) * eval cross11 s t := by
  have e : tqCross s t 1 1 = eval (crossExpr 1 1) s t := tqCross_eq 1 1 s t
  rw [e, ← eval_eq cross11_identity, eval_lowerGap, eval_upperGap]
  ring

/-- Every entry of `tqCross s t` is nonnegative for `-3/4 ≤ s ≤ t ≤ 3/4`. -/
theorem tqCross_nonneg {s t : ℝ} (hs : -3 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 3 / 4)
    (i j : Fin 2) : 0 ≤ tqCross s t i j := by
  obtain ⟨p00, p01, p10, p11, -⟩ := bounds_pos
  have gap : 0 ≤ t - s := by linarith
  have ends : 0 ≤ (1 + s) * (1 - t) := mul_nonneg (by linarith) (by linarith)
  have c00 : (0 : ℝ) < cross00Bound := by exact_mod_cast p00
  have c01 : (0 : ℝ) < cross01QuotientBoundH1 := by exact_mod_cast p01
  have c10 : (0 : ℝ) < cross10QuotientBoundH2 := by exact_mod_cast p10
  have c11 : (0 : ℝ) < cross11Bound := by exact_mod_cast p11
  fin_cases i <;> fin_cases j
  · rw [Fin.zero_eta, tqCross_00_eq]
    exact mul_nonneg ends (c00.le.trans (cross00_ge hs hst ht))
  · rw [Fin.zero_eta, Fin.mk_one, tqCross_01_eq]
    exact mul_nonneg ends (mul_nonneg gap (c01.le.trans (cross01Quotient_ge hs hst ht)))
  · rw [Fin.zero_eta, Fin.mk_one, tqCross_10_eq]
    exact mul_nonneg ends (mul_nonneg gap (c10.le.trans (cross10Quotient_ge hs hst ht)))
  · rw [Fin.mk_one, tqCross_11_eq]
    exact mul_nonneg ends (c11.le.trans (cross11_ge hs hst ht))

/-! ## Comparison differences -/

/-- `loadD s • tqForward tqField s t = forwardPoly s t`, for all real `s` and `t`. -/
theorem loadD_smul_tqForward (s t : ℝ) : loadD s • tqForward tqField s t = forwardPoly s t := by
  have hd : loadD s ≠ 0 := (loadD_pos s).ne'
  rw [tqForward, forwardPoly, ← mulVec_smul, gram_tqField]
  congr 1
  funext i
  simp only [tqField, mulVec_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp

/-- `loadD t • tqReverse tqField s t = reversePoly s t`, for all real `s` and `t`. -/
theorem loadD_smul_tqReverse (s t : ℝ) : loadD t • tqReverse tqField s t = reversePoly s t := by
  have hd : loadD t ≠ 0 := (loadD_pos t).ne'
  rw [tqReverse, reversePoly, ← mulVec_smul, gram_tqField]
  congr 1
  funext i
  simp only [tqField, mulVec_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp

/-- For all real `s` and `t`, entry `i` of `forwardPoly s t` is `(t - s) (1 - t)` times the
forward quotient `i` of the data at `(s, t)`. -/
theorem forwardPoly_eq_gap (s t : ℝ) :
    forwardPoly s t 0 = (t - s) * ((1 - t) * eval forward0Quotient s t) ∧
      forwardPoly s t 1 = (t - s) * ((1 - t) * eval forward1Quotient s t) := by
  refine ⟨?_, ?_⟩
  · have e : forwardPoly s t 0 = eval (forwardExpr 0) s t := forwardPoly_eq 0 s t
    rw [e, ← eval_eq forward0_identity, ← eval_eq forward0_quotient, eval_gap,
      eval_upperGap]
  · have e : forwardPoly s t 1 = eval (forwardExpr 1) s t := forwardPoly_eq 1 s t
    rw [e, ← eval_eq forward1_identity, ← eval_eq forward1_quotient, eval_gap,
      eval_upperGap]

/-- For all real `s` and `t`, entry `i` of `reversePoly s t` is `(t - s) (1 + s)` times the
reverse quotient `i` of the data at `(s, t)`. -/
theorem reversePoly_eq_gap (s t : ℝ) :
    reversePoly s t 0 = (t - s) * ((1 + s) * eval reverse0Quotient s t) ∧
      reversePoly s t 1 = (t - s) * ((1 + s) * eval reverse1Quotient s t) := by
  refine ⟨?_, ?_⟩
  · have e : reversePoly s t 0 = eval (reverseExpr 0) s t := reversePoly_eq 0 s t
    rw [e, ← eval_eq reverse0_identity, ← eval_eq reverse0_quotient, eval_gap,
      eval_lowerGap]
  · have e : reversePoly s t 1 = eval (reverseExpr 1) s t := reversePoly_eq 1 s t
    rw [e, ← eval_eq reverse1_identity, ← eval_eq reverse1_quotient, eval_gap,
      eval_lowerGap]

/-- The forward differences for `tqField` are nonnegative on `-3/4 ≤ s ≤ t ≤ 3/4`. -/
theorem tqForward_nonneg {s t : ℝ} (hs : -3 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 3 / 4)
    (i : Fin 2) : 0 ≤ tqForward tqField s t i := by
  obtain ⟨-, -, -, -, p0, p1, -⟩ := bounds_pos
  have b0 : (0 : ℝ) < forward0QuotientBoundF1 := by exact_mod_cast p0
  have b1 : (0 : ℝ) < forward1QuotientBoundF3 := by exact_mod_cast p1
  have gap : 0 ≤ t - s := by linarith
  have up : 0 ≤ 1 - t := by linarith
  have poly : 0 ≤ forwardPoly s t i := by
    obtain ⟨e0, e1⟩ := forwardPoly_eq_gap s t
    fin_cases i
    · rw [Fin.zero_eta, e0]
      exact mul_nonneg gap (mul_nonneg up (b0.le.trans (forward0Quotient_ge hs hst ht)))
    · rw [Fin.mk_one, e1]
      exact mul_nonneg gap (mul_nonneg up (b1.le.trans (forward1Quotient_ge hs hst ht)))
  have e := congrFun (loadD_smul_tqForward s t) i
  rw [Pi.smul_apply, smul_eq_mul] at e
  rw [← e] at poly
  exact (mul_nonneg_iff_of_pos_left (loadD_pos s)).mp poly

/-- The reverse differences for `tqField` are nonnegative on `-3/4 ≤ s ≤ t ≤ 3/4`. -/
theorem tqReverse_nonneg {s t : ℝ} (hs : -3 / 4 ≤ s) (hst : s ≤ t) (ht : t ≤ 3 / 4)
    (i : Fin 2) : 0 ≤ tqReverse tqField s t i := by
  obtain ⟨-, -, -, -, -, -, p0, p1, -⟩ := bounds_pos
  have b0 : (0 : ℝ) < reverse0QuotientBoundF4 := by exact_mod_cast p0
  have b1 : (0 : ℝ) < reverse1QuotientBoundF2 := by exact_mod_cast p1
  have gap : 0 ≤ t - s := by linarith
  have low : 0 ≤ 1 + s := by linarith
  have poly : 0 ≤ reversePoly s t i := by
    obtain ⟨e0, e1⟩ := reversePoly_eq_gap s t
    fin_cases i
    · rw [Fin.zero_eta, e0]
      exact mul_nonneg gap (mul_nonneg low (b0.le.trans (reverse0Quotient_ge hs hst ht)))
    · rw [Fin.mk_one, e1]
      exact mul_nonneg gap (mul_nonneg low (b1.le.trans (reverse1Quotient_ge hs hst ht)))
  have e := congrFun (loadD_smul_tqReverse s t) i
  rw [Pi.smul_apply, smul_eq_mul] at e
  rw [← e] at poly
  exact (mul_nonneg_iff_of_pos_left (loadD_pos t)).mp poly

/-! ## Frame vectors -/

theorem tqVec_cross (s t : ℝ) (i j : Fin 2) :
    tqVec s i ⬝ᵥ (gram s t *ᵥ tqVec t j) = tqCross s t i j := by
  fin_cases i <;> fin_cases j <;>
  simp [tqVec, tqCross, tqFrame, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two,
    transpose_apply] <;> ring

theorem tqVec_forward (k : ℝ → Fin 2 → ℝ) (s t : ℝ) (i : Fin 2) :
    tqVec t i ⬝ᵥ (gram t t *ᵥ k t - (gram s t)ᵀ *ᵥ k s) = tqForward k s t i := by
  fin_cases i <;> simp [tqVec, tqForward, tqFrame, mulVec, dotProduct, Fin.sum_univ_two,
    transpose_apply]

theorem tqVec_reverse (k : ℝ → Fin 2 → ℝ) (s t : ℝ) (i : Fin 2) :
    tqVec s i ⬝ᵥ (gram s s *ᵥ k s - gram s t *ᵥ k t) = tqReverse k s t i := by
  fin_cases i <;> simp [tqVec, tqReverse, tqFrame, mulVec, dotProduct, Fin.sum_univ_two,
    transpose_apply]

theorem tqVec_orthogonal (a : ℝ) : tqVec a 0 ⬝ᵥ (gram a a *ᵥ tqVec a 1) = 0 :=
  tqU_gram_tqV a

/-- For `-3/4 ≤ a ≤ 3/4`, both frame vectors have positive `gram a a`-forms. -/
theorem tqVec_pos {a : ℝ} (ha : -3 / 4 ≤ a) (ha' : a ≤ 3 / 4) (i : Fin 2) :
    0 < tqVec a i ⬝ᵥ (gram a a *ᵥ tqVec a i) := by
  obtain ⟨-, -, -, -, -, -, -, -, pk, -⟩ := bounds_pos
  have k : (0 : ℝ) < rowEval (Rat.castHom ℝ) frameUK a :=
    lt_of_lt_of_le (by exact_mod_cast pk) (frameUK_ge ha ha')
  have sq : 0 < 1 - a ^ 2 := by nlinarith
  fin_cases i
  · change 0 < tqU a ⬝ᵥ (gram a a *ᵥ tqU a)
    rw [tqU_gram_tqU]
    positivity
  · change 0 < tqV a ⬝ᵥ (gram a a *ᵥ tqV a)
    rw [tqV_gram_tqV]
    have := loadD_pos a
    positivity

/-! ## Controls -/

/-- The quotient `cross01Quotient` of the data at `(19/25, 19/25)` is
`-30451026338493688530644759747 / 12572854757308959960937500000000000`. -/
theorem cross01_diagonal_neg :
    eval cross01Quotient (19 / 25) (19 / 25) =
      -30451026338493688530644759747 / 12572854757308959960937500000000000 := by
  have h : evalRat cross01Quotient (19 / 25) (19 / 25) =
      -30451026338493688530644759747 / 12572854757308959960937500000000000 := by
    decide +kernel
  have c := eval_ratCast cross01Quotient (19 / 25) (19 / 25)
  push_cast at c
  rw [c, h]
  push_cast
  ring

/-- For these frames, the cross entry `(0, 1)` at the pair `(19/25, 761/1000)` is negative. -/
theorem tqCross_01_neg : tqCross (19 / 25) (761 / 1000) 0 1 < 0 := by
  have h : evalRat cross01Quotient (19 / 25) (761 / 1000) < 0 := by decide +kernel
  have c := eval_ratCast cross01Quotient (19 / 25) (761 / 1000)
  push_cast at c
  have q : eval cross01Quotient (19 / 25) (761 / 1000) < 0 := by
    rw [c]
    exact_mod_cast h
  rw [tqCross_01_eq]
  have pos : (0 : ℝ) < (1 + 19 / 25) * (1 - 761 / 1000) := by norm_num
  have g : (0 : ℝ) < 761 / 1000 - 19 / 25 := by norm_num
  exact mul_neg_of_pos_of_neg pos (mul_neg_of_pos_of_neg g q)

end Max.SimplexBernsteinDiamondThreeQuarters

/-- info: 'Max.SimplexBernsteinDiamondThreeQuarters.tqU_gram_tqV' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondThreeQuarters.tqU_gram_tqV

/-- info: 'Max.SimplexBernsteinDiamondThreeQuarters.tqCross_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondThreeQuarters.tqCross_nonneg

/-- info: 'Max.SimplexBernsteinDiamondThreeQuarters.tqForward_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondThreeQuarters.tqForward_nonneg

/-- info: 'Max.SimplexBernsteinDiamondThreeQuarters.tqReverse_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondThreeQuarters.tqReverse_nonneg

/-- info: 'Max.SimplexBernsteinDiamondThreeQuarters.tqVec_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondThreeQuarters.tqVec_pos

/-- info: 'Max.SimplexBernsteinDiamondThreeQuarters.load_eq_tqField' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondThreeQuarters.load_eq_tqField

/-- info: 'Max.SimplexBernsteinDiamondThreeQuarters.cross01_diagonal_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondThreeQuarters.cross01_diagonal_neg

/-- info: 'Max.SimplexBernsteinDiamondThreeQuarters.tqCross_01_neg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinDiamondThreeQuarters.tqCross_01_neg
