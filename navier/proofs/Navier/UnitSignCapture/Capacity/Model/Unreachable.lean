import Navier.UnitSignCapture.Capacity.Model.Verify
import Navier.UnitSignCapture.Bracket
import Navier.UnitSignCapture.Weighted

/-! The width refusal is unreachable. Every coefficient the kernel loads is an `i128`, every
scale and point coordinate a `u64` (the weighted scale an `i128`), and every stage runs only
after the caps it needs: coefficient counts and the product degree before the identity, depth
and index range before a leaf, the term count before the terms. Within these the intermediates
are at most `2^2082` (leaf), `2^424` (product), `2^191` (`k p`), `2^2181` (point and end values),
and `2^730` (weighted product) in absolute value, inside the word range `|x| < 2^2240`. So no
entry point returns `WidthCap`, for any input: `verify_unit_sign_no_width` (A1),
`refute_unit_sign_no_width` and `refute_unit_sign_bracket_no_width` (A1r),
`verify_weighted_unit_sign_no_width` (A1w), and their conjunction
`refusals_name_limits_or_checks` (A9). -/

namespace Navier.UnitSignCapture.Capacity

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial
  Navier.Semantics.UnitSign

set_option autoImplicit false

-- The word bound `2^2240` is evaluated by the arithmetic tactics.
set_option exponentiation.threshold 2300

theorem wordRange_of_le {e : ℕ} (he : e ≤ 2239) : ∀ x : ℤ, |x| ≤ 2 ^ e → WordRange x :=
  fun _ hx => wordRange_of_abs he hx

/-- `check_shape` refuses only by `ClaimShape`. -/
theorem check_shape_no_width (claim : kernel.UnitSignClaim) (left right : Usize)
    (root : Slice I128) :
    kernel.check_shape claim left right root ⦃ r => ∀ stage, r ≠ .Err (.WidthCap stage) ⦄ := by
  unfold kernel.check_shape
  obtain ⟨b, call⟩ : ∃ b : Bool, (if Slice.len root = 1#usize then
      (do let i1 ← Slice.index_usize root 0#usize; ok (i1 != 0#i128)) else ok false) = ok b := by
    by_cases one : Slice.len root = 1#usize
    · rw [if_pos one]
      have length : root.val.length = 1 := by
        have := congrArg UScalar.val one
        rwa [Slice.len_val] at this
      obtain ⟨x, read, _⟩ := spec_imp_exists
        (Slice.index_usize_spec root 0#usize (by simp [Slice.length, length]))
      exact ⟨x != 0#i128, by simp [read]⟩
    · exact ⟨false, by simp [one]⟩
  dsimp only
  rw [call, bind_tc_ok]
  match claim with
  | .Nonnegative => simp
  | .Positive => dsimp only; split_ifs <;> simp
  | .FirstContact => dsimp only; split_ifs <;> simp

/-- Loaded words of an `i128` slice are at most `2^127` in absolute value and vanish from the
slice length on. -/
theorem loaded_bounds {s : Slice I128} {w : Words} (same : ∀ k, coef w k = sliceCoef s k) :
    (∀ k, |coef w k| ≤ 2 ^ 127) ∧ ∀ k, s.length ≤ k → coef w k = 0 :=
  ⟨fun k => by rw [same]; exact abs_sliceCoef s k, fun k hk => by rw [same, sliceCoef_ge s hk]⟩

/-- A1, leaf form: `verify_unit_sign` never refuses with `WidthCap`, for any claim, polynomial
and certificate. -/
theorem verify_unit_sign_no_width (claim : kernel.UnitSignClaim) (p : Slice I128)
    (cert : kernel.UnitSignCertificate) (stage : kernel.UnitSignStage) :
    kernel.verify_unit_sign claim p cert ≠ ok (.Err (.WidthCap stage)) := by
  unfold kernel.verify_unit_sign
  obtain ⟨r, shapeCall, shapeNoWidth⟩ := spec_imp_exists
    (check_shape_no_width claim cert.left_order cert.right_order cert.root)
  rw [shapeCall, bind_tc_ok]
  cases r with
  | Err e =>
    simp only [ne_eq, Result.ok.injEq, core.result.Result.Err.injEq]
    intro h
    exact shapeNoWidth stage (by rw [h])
  | Ok accepted =>
  simp only
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec p)
  rw [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some pw =>
  obtain ⟨fitsP, sameP, _⟩ := loadPost
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec cert.root)
  simp only [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some rootw =>
  obtain ⟨fitsR, sameR, _⟩ := loadPost
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec cert.factor)
  simp only [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some factorw =>
  obtain ⟨fitsF, sameF, canonF⟩ := loadPost
  simp only
  by_cases zeroScale : cert.scale = 0#u64
  · simp [zeroScale]
  rw [if_neg zeroScale]
  obtain ⟨rootDeg, rootDegCall, rootDegVal⟩ := spec_imp_exists
    (formal_degree_spec (Slice.len cert.root))
  obtain ⟨deg, degCall, degVal⟩ := spec_imp_exists (formal_degree_spec (Slice.len cert.factor))
  rw [Slice.len_val] at rootDegVal degVal
  simp only [rootDegCall, degCall, bind_tc_ok]
  by_cases leftBig : cert.left_order > kernel.UNIT_SIGN_MAX_DEGREE
  · simp [leftBig]
  rw [if_neg leftBig]
  by_cases rightBig : cert.right_order > kernel.UNIT_SIGN_MAX_DEGREE
  · simp [rightBig]
  rw [if_neg rightBig]
  have leftLe : cert.left_order.val ≤ 32 := by
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE cert.left_order).not.1 leftBig
    rw [max_degree_val] at this
    omega
  have rightLe : cert.right_order.val ≤ 32 := by
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE cert.right_order).not.1 rightBig
    rw [max_degree_val] at this
    omega
  have rootDegLe : rootDeg.val ≤ 32 := by
    have : cert.root.val.length ≤ 33 := fitsR
    omega
  have degLe : deg.val ≤ 32 := by
    have : cert.factor.val.length ≤ 33 := fitsF
    omega
  obtain ⟨i2, c2, v2⟩ := spec_imp_exists
    (Usize.add_spec (x := cert.left_order) (y := cert.right_order) (by scalar_tac))
  obtain ⟨i3, c3, v3⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := rootDeg) (by scalar_tac))
  obtain ⟨i4, c4, v4⟩ := spec_imp_exists (Usize.add_spec (x := i2) (y := i3) (by scalar_tac))
  obtain ⟨i5, c5, v5⟩ := spec_imp_exists (Usize.add_spec (x := i4) (y := deg) (by scalar_tac))
  simp only [c2, c3, c4, c5, bind_tc_ok]
  by_cases total : i5 > kernel.UNIT_SIGN_MAX_DEGREE
  · simp [total]
  rw [if_neg total]
  have degree : cert.left_order.val + cert.right_order.val + 2 * rootDeg.val + deg.val ≤ 32 := by
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE i5).not.1 total
    rw [max_degree_val] at this
    scalar_tac
  simp only [word_from_u64_eq, bind_tc_ok]
  obtain ⟨pBound, -⟩ := loaded_bounds sameP
  obtain ⟨rootBound, rootHigh⟩ := loaded_bounds sameR
  obtain ⟨factorBound, factorHigh⟩ := loaded_bounds sameF
  -- `k p`
  have zeroCoef : ∀ i < 33, coef (Array.repeat 33#usize kernel.ZERO) i = (fun _ => (0 : ℤ)) i :=
    fun i _ => coef_repeat i
  have scaledFits : StepFits WordRange (coef pw) (wval (ofU64 cert.scale)) (wval kernel.ZERO)
      (wval kernel.ZERO) (coef (Array.repeat 33#usize kernel.ZERO)) := by
    rw [stepFits_congr WordRange _ _ _ (fun _ _ => rfl) zeroCoef, wval_ZERO]
    refine scaled_caps (wordRange_of_le (by norm_num)) pBound ?_
    rw [wval_ofU64, abs_of_nonneg (Int.natCast_nonneg _)]
    have kb := cert.scale.hmax
    have : cert.scale.val < 2 ^ 64 := by change cert.scale.val < 2 ^ 64 at kb; exact kb
    exact_mod_cast this.le
  obtain ⟨scaled, scaledCall, -, -⟩ := step_some scaledFits
  rw [scaledCall, bind_tc_ok]
  -- the product
  have productFits : ProductFits WordRange (coef rootw) (coef factorw) cert.left_order.val
      cert.right_order.val :=
    product_caps (wordRange_of_le (by norm_num)) rootBound factorBound
      (ds := rootDeg.val) (dh := deg.val) (fun i hi => rootHigh i (by omega))
      (fun i hi => factorHigh i (by omega)) degree
  obtain ⟨o, productCall, productPost⟩ := spec_imp_exists
    (product_result rootw factorw cert.left_order cert.right_order)
  cases o with
  | none => exact absurd productFits productPost
  | some certified =>
  simp only [productCall, bind_tc_ok]
  obtain ⟨o, differenceCall, -⟩ := spec_imp_exists (first_difference_spec scaled certified)
  simp only [differenceCall, bind_tc_ok]
  cases o with
  | some coefficient => simp
  | none =>
  obtain ⟨r, leavesCall, ⟨-, widthPost⟩⟩ := spec_imp_exists
    (check_leaves_result factorw deg cert.leaves (by omega) canonF)
  simp only [leavesCall, bind_tc_ok]
  cases r with
  | Ok _ => simp
  | Err e =>
  simp only [ne_eq, Result.ok.injEq, core.result.Result.Err.injEq]
  intro width
  subst width
  obtain ⟨l, -, depthLe, indexLt, bad⟩ := widthPost stage rfl
  apply bad
  exact leaf_caps (wordRange_of_le (by norm_num)) degLe depthLe (Int.natCast_nonneg _)
    (by exact_mod_cast indexLt) (fun j _ => factorBound j)

/-! The point refuters (A1r). -/

/-- Under `HornerFits WordRange` of the stored coefficients, `homogeneous_value` returns a value
for `degree.val < 33`. -/
theorem homogeneous_value_some (poly : Words) (degree : Usize) (x y : kernel.Word)
    (inside : degree.val < 33)
    (fits : HornerFits WordRange (coef poly) degree.val (wval x) (wval y)) :
    ∃ v, kernel.homogeneous_value poly degree x y = ok (some v) := by
  unfold kernel.homogeneous_value
  rw [read_word poly degree inside, bind_tc_ok]
  suffices h : kernel.homogeneous_value_loop poly x y (wordAt poly degree.val) kernel.ONE degree
      ⦃ o => ∃ v, o = some v ⦄ by
    obtain ⟨o, call, v, rfl⟩ := spec_imp_exists h
    exact ⟨v, call⟩
  unfold kernel.homogeneous_value_loop
  set n := degree.val with hn
  apply loop.spec_decr_nat
    (measure := fun state : kernel.Word × kernel.Word × Usize => state.2.2.val)
    (inv := fun state : kernel.Word × kernel.Word × Usize => state.2.2.val ≤ n ∧
      wval state.2.1 = wval y ^ (n - state.2.2.val) ∧
      wval state.1 = hornerValue (coef poly) n (wval x) (wval y) (n - state.2.2.val))
  · rintro ⟨value, weight, j⟩ ⟨bounded, weightIs, valueIs⟩
    dsimp only at bounded weightIs valueIs
    simp only [kernel.homogeneous_value_loop.body, word_mul_eq, word_add_eq]
    by_cases running : j > 0#usize
    · rw [if_pos running]
      have positive : 0 < j.val := by scalar_tac
      obtain ⟨previous, previousCall, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
      have previousIs : previous.val + 1 = j.val := by scalar_tac
      simp only [previousCall, bind_tc_ok]
      set r := n - j.val with hr
      have rLt : r < n := by omega
      obtain ⟨f1, f2, f3, f4⟩ := fits r rLt
      cases weightCall : mulW weight y with
      | none =>
        exfalso
        apply mul_none weightCall
        rw [weightIs, ← pow_succ]
        exact f1
      | some nextWeight =>
      have nextWeightIs : wval nextWeight = wval y ^ (r + 1) := by
        rw [mul_some weightCall, weightIs, pow_succ]
      cases keptCall : mulW value x with
      | none =>
        exfalso
        apply mul_none keptCall
        rw [valueIs]
        exact f2
      | some kept =>
      simp only [read_word poly previous (by omega), bind_tc_ok]
      have coefIs : wval (wordAt poly previous.val) = coef poly (n - (r + 1)) := by
        rw [show n - (r + 1) = previous.val by omega]
        rfl
      cases addedCall : mulW (wordAt poly previous.val) nextWeight with
      | none =>
        exfalso
        apply mul_none addedCall
        rw [coefIs, nextWeightIs]
        exact f3
      | some added =>
      cases sumCall : addW kept added with
      | none =>
        exfalso
        apply add_none sumCall
        rw [mul_some keptCall, mul_some addedCall, valueIs, coefIs, nextWeightIs]
        exact f4
      | some sum =>
      simp only [sumCall, spec_ok]
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [show n - previous.val = r + 1 by omega]
        exact nextWeightIs
      · rw [show n - previous.val = r + 1 by omega, add_some sumCall, mul_some keptCall,
          mul_some addedCall, valueIs, coefIs, nextWeightIs]
        rfl
    · rw [if_neg running]
      simp
  · refine ⟨le_rfl, by rw [← hn, Nat.sub_self, pow_zero, wval_ONE], ?_⟩
    rw [← hn, Nat.sub_self]
    rfl

theorem abs_u64 (x : U64) : |(wval (ofU64 x))| ≤ 2 ^ 64 := by
  rw [wval_ofU64, abs_of_nonneg (Int.natCast_nonneg _)]
  have xb := x.hmax
  have : x.val < 2 ^ 64 := by change x.val < 2 ^ 64 at xb; exact xb
  exact_mod_cast this.le

/-- A1r: `refute_unit_sign` never refuses with `WidthCap`, for any claim, polynomial and
point. -/
theorem refute_unit_sign_no_width (claim : kernel.UnitSignClaim) (p : Slice I128)
    (point : kernel.UnitPoint) :
    kernel.refute_unit_sign claim p point ≠ ok (.Err .WidthCap) := by
  unfold kernel.refute_unit_sign
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec p)
  rw [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some pw =>
  obtain ⟨fits, same, canon⟩ := loadPost
  simp only
  by_cases zero : point.denominator = 0#u64
  · simp [zero]
  rw [if_neg zero]
  by_cases above : point.numerator > point.denominator
  · simp [above]
  rw [if_neg above]
  obtain ⟨degree, degreeCall, degreeVal⟩ := spec_imp_exists (formal_degree_spec (Slice.len p))
  rw [Slice.len_val] at degreeVal
  have degreeLe : degree.val < 33 := by
    have : p.val.length ≤ 33 := fits
    have : p.length = p.val.length := rfl
    omega
  simp only [word_from_u64_eq, degreeCall, bind_tc_ok]
  obtain ⟨pBound, -⟩ := loaded_bounds same
  have horner : HornerFits WordRange (coef pw) degree.val (wval (ofU64 point.numerator))
      (wval (ofU64 point.denominator)) :=
    horner_caps (wordRange_of_le (by norm_num)) (by omega) pBound (abs_u64 _) (abs_u64 _)
  obtain ⟨v, valueCall⟩ := homogeneous_value_some pw degree _ _ degreeLe horner
  rw [valueCall, bind_tc_ok]
  obtain ⟨b, call⟩ : ∃ b, kernel.violates claim v (decide (point.numerator < point.denominator)) =
      ok b := by
    unfold kernel.violates
    cases claim with
    | Nonnegative => exact ⟨_, word_is_negative_eq v⟩
    | Positive =>
      rw [word_is_positive_eq, bind_tc_ok]
      exact ⟨_, rfl⟩
    | FirstContact =>
      by_cases before : point.numerator < point.denominator
      · rw [decide_eq_true before]
        simp only [↓reduceIte, word_is_positive_eq, bind_tc_ok]
        exact ⟨_, rfl⟩
      · rw [decide_eq_false before]
        simp only [Bool.false_eq_true, ↓reduceIte, word_is_zero_eq, bind_tc_ok]
        exact ⟨_, rfl⟩
  simp only [call, bind_tc_ok]
  cases b <;> simp

theorem abs_u64_mul (x y : U64) : |wval (ofU64 x) * wval (ofU64 y)| ≤ 2 ^ 128 := by
  rw [abs_mul]
  calc |wval (ofU64 x)| * |wval (ofU64 y)| ≤ 2 ^ 64 * 2 ^ 64 := by
        gcongr
        · exact abs_u64 x
        · exact abs_u64 y
    _ = 2 ^ 128 := by norm_num

/-- A1r, bracket: `refute_unit_sign_bracket` never refuses with `WidthCap`, at any stage (the end
comparison, `k p`, `f g`, and the values at both ends), for any claim, polynomial and
bracket. -/
theorem refute_unit_sign_bracket_no_width (claim : kernel.UnitBracketClaim) (p : Slice I128)
    (bracket : kernel.UnitSignBracket) (stage : kernel.UnitBracketStage) :
    kernel.refute_unit_sign_bracket claim p bracket ≠ ok (.Err (.WidthCap stage)) := by
  unfold kernel.refute_unit_sign_bracket
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec p)
  rw [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some pw =>
  obtain ⟨_, sameP, _⟩ := loadPost
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec bracket.divisor)
  simp only [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some fw =>
  obtain ⟨fitsF, sameF, _⟩ := loadPost
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec bracket.cofactor)
  simp only [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some gw =>
  obtain ⟨fitsG, sameG, _⟩ := loadPost
  simp only
  by_cases zeroScale : bracket.scale = 0#u64
  · simp [zeroScale]
  rw [if_neg zeroScale]
  obtain ⟨deg, degCall, degVal⟩ := spec_imp_exists
    (formal_degree_spec (Slice.len bracket.divisor))
  obtain ⟨cdeg, cdegCall, cdegVal⟩ := spec_imp_exists
    (formal_degree_spec (Slice.len bracket.cofactor))
  rw [Slice.len_val] at degVal cdegVal
  simp only [degCall, cdegCall, bind_tc_ok]
  have degLe : deg.val ≤ 32 := by
    have : bracket.divisor.val.length ≤ 33 := fitsF
    omega
  have cdegLe : cdeg.val ≤ 32 := by
    have : bracket.cofactor.val.length ≤ 33 := fitsG
    omega
  obtain ⟨total, totalCall, totalVal⟩ := spec_imp_exists
    (Usize.add_spec (x := deg) (y := cdeg) (by scalar_tac))
  simp only [totalCall, bind_tc_ok]
  by_cases big : total > kernel.UNIT_SIGN_MAX_DEGREE
  · simp [big]
  rw [if_neg big]
  have degree : deg.val + cdeg.val ≤ 32 := by
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE total).not.1 big
    rw [max_degree_val] at this
    scalar_tac
  obtain ⟨lowOk, lowCall, -⟩ := in_unit_interval_spec bracket.low
  rw [lowCall, bind_tc_ok]
  cases lowOk with
  | false => simp
  | true =>
  obtain ⟨highOk, highCall, -⟩ := in_unit_interval_spec bracket.high
  simp only [↓reduceIte, highCall, bind_tc_ok]
  cases highOk with
  | false => simp
  | true =>
  simp only [↓reduceIte, word_from_u64_eq, bind_tc_ok, word_mul_eq]
  cases leftCall : mulW (ofU64 bracket.low.numerator) (ofU64 bracket.high.denominator) with
  | none =>
    exfalso
    exact mul_none leftCall (wordRange_of_abs (by norm_num) (abs_u64_mul _ _))
  | some left =>
  cases rightCall : mulW (ofU64 bracket.high.numerator) (ofU64 bracket.low.denominator) with
  | none =>
    exfalso
    exact mul_none rightCall (wordRange_of_abs (by norm_num) (abs_u64_mul _ _))
  | some right =>
  simp only [word_lt_eq, bind_tc_ok]
  cases ordered : ltW left right with
  | false => simp
  | true =>
  simp only [↓reduceIte]
  obtain ⟨pBound, -⟩ := loaded_bounds sameP
  obtain ⟨fBound, fHigh⟩ := loaded_bounds sameF
  obtain ⟨gBound, gHigh⟩ := loaded_bounds sameG
  have zeroCoef : ∀ i < 33, coef (Array.repeat 33#usize kernel.ZERO) i = (fun _ => (0 : ℤ)) i :=
    fun i _ => coef_repeat i
  have scaledFits : StepFits WordRange (coef pw) (wval (ofU64 bracket.scale)) (wval kernel.ZERO)
      (wval kernel.ZERO) (coef (Array.repeat 33#usize kernel.ZERO)) := by
    rw [stepFits_congr WordRange _ _ _ (fun _ _ => rfl) zeroCoef, wval_ZERO]
    exact scaled_caps (wordRange_of_le (by norm_num)) pBound (abs_u64 _)
  obtain ⟨scaled, scaledCall, -, -⟩ := step_some scaledFits
  rw [scaledCall, bind_tc_ok]
  have convolveFits : ConvolveFits WordRange (coef fw) (coef gw) :=
    convolveFits_of_le (wordRange_of_le (e := 261) (by norm_num)) fBound gBound
      (dl := deg.val) (dr := cdeg.val) (fun i hi => fHigh i (by omega))
      (fun i hi => gHigh i (by omega)) degree (by norm_num)
  obtain ⟨o, productCall, productPost⟩ := spec_imp_exists (convolve_result fw gw)
  cases o with
  | none => exact absurd convolveFits productPost
  | some factored =>
  simp only [productCall, bind_tc_ok]
  obtain ⟨o, differenceCall, -⟩ := spec_imp_exists (first_difference_spec scaled factored)
  simp only [differenceCall, bind_tc_ok]
  cases o with
  | some coefficient => simp
  | none =>
  have inside : deg.val < 33 := by omega
  obtain ⟨lowValue, lowValueCall⟩ := homogeneous_value_some fw deg
    (ofU64 bracket.low.numerator) (ofU64 bracket.low.denominator) inside
    (horner_caps (wordRange_of_le (by norm_num)) degLe fBound (abs_u64 _) (abs_u64 _))
  obtain ⟨highValue, highValueCall⟩ := homogeneous_value_some fw deg
    (ofU64 bracket.high.numerator) (ofU64 bracket.high.denominator) inside
    (horner_caps (wordRange_of_le (by norm_num)) degLe fBound (abs_u64 _) (abs_u64 _))
  simp only [lowValueCall, highValueCall, bind_tc_ok]
  obtain ⟨b, signsCall⟩ : ∃ b, kernel.opposite_signs lowValue highValue = ok b := by
    unfold kernel.opposite_signs
    simp only [word_is_negative_eq, word_is_positive_eq, bind_tc_ok]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  simp only [signsCall, bind_tc_ok]
  cases b <;> simp

/-! The weighted form (A1w). -/

/-- `degree_of` returns a degree at most 32 above which the padded coefficients vanish. -/
theorem degree_of_support (poly : Array I128 33#usize) :
    kernel.degree_of poly ⦃ d => d.val ≤ 32 ∧ ∀ j, d.val < j → arrayCoef poly j = 0 ⦄ := by
  unfold kernel.degree_of kernel.degree_of_loop
  apply loop.spec_decr_nat
    (measure := fun state : Usize × Usize => 33 - state.2.val)
    (inv := fun state : Usize × Usize => state.2.val ≤ 33 ∧ state.1.val ≤ 32 ∧
      ∀ j, state.1.val < j → j < state.2.val → arrayCoef poly j = 0)
  · rintro ⟨degree, k⟩ ⟨bounded, small, zero⟩
    dsimp only at bounded small zero
    simp only [kernel.degree_of_loop.body, N_eq]
    by_cases running : k < 33#usize
    · rw [if_pos running]
      have inside : k.val < 33 := by scalar_tac
      obtain ⟨x, read, xIs⟩ := spec_imp_exists
        (Array.index_usize_spec poly k (by simp; exact inside))
      simp only [read, bind_tc_ok]
      have xCoef : arrayCoef poly k.val = x.val := by
        have bound : k.val < poly.val.length := by rw [poly.length_eq]; exact inside
        rw [arrayCoef, List.getElem?_eq_getElem bound, xIs]
        rfl
      by_cases nonzero : x != 0#i128
      · rw [if_pos nonzero, bind_tc_ok]
        obtain ⟨m, mCall, mLeft, mRight, _⟩ := larger_spec degree k
        obtain ⟨next, nextCall, _⟩ := spec_imp_exists
          (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have nextIs : next.val = k.val + 1 := by scalar_tac
        simp only [mCall, nextCall, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, by omega, fun j h1 h2 => zero j (by omega) (by omega)⟩, by omega⟩
      · rw [if_neg nonzero, bind_tc_ok]
        have xZero : x.val = 0 := by
          have := not_not.mp (mt bne_iff_ne.mpr nonzero)
          rw [this]
          rfl
        obtain ⟨m, mCall, mLeft, mRight, mIs⟩ := larger_spec degree 0#usize
        obtain ⟨next, nextCall, _⟩ := spec_imp_exists
          (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have nextIs : next.val = k.val + 1 := by scalar_tac
        simp only [mCall, nextCall, bind_tc_ok, spec_ok]
        have mEq : m.val = degree.val := by
          rcases mIs with h | h
          · exact h
          · have : (0#usize : Usize).val = 0 := rfl
            omega
        refine ⟨⟨by omega, by omega, fun j h1 h2 => ?_⟩, by omega⟩
        rcases Nat.lt_or_ge j k.val with lt | ge
        · exact zero j (by omega) lt
        · rw [show j = k.val by omega, xCoef, xZero]
    · rw [if_neg running]
      simp only [spec_ok]
      have finished : k.val = 33 := by scalar_tac
      refine ⟨small, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j 33 with lt | ge
      · exact zero j hj (by omega)
      · have bound : poly.val.length ≤ j := by rw [poly.length_eq]; simpa using ge
        rw [arrayCoef, List.getElem?_eq_none bound]
        rfl
  · exact ⟨by simp, by simp, fun j _ h => by simp at h⟩

/-- Each term's degree bound in `check_terms`: its square vanishes above some `dF` with
`2 dF` plus the multiplier's orders at most the returned bound. -/
def TermBound (bound : ℕ) (term : kernel.UnitSquareTerm) : Prop :=
  ∃ dF : ℕ, (∀ j, dF < j → arrayCoef term.square j = 0) ∧
    ∀ left right : Usize, kernel.left_order_of term.multiplier = ok left →
      kernel.right_order_of term.multiplier = ok right → 2 * dF + left.val + right.val ≤ bound

/-- `check_terms` refuses only by `TermCount` and `Weight`; on success there are at most 256
terms and each satisfies `TermBound` at the returned bound. -/
theorem check_terms_bound (terms : Slice kernel.UnitSquareTerm) :
    kernel.check_terms terms ⦃ r => match r with
      | .Ok d => d.val ≤ 66 ∧ terms.length ≤ 256 ∧ ∀ i (inside : i < terms.val.length),
          TermBound d.val (terms.val[i]'inside)
      | .Err e => ∀ stage, e ≠ .WidthCap stage ⦄ := by
  unfold kernel.check_terms
  by_cases many : Slice.len terms > kernel.UNIT_SIGN_MAX_TERMS
  · simp [many]
  rw [if_neg many]
  have count : terms.length ≤ 256 := by
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_TERMS (Slice.len terms)).not.1 many
    rw [Slice.len_val] at this
    have terms256 : kernel.UNIT_SIGN_MAX_TERMS.val = 256 := by
      unfold kernel.UNIT_SIGN_MAX_TERMS
      rfl
    rw [terms256] at this
    omega
  unfold kernel.check_terms_loop
  apply loop.spec_decr_nat
    (measure := fun state : Usize × Usize => terms.length - state.2.val)
    (inv := fun state : Usize × Usize => state.2.val ≤ terms.length ∧ state.1.val ≤ 66 ∧
      ∀ i (inside : i < terms.val.length), i < state.2.val →
        TermBound state.1.val (terms.val[i]'inside))
  · rintro ⟨degree, i⟩ ⟨bounded, small, terms'⟩
    dsimp only at bounded small terms'
    simp only [kernel.check_terms_loop.body]
    by_cases running : i < Slice.len terms
    · rw [if_pos running]
      have below : i.val < terms.length := by
        have := (UScalar.lt_equiv i (Slice.len terms)).1 running
        rwa [Slice.len_val] at this
      obtain ⟨term, read, termIs⟩ := spec_imp_exists (Slice.index_usize_spec terms i below)
      simp only [read, bind_tc_ok]
      by_cases negative : term.weight < 0#i128
      · simp [negative]
      rw [if_neg negative]
      obtain ⟨left, right, leftCall, rightCall, leftLe, rightLe⟩ := orders_spec term.multiplier
      simp only [leftCall, rightCall, bind_tc_ok]
      obtain ⟨d, degreeCall, degreeLe, support⟩ := spec_imp_exists (degree_of_support term.square)
      obtain ⟨twice, twiceCall, twiceVal⟩ := spec_imp_exists
        (Usize.mul_spec (x := 2#usize) (y := d) (by scalar_tac))
      obtain ⟨plusLeft, plusLeftCall, plusLeftVal⟩ := spec_imp_exists
        (Usize.add_spec (x := twice) (y := left) (by scalar_tac))
      obtain ⟨plusRight, plusRightCall, plusRightVal⟩ := spec_imp_exists
        (Usize.add_spec (x := plusLeft) (y := right) (by scalar_tac))
      have termIs' : plusRight.val = 2 * d.val + left.val + right.val := by scalar_tac
      have termLe : plusRight.val ≤ 66 := by omega
      obtain ⟨m, mCall, mLeft, mRight, mIs⟩ := larger_spec degree plusRight
      obtain ⟨next, nextCall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have nextIs : next.val = i.val + 1 := by scalar_tac
      simp only [degreeCall, twiceCall, plusLeftCall, plusRightCall, mCall, nextCall, bind_tc_ok,
        spec_ok]
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      intro j inside before
      by_cases last : j = i.val
      · subst last
        have same : terms.val[i.val]'inside = term := termIs.symm
        rw [same]
        refine ⟨d.val, support, fun left' right' l' r' => ?_⟩
        rw [leftCall] at l'
        rw [rightCall] at r'
        cases l'
        cases r'
        omega
      · obtain ⟨dF, sup, le⟩ := terms' j inside (by omega)
        exact ⟨dF, sup, fun l r hl hr => (le l r hl hr).trans mLeft⟩
    · rw [if_neg running]
      simp only [spec_ok]
      have finished : terms.length ≤ i.val := by
        have := (UScalar.lt_equiv i (Slice.len terms)).not.1 running
        rw [Slice.len_val] at this
        omega
      exact ⟨small, count, fun j inside => terms' j inside (by
        have : terms.length = terms.val.length := rfl
        omega)⟩
  · exact ⟨by simp, by simp, fun j _ h => by simp at h⟩

/-- The final coefficients of a certified product are bounded as its last power step. -/
theorem product_value_abs_le {root factor : ℕ → ℤ} {S H : ℤ} (hS : ∀ i, |root i| ≤ S)
    (hH : ∀ i, |factor i| ≤ H) (α β : ℕ) (k : ℕ) :
    |powAcc (rightOf root factor β) 0 1 α k| ≤ 2 ^ β * (33 * (33 * (S * S) * H)) := by
  have S0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  have sq : ∀ i, |squareOf root i| ≤ 33 * (S * S) := fun i => by
    have := convAcc_abs_le hS hS 33 i
    push_cast at this
    exact this
  have core : ∀ i, |coreOf root factor i| ≤ 33 * (33 * (S * S) * H) := fun i => by
    have := convAcc_abs_le sq hH 33 i
    push_cast at this
    exact this
  have right : ∀ i, |rightOf root factor β i| ≤ 2 ^ β * (33 * (33 * (S * S) * H)) :=
    fun i => powAcc_abs_le core (show |(1 : ℤ)| + |(-1 : ℤ)| ≤ 2 by norm_num) β i
  have := powAcc_abs_le right (show |(0 : ℤ)| + |(1 : ℤ)| ≤ 1 by norm_num) α k
  simpa using this

/-- A certified product vanishes above `α + β + 2 ds + dh`. -/
theorem product_value_high {root factor : ℕ → ℤ} {ds dh : ℕ} (hs : ∀ i, ds < i → root i = 0)
    (hh : ∀ i, dh < i → factor i = 0) (α β : ℕ) {k : ℕ} (above : α + β + 2 * ds + dh < k) :
    powAcc (rightOf root factor β) 0 1 α k = 0 := by
  have sqHigh : ∀ i, ds + ds < i → squareOf root i = 0 := fun i hi =>
    convAcc_high hs hs (by omega)
  have coreHigh : ∀ i, ds + ds + dh < i → coreOf root factor i = 0 := fun i hi =>
    convAcc_high sqHigh hh (by omega)
  have rightHigh : ∀ i, ds + ds + dh + β < i → rightOf root factor β i = 0 := fun i hi =>
    powAcc_high coreHigh (by omega)
  exact powAcc_high rightHigh (by omega)

theorem abs_arrayCoef (a : Array I128 33#usize) (k : ℕ) : |arrayCoef a k| ≤ 2 ^ 127 := by
  unfold arrayCoef
  exact abs_i128 _

theorem coef_single_word (x : kernel.Word) (k : ℕ) :
    coef ((Array.repeat 33#usize kernel.ZERO).set 0#usize x) k = if k = 0 then wval x else 0 := by
  rw [coef_set _ _ _ _ (by simp), coef_repeat]
  by_cases zero : k = 0
  · simp [zero]
  · simp [Ne.symm zero, zero]

/-- The term loop succeeds under the term bounds, with every coefficient of `R` at most `2^433`
in absolute value and none above the bound `D`. -/
theorem weighted_core_ok (offset : I128) (terms : Slice kernel.UnitSquareTerm) (D : ℕ)
    (hD : D ≤ 32) (count : terms.length ≤ 256)
    (each : ∀ i (inside : i < terms.val.length), TermBound D (terms.val[i]'inside)) :
    kernel.weighted_core offset terms ⦃ r => ∃ sum, r = .Ok sum ∧
      (∀ k, |coef sum k| ≤ 2 ^ 433) ∧ ∀ k, D < k → coef sum k = 0 ⦄ := by
  unfold kernel.weighted_core
  simp only [word_from_i128_eq, update_words _ 0#usize _ (by simp), bind_tc_ok]
  unfold kernel.weighted_core_loop
  apply loop.spec_decr_nat
    (measure := fun state : Words × Usize => terms.length - state.2.val)
    (inv := fun state : Words × Usize => state.2.val ≤ terms.length ∧
      (∀ k, |coef state.1 k| ≤ 2 ^ 127 + state.2.val * 2 ^ 424) ∧
      ∀ k, D < k → coef state.1 k = 0)
  · rintro ⟨sum, i⟩ ⟨bounded, sumBound, sumHigh⟩
    dsimp only at bounded sumBound sumHigh
    simp only [kernel.weighted_core_loop.body]
    by_cases running : i < Slice.len terms
    · rw [if_pos running]
      have below : i.val < terms.length := by
        have := (UScalar.lt_equiv i (Slice.len terms)).1 running
        rwa [Slice.len_val] at this
      obtain ⟨term, read, termIs⟩ := spec_imp_exists (Slice.index_usize_spec terms i below)
      have termBound : TermBound D term := by
        have := each i.val below
        have same : terms.val[i.val]'below = term := termIs.symm
        rwa [same] at this
      simp only [read, word_from_i128_eq, update_words _ 0#usize _ (by simp), bind_tc_ok]
      obtain ⟨left, right, leftCall, rightCall, leftLe, rightLe⟩ := orders_spec term.multiplier
      simp only [leftCall, rightCall, bind_tc_ok]
      obtain ⟨square, widenCall, squareIs, _⟩ := spec_imp_exists (widen_spec term.square)
      simp only [widenCall, bind_tc_ok]
      obtain ⟨dF, support, degreeLe⟩ := termBound
      have termDeg := degreeLe left right leftCall rightCall
      set weight := (Array.repeat 33#usize kernel.ZERO).set 0#usize (ofI128 term.weight)
        with hweight
      have weightIs : ∀ k, coef weight k = if k = 0 then term.weight.val else 0 := by
        intro k
        rw [hweight, coef_single_word, wval_ofI128]
      have squareBound : ∀ k, |coef square k| ≤ 2 ^ 127 := fun k => by
        rw [squareIs]
        exact abs_arrayCoef _ k
      have weightBound : ∀ k, |coef weight k| ≤ 2 ^ 127 := fun k => by
        rw [weightIs]
        split_ifs
        · exact abs_i128 _
        · simp
      have squareHigh : ∀ k, dF < k → coef square k = 0 := fun k hk => by
        rw [squareIs]
        exact support k hk
      have weightHigh : ∀ k, 0 < k → coef weight k = 0 := fun k hk => by
        rw [weightIs, if_neg (by omega)]
      have productFits : ProductFits WordRange (coef square) (coef weight) left.val right.val :=
        product_caps (wordRange_of_le (by norm_num)) squareBound weightBound
          (ds := dF) (dh := 0) squareHigh weightHigh (by omega)
      obtain ⟨o, productCall, productPost⟩ := spec_imp_exists
        (product_result square weight left right)
      cases o with
      | none => exact absurd productFits productPost
      | some value =>
      obtain ⟨-, valueIs, -⟩ := productPost
      rw [productCall, bind_tc_ok]
      have valueBound : ∀ k, |coef value k| ≤ 2 ^ 424 := by
        intro k
        rcases Nat.lt_or_ge k 33 with lt | ge
        · rw [valueIs k lt]
          refine (product_value_abs_le squareBound weightBound left.val right.val k).trans ?_
          have : (2 : ℤ) ^ right.val ≤ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) (by omega)
          calc (2 : ℤ) ^ right.val * (33 * (33 * (2 ^ 127 * 2 ^ 127) * 2 ^ 127))
              ≤ 2 ^ 32 * (33 * (33 * (2 ^ 127 * 2 ^ 127) * 2 ^ 127)) := by gcongr
            _ ≤ 2 ^ 424 := by norm_num
        · rw [coef_ge value ge]
          simp
      have valueHigh : ∀ k, D < k → coef value k = 0 := by
        intro k hk
        rcases Nat.lt_or_ge k 33 with lt | ge
        · rw [valueIs k lt]
          exact product_value_high squareHigh weightHigh left.val right.val (by omega)
        · exact coef_ge value ge
      have zeroCoef : ∀ k < 33, coef value k = coef value k := fun _ _ => rfl
      have stepFits : StepFits WordRange (coef sum) (wval kernel.ONE) (wval kernel.ZERO)
          (wval kernel.ONE) (coef value) := by
        rw [wval_ONE, wval_ZERO]
        refine ⟨Or.inl rfl, fun k _ => ?_⟩
        unfold SlotFits stepCoef
        simp only [zero_mul, one_mul, add_zero]
        have sb := sumBound k
        have vb := valueBound k
        have iLe : (i.val : ℤ) ≤ 256 := by
          have : i.val ≤ 256 := by omega
          exact_mod_cast this
        have sb' : |coef sum k| ≤ 2 ^ 433 := by
          refine sb.trans ?_
          calc (2 : ℤ) ^ 127 + i.val * 2 ^ 424 ≤ 2 ^ 127 + 256 * 2 ^ 424 := by gcongr
            _ ≤ 2 ^ 433 := by norm_num
        refine ⟨wordRange_zero, wordRange_of_abs (by norm_num) sb',
          wordRange_of_abs (e := 424) (by norm_num) vb,
          wordRange_of_abs (by norm_num) sb', wordRange_of_abs (e := 434) (by norm_num) ?_⟩
        calc |coef sum k + coef value k| ≤ |coef sum k| + |coef value k| := abs_add_le _ _
          _ ≤ 2 ^ 433 + 2 ^ 424 := add_le_add sb' vb
          _ ≤ 2 ^ 434 := by norm_num
      obtain ⟨next, nextCall, nextIs, -⟩ := step_some stepFits
      simp only [nextCall, bind_tc_ok]
      obtain ⟨nextI, nextICall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have nextIIs : nextI.val = i.val + 1 := by scalar_tac
      simp only [nextICall, bind_tc_ok, spec_ok]
      have nextCoef : ∀ k, coef next k = coef sum k + coef value k := by
        intro k
        rcases Nat.lt_or_ge k 33 with lt | ge
        · rw [nextIs k lt, stepCoef, wval_ONE, wval_ZERO]
          ring
        · rw [coef_ge next ge, coef_ge sum ge, coef_ge value ge]
          simp
      refine ⟨⟨by omega, fun k => ?_, fun k hk => ?_⟩, by omega⟩
      · rw [nextCoef, nextIIs]
        calc |coef sum k + coef value k| ≤ |coef sum k| + |coef value k| := abs_add_le _ _
          _ ≤ (2 ^ 127 + i.val * 2 ^ 424) + 2 ^ 424 := add_le_add (sumBound k) (valueBound k)
          _ = 2 ^ 127 + ((i.val + 1 : ℕ) : ℤ) * 2 ^ 424 := by push_cast; ring
      · rw [nextCoef, sumHigh k hk, valueHigh k hk]
        simp
    · rw [if_neg running]
      simp only [spec_ok]
      have iLe : (i.val : ℤ) ≤ 256 := by
        have : i.val ≤ 256 := by omega
        exact_mod_cast this
      refine ⟨sum, rfl, fun k => (sumBound k).trans ?_, sumHigh⟩
      calc (2 : ℤ) ^ 127 + i.val * 2 ^ 424 ≤ 2 ^ 127 + 256 * 2 ^ 424 := by gcongr
        _ ≤ 2 ^ 433 := by norm_num
  · refine ⟨by simp, fun k => ?_, fun k hk => ?_⟩
    · rw [coef_single_word, wval_ofI128]
      split_ifs
      · simpa using abs_i128 offset
      · simp
    · rw [coef_single_word, if_neg (by omega)]

/-- `check_weighted_shape` refuses only by `ClaimShape` and `Offset`. -/
theorem check_weighted_shape_no_width (claim : kernel.UnitSignClaim) (left right : Usize)
    (root : Slice I128) (offset : I128) :
    kernel.check_weighted_shape claim left right root offset
      ⦃ r => ∀ stage, r ≠ .Err (.WidthCap stage) ⦄ := by
  unfold kernel.check_weighted_shape
  obtain ⟨b, call⟩ : ∃ b : Bool, (if Slice.len root = 1#usize then
      (do let i1 ← Slice.index_usize root 0#usize; ok (i1 != 0#i128)) else ok false) = ok b := by
    by_cases one : Slice.len root = 1#usize
    · rw [if_pos one]
      have length : root.val.length = 1 := by
        have := congrArg UScalar.val one
        rwa [Slice.len_val] at this
      obtain ⟨x, read, _⟩ := spec_imp_exists
        (Slice.index_usize_spec root 0#usize (by simp [Slice.length, length]))
      exact ⟨x != 0#i128, by simp [read]⟩
    · exact ⟨false, by simp [one]⟩
  dsimp only
  rw [call, bind_tc_ok]
  match claim with
  | .Nonnegative =>
    dsimp only
    split_ifs
    · obtain ⟨z, zCall, -⟩ := spec_imp_exists (is_zero_slice_spec root)
      simp only [zCall, bind_tc_ok]
      cases z <;> simp
      all_goals (split <;> simp)
    · simp
      split <;> simp
  | .Positive =>
    dsimp only
    split_ifs <;> simp
    all_goals (split <;> simp)
  | .FirstContact =>
    dsimp only
    split_ifs <;> simp
    all_goals (split <;> simp)

/-- A1w: `verify_weighted_unit_sign` never refuses with `WidthCap`, at any stage (`K p`, any
term, the product), for any claim, polynomial and certificate. -/
theorem verify_weighted_unit_sign_no_width (claim : kernel.UnitSignClaim) (p : Slice I128)
    (cert : kernel.UnitWeightedCertificate) (stage : kernel.UnitWeightedStage) :
    kernel.verify_weighted_unit_sign claim p cert ≠ ok (.Err (.WidthCap stage)) := by
  unfold kernel.verify_weighted_unit_sign
  obtain ⟨r, shapeCall, shapeNoWidth⟩ := spec_imp_exists
    (check_weighted_shape_no_width claim cert.left_order cert.right_order cert.root cert.offset)
  rw [shapeCall, bind_tc_ok]
  cases r with
  | Err e =>
    simp only [ne_eq, Result.ok.injEq, core.result.Result.Err.injEq]
    intro h
    exact shapeNoWidth stage (by rw [h])
  | Ok accepted =>
  simp only
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec p)
  rw [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some pw =>
  obtain ⟨fitsP, sameP, _⟩ := loadPost
  obtain ⟨o, loadCall, loadPost⟩ := spec_imp_exists (load_spec cert.root)
  simp only [loadCall, bind_tc_ok]
  cases o with
  | none => simp
  | some rootw =>
  obtain ⟨fitsR, sameR, _⟩ := loadPost
  obtain ⟨r, termsCall, termsPost⟩ := spec_imp_exists (check_terms_bound cert.terms)
  simp only [termsCall, bind_tc_ok]
  cases r with
  | Err e =>
    simp only [ne_eq, Result.ok.injEq, core.result.Result.Err.injEq]
    intro h
    exact termsPost stage h
  | Ok degree =>
  obtain ⟨degreeLe66, count, each⟩ := termsPost
  simp only
  by_cases nonpositive : cert.scale <= 0#i128
  · simp [nonpositive]
  rw [if_neg nonpositive]
  obtain ⟨rootDeg, rootDegCall, rootDegVal⟩ := spec_imp_exists
    (formal_degree_spec (Slice.len cert.root))
  rw [Slice.len_val] at rootDegVal
  simp only [rootDegCall, bind_tc_ok]
  by_cases leftBig : cert.left_order > kernel.UNIT_SIGN_MAX_DEGREE
  · simp [leftBig]
  rw [if_neg leftBig]
  by_cases rightBig : cert.right_order > kernel.UNIT_SIGN_MAX_DEGREE
  · simp [rightBig]
  rw [if_neg rightBig]
  have leftLe : cert.left_order.val ≤ 32 := by
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE cert.left_order).not.1 leftBig
    rw [max_degree_val] at this
    omega
  have rightLe : cert.right_order.val ≤ 32 := by
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE cert.right_order).not.1 rightBig
    rw [max_degree_val] at this
    omega
  have rootDegLe : rootDeg.val ≤ 32 := by
    have : cert.root.val.length ≤ 33 := fitsR
    omega
  obtain ⟨i1, c1, _⟩ := spec_imp_exists
    (Usize.add_spec (x := cert.left_order) (y := cert.right_order) (by scalar_tac))
  obtain ⟨i2, c2, _⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := rootDeg) (by scalar_tac))
  obtain ⟨i3, c3, _⟩ := spec_imp_exists (Usize.add_spec (x := i1) (y := i2) (by scalar_tac))
  obtain ⟨i4, c4, _⟩ := spec_imp_exists (Usize.add_spec (x := i3) (y := degree) (by scalar_tac))
  simp only [c1, c2, c3, c4, bind_tc_ok]
  by_cases total : i4 > kernel.UNIT_SIGN_MAX_DEGREE
  · simp [total]
  rw [if_neg total]
  have budget : cert.left_order.val + cert.right_order.val + 2 * rootDeg.val + degree.val ≤ 32 := by
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEGREE i4).not.1 total
    rw [max_degree_val] at this
    scalar_tac
  simp only [word_from_i128_eq, bind_tc_ok]
  obtain ⟨pBound, -⟩ := loaded_bounds sameP
  obtain ⟨rootBound, rootHigh⟩ := loaded_bounds sameR
  have zeroCoef : ∀ i < 33, coef (Array.repeat 33#usize kernel.ZERO) i = (fun _ => (0 : ℤ)) i :=
    fun i _ => coef_repeat i
  have scaledFits : StepFits WordRange (coef pw) (wval (ofI128 cert.scale)) (wval kernel.ZERO)
      (wval kernel.ZERO) (coef (Array.repeat 33#usize kernel.ZERO)) := by
    rw [stepFits_congr WordRange _ _ _ (fun _ _ => rfl) zeroCoef, wval_ZERO, wval_ofI128]
    exact scaledFits_of_le (wordRange_of_le (e := 254) (by norm_num)) pBound
      (by
        calc |(cert.scale.val : ℤ)| * 2 ^ 127 ≤ 2 ^ 127 * 2 ^ 127 := by
              gcongr
              exact abs_i128 _
          _ = 2 ^ 254 := by norm_num)
  obtain ⟨scaled, scaledCall, -, -⟩ := step_some scaledFits
  rw [scaledCall, bind_tc_ok]
  obtain ⟨r, coreCall, sum, rfl, sumBound, sumHigh⟩ := spec_imp_exists
    (weighted_core_ok cert.offset cert.terms degree.val (by omega) count each)
  simp only [coreCall, bind_tc_ok]
  have productFits : ProductFits WordRange (coef rootw) (coef sum) cert.left_order.val
      cert.right_order.val := by
    refine productFits_of_le (wordRange_of_le (e := 730) (by norm_num)) rootBound sumBound
      (ds := rootDeg.val) (dh := degree.val) (fun i hi => rootHigh i (by omega)) sumHigh budget
      (by norm_num) ?_
    have : (2 : ℤ) ^ cert.right_order.val ≤ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) rightLe
    calc (2 : ℤ) ^ cert.right_order.val * (33 * (33 * (2 ^ 127 * 2 ^ 127) * 2 ^ 433))
        ≤ 2 ^ 32 * (33 * (33 * (2 ^ 127 * 2 ^ 127) * 2 ^ 433)) := by gcongr
      _ ≤ 2 ^ 730 := by norm_num
  obtain ⟨o, productCall, productPost⟩ := spec_imp_exists
    (product_result rootw sum cert.left_order cert.right_order)
  cases o with
  | none => exact absurd productFits productPost
  | some certified =>
  simp only [productCall, bind_tc_ok]
  obtain ⟨o, differenceCall, -⟩ := spec_imp_exists (first_difference_spec scaled certified)
  simp only [differenceCall, bind_tc_ok]
  cases o <;> simp

/-! A9: a refusal names a declared limit or a failed check, never arithmetic. -/

/-- A9. No entry point refuses with `WidthCap`, for any input: every refusal of
`verify_unit_sign`, `refute_unit_sign`, `refute_unit_sign_bracket` and
`verify_weighted_unit_sign` is a declared limit or a failed check. -/
theorem refusals_name_limits_or_checks :
    (∀ claim p cert e, kernel.verify_unit_sign claim p cert = ok (.Err e) →
      ∀ stage, e ≠ .WidthCap stage) ∧
    (∀ claim p point e, kernel.refute_unit_sign claim p point = ok (.Err e) →
      e ≠ .WidthCap) ∧
    (∀ claim p bracket e, kernel.refute_unit_sign_bracket claim p bracket = ok (.Err e) →
      ∀ stage, e ≠ .WidthCap stage) ∧
    (∀ claim p cert e, kernel.verify_weighted_unit_sign claim p cert = ok (.Err e) →
      ∀ stage, e ≠ .WidthCap stage) := by
  refine ⟨fun claim p cert e call stage width => ?_, fun claim p point e call width => ?_,
    fun claim p bracket e call stage width => ?_, fun claim p cert e call stage width => ?_⟩
  · exact verify_unit_sign_no_width claim p cert stage (width ▸ call)
  · exact refute_unit_sign_no_width claim p point (width ▸ call)
  · exact refute_unit_sign_bracket_no_width claim p bracket stage (width ▸ call)
  · exact verify_weighted_unit_sign_no_width claim p cert stage (width ▸ call)

end Navier.UnitSignCapture.Capacity
