import Navier.UnitSignCapture.Correctness
import Navier.Semantics.UnitSign.Decision.Integer

/-! Soundness of the emitted bracket refuter. An accepted bracket is an integer bracket of
`Decision` (`IntBracketValid`), so `Σ_i p_i u^i` has a real root strictly between its ends,
before `1`, which refutes `Positive` and `FirstContact`.

The kernel and `IntBracketValid` differ in two places, linked by `refute_bracket_decision`.
The kernel homogenizes `f` at its formal degree `n` (slice length minus one), `Decision` at
`natDegree f ≤ n`; the values differ by the positive factor `den ^ (n - natDegree f)`. The
kernel tests strict opposite signs of the two values, `Decision` that their product is
negative. The kernel also checks `a ≤ 1`, which `0 ≤ a < b ≤ 1` implies. -/

namespace Navier.UnitSignCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial

set_option autoImplicit false

/-- The integer polynomial of a coefficient slice. -/
noncomputable def slicePoly (s : Slice I128) : ℤ[X] :=
  ∑ k ∈ Finset.range s.val.length, C (sliceCoef s k) * X ^ k

theorem coeff_slicePoly (s : Slice I128) (k : ℕ) : (slicePoly s).coeff k = sliceCoef s k := by
  simp only [slicePoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases inside : k < s.val.length
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ different
      simp [Ne.symm different]
    · intro absent
      simp_all
  · rw [sliceCoef_ge s (by simp only [Slice.length]; omega)]
    apply Finset.sum_eq_zero
    intro i member
    simp only [Finset.mem_range] at member
    simp [show k ≠ i by omega]

/-- `Σ_i p_i u^i` is the real value of the slice polynomial. -/
theorem aeval_slicePoly (s : Slice I128) (u : ℝ) : aeval u (slicePoly s) = sliceValue s u := by
  rw [sliceValue_eq_range, slicePoly, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem toPoly_loaded (s : Slice I128) (r : Words) (same : ∀ k, coef r k = sliceCoef s k) :
    toPoly r = slicePoly s := by
  ext k
  rw [coeff_toPoly, coeff_slicePoly, same]

theorem natDegree_slicePoly_le (s : Slice I128) (n : ℕ) (degreeIs : n = s.length - 1) :
    (slicePoly s).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k above
  rw [coeff_slicePoly, sliceCoef_ge s (by omega)]

/-- Homogenizing at a formal degree `D ≥ natDegree P` scales the value by
`d ^ (D - natDegree P)`. -/
theorem homogeneous_formal (P : ℤ[X]) (n d : ℤ) {D : ℕ} (le : P.natDegree ≤ D) :
    ∑ m ∈ Finset.range (D + 1), P.coeff m * n ^ m * d ^ (D - m) =
      d ^ (D - P.natDegree) * Navier.Semantics.UnitSign.Decision.homogeneous P n d := by
  rw [Navier.Semantics.UnitSign.Decision.homogeneous, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ le))
    (f := fun m => P.coeff m * n ^ m * d ^ (D - m)) ?vanish]
  · apply Finset.sum_congr rfl
    intro m member
    have below : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp member)
    rw [show D - m = (D - P.natDegree) + (P.natDegree - m) by omega, pow_add]
    ring
  · intro m _ outside
    simp only [Finset.mem_range, not_lt] at outside
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    ring

theorem in_unit_interval_spec (point : kernel.UnitPoint) :
    ∃ b, kernel.in_unit_interval point = ok b ∧
      (b = true → 0 < point.denominator.val ∧ point.numerator.val ≤ point.denominator.val) := by
  unfold kernel.in_unit_interval
  by_cases nonzero : point.denominator != 0#u64
  · refine ⟨_, if_pos nonzero, ?_⟩
    intro le
    have ne := bne_iff_ne.mp nonzero
    refine ⟨?_, ?_⟩
    · have : point.denominator.val ≠ 0 := by
        intro zero
        exact ne (UScalar.eq_of_val_eq (by rw [zero]; rfl))
      omega
    · have := of_decide_eq_true le
      scalar_tac
  · exact ⟨false, if_neg nonzero, by simp⟩

theorem opposite_signs_spec (left right : kernel.Word) (cl : Canonical left)
    (cr : Canonical right) :
    ∃ b, kernel.opposite_signs left right = ok b ∧
      (b = true → (wval left < 0 ∧ 0 < wval right) ∨ (0 < wval left ∧ wval right < 0)) := by
  unfold kernel.opposite_signs
  simp only [word_is_negative_eq, word_is_positive_eq, bind_tc_ok]
  cases negative : left.negative with
  | true =>
    refine ⟨decide (0 < wval right), by simp, ?_⟩
    intro positive
    exact Or.inl ⟨(negative_iff cl).mp negative, of_decide_eq_true positive⟩
  | false =>
    by_cases positive : 0 < wval left
    · refine ⟨right.negative, by simp [positive], ?_⟩
      intro rightNegative
      exact Or.inr ⟨positive, (negative_iff cr).mp rightNegative⟩
    · exact ⟨false, by simp [positive], by simp⟩

/-- What an accepted bracket establishes about the slices it read, in the integer form of
`Decision`: positive scale and denominators, `0 ≤ a < b ≤ 1` by cross multiplication,
`k p = f g`, and `f` of opposite signs at the ends. -/
def BracketAccepted (p : Slice I128) (bracket : kernel.UnitSignBracket) : Prop :=
  Navier.Semantics.UnitSign.Decision.IntBracketValid (slicePoly p) (slicePoly bracket.divisor)
    (slicePoly bracket.cofactor) bracket.scale.val bracket.low.numerator.val
    bracket.low.denominator.val bracket.high.numerator.val bracket.high.denominator.val

/-- The sign of the kernel's value at an end is the sign of `Decision.homogeneous`. -/
private theorem value_sign (f : Slice I128) (fw : Words) (same : ∀ k, coef fw k = sliceCoef f k)
    (degree : ℕ) (degreeIs : degree = f.length - 1) (num den : ℤ) (positive : 0 < den)
    (value : ℤ)
    (valueIs : value = ∑ m ∈ Finset.range (degree + 1), coef fw m * num ^ m * den ^ (degree - m)) :
    ∃ c : ℤ, 0 < c ∧
      value = c * Navier.Semantics.UnitSign.Decision.homogeneous (slicePoly f) num den := by
  refine ⟨den ^ (degree - (slicePoly f).natDegree), pow_pos positive _, ?_⟩
  rw [valueIs, ← homogeneous_formal _ _ _ (natDegree_slicePoly_le f degree degreeIs)]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_slicePoly, same]

/-- The emitted bracket refuter returns a refutation only for an accepted bracket, and its
token records the claim, the ends and the exact slice. -/
theorem refute_bracket_spec (claim : kernel.UnitBracketClaim) (p : Slice I128)
    (bracket : kernel.UnitSignBracket) :
    kernel.refute_unit_sign_bracket claim p bracket ⦃ r => ∀ w, r = .Ok w →
      w.claim = claim ∧ w.low = bracket.low ∧ w.high = bracket.high ∧ w.polynomial = p ∧
        BracketAccepted p bracket ⦄ := by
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
  obtain ⟨fitsF, sameF, canonF⟩ := loadPost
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
  have scalePos : 0 < bracket.scale.val := by
    have := (UScalar.eq_equiv bracket.scale 0#u64).not.1 zeroScale
    simp at this
    omega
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
  obtain ⟨total, totalCall, _⟩ := spec_imp_exists
    (Usize.add_spec (x := deg) (y := cdeg) (by scalar_tac))
  simp only [totalCall, bind_tc_ok]
  by_cases big : total > kernel.UNIT_SIGN_MAX_DEGREE
  · simp [big]
  rw [if_neg big]
  obtain ⟨lowOk, lowCall, lowPost⟩ := in_unit_interval_spec bracket.low
  rw [lowCall, bind_tc_ok]
  cases lowOk with
  | false => simp
  | true =>
  obtain ⟨lowDen, _⟩ := lowPost rfl
  obtain ⟨highOk, highCall, highPost⟩ := in_unit_interval_spec bracket.high
  simp only [if_true, highCall, bind_tc_ok]
  cases highOk with
  | false => simp
  | true =>
  obtain ⟨highDen, highLe⟩ := highPost rfl
  have naVal : wval (ofU64 bracket.low.numerator) = bracket.low.numerator.val := wval_ofU64 _
  have daVal : wval (ofU64 bracket.low.denominator) = bracket.low.denominator.val := wval_ofU64 _
  have nbVal : wval (ofU64 bracket.high.numerator) = bracket.high.numerator.val := wval_ofU64 _
  have dbVal : wval (ofU64 bracket.high.denominator) = bracket.high.denominator.val := wval_ofU64 _
  simp only [if_true, word_from_u64_eq, bind_tc_ok, word_mul_eq]
  cases leftCall : mulW (ofU64 bracket.low.numerator) (ofU64 bracket.high.denominator) with
  | none => simp
  | some left =>
  cases rightCall : mulW (ofU64 bracket.high.numerator) (ofU64 bracket.low.denominator) with
  | none => simp
  | some right =>
  simp only [word_lt_eq, bind_tc_ok]
  cases unordered : ltW left right with
  | false => simp
  | true =>
  simp only [↓reduceIte]
  have ordered : wval left < wval right :=
    (ltW_iff (mul_canonical leftCall) (mul_canonical rightCall)).mp unordered
  obtain ⟨o, scaledCall, scaledPost⟩ := spec_imp_exists
    (step_spec pw (ofU64 bracket.scale) kernel.ZERO kernel.ZERO
      (Array.repeat 33#usize kernel.ZERO))
  rw [scaledCall, bind_tc_ok]
  cases o with
  | none => simp
  | some scaled =>
  obtain ⟨o, productCall, productPost⟩ := spec_imp_exists (convolve_spec fw gw)
  simp only [productCall, bind_tc_ok]
  cases o with
  | none => simp
  | some factored =>
  obtain ⟨o, differenceCall, differencePost⟩ := spec_imp_exists
    (first_difference_spec scaled factored)
  simp only [differenceCall, bind_tc_ok]
  cases o with
  | some coefficient => simp
  | none =>
  have inside : deg.val < 33 := by omega
  obtain ⟨o, lowValueCall, lowValuePost⟩ := spec_imp_exists
    (homogeneous_value_spec fw deg (ofU64 bracket.low.numerator)
      (ofU64 bracket.low.denominator) inside canonF)
  simp only [lowValueCall, bind_tc_ok]
  cases o with
  | none => simp
  | some lowValue =>
  obtain ⟨o, highValueCall, highValuePost⟩ := spec_imp_exists
    (homogeneous_value_spec fw deg (ofU64 bracket.high.numerator)
      (ofU64 bracket.high.denominator) inside canonF)
  simp only [highValueCall, bind_tc_ok]
  cases o with
  | none => simp
  | some highValue =>
  obtain ⟨lowSum, lowCanonical⟩ := lowValuePost lowValue rfl
  obtain ⟨highSum, highCanonical⟩ := highValuePost highValue rfl
  obtain ⟨b, signsCall, signsPost⟩ := opposite_signs_spec lowValue highValue lowCanonical
    highCanonical
  simp only [signsCall, bind_tc_ok]
  cases b with
  | false => simp
  | true =>
  simp only [if_true, spec_ok]
  intro w same
  cases same
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  have daPos : (0 : ℤ) < bracket.low.denominator.val := by exact_mod_cast lowDen
  have dbPos : (0 : ℤ) < bracket.high.denominator.val := by exact_mod_cast highDen
  refine ⟨by exact_mod_cast scalePos, daPos, dbPos, Int.natCast_nonneg _, ?_,
    by exact_mod_cast highLe,
    ?_, ?_⟩
  · rw [← naVal, ← dbVal, ← nbVal, ← daVal, ← mul_some leftCall, ← mul_some rightCall]
    exact ordered
  · -- `k p = f g` as polynomials.
    rw [← toPoly_loaded p pw sameP, ← toPoly_loaded bracket.divisor fw sameF,
      ← toPoly_loaded bracket.cofactor gw sameG, ← productPost factored rfl,
      ← toPoly_congr (differencePost rfl), scaledPost scaled rfl, toPoly_repeat, wval_ofU64]
    simp only [wval_ZERO, map_zero, zero_mul, add_zero, mul_zero]
    ring
  · have degreeIs : deg.val = bracket.divisor.length - 1 := degVal
    obtain ⟨ca, caPos, caIs⟩ := value_sign bracket.divisor fw sameF deg.val degreeIs
      bracket.low.numerator.val bracket.low.denominator.val daPos (wval lowValue)
      (by rw [lowSum, naVal, daVal])
    obtain ⟨cb, cbPos, cbIs⟩ := value_sign bracket.divisor fw sameF deg.val degreeIs
      bracket.high.numerator.val bracket.high.denominator.val dbPos (wval highValue)
      (by rw [highSum, nbVal, dbVal])
    rcases signsPost rfl with ⟨lowNeg, highPos⟩ | ⟨lowPos, highNeg⟩
    · rw [caIs] at lowNeg
      rw [cbIs] at highPos
      exact mul_neg_of_neg_of_pos (neg_of_mul_neg_right lowNeg caPos.le)
        (pos_of_mul_pos_right highPos cbPos.le)
    · rw [caIs] at lowPos
      rw [cbIs] at highNeg
      exact mul_neg_of_pos_of_neg (pos_of_mul_pos_right lowPos caPos.le)
        (neg_of_mul_neg_right highNeg cbPos.le)

theorem bracket_of_ok {claim : kernel.UnitBracketClaim} {p : Slice I128}
    {bracket : kernel.UnitSignBracket} {w : kernel.UnitSignBracketRefutation}
    (refuted : kernel.refute_unit_sign_bracket claim p bracket = ok (.Ok w)) :
    w.claim = claim ∧ w.low = bracket.low ∧ w.high = bracket.high ∧ w.polynomial = p ∧
      BracketAccepted p bracket := by
  have spec := refute_bracket_spec claim p bracket
  rw [refuted, spec_ok] at spec
  exact spec w rfl

/-- An accepted bracket is an integer refutation of `Decision` for both strict claims, about
the slice polynomial, whose real values are `Σ_i p_i u^i` (`aeval_slicePoly`). So
`positive_int_refutation_iff` and `firstContact_int_refutation_iff` speak about this
evidence. -/
theorem refute_bracket_decision {claim : kernel.UnitBracketClaim} {p : Slice I128}
    {bracket : kernel.UnitSignBracket} {w : kernel.UnitSignBracketRefutation}
    (refuted : kernel.refute_unit_sign_bracket claim p bracket = ok (.Ok w)) :
    (Navier.Semantics.UnitSign.Decision.IntRefutation.bracket bracket.scale.val
        (slicePoly bracket.divisor) (slicePoly bracket.cofactor) bracket.low.numerator.val
        bracket.low.denominator.val bracket.high.numerator.val
        bracket.high.denominator.val).RefutesPositive (slicePoly p) ∧
      (Navier.Semantics.UnitSign.Decision.IntRefutation.bracket bracket.scale.val
        (slicePoly bracket.divisor) (slicePoly bracket.cofactor) bracket.low.numerator.val
        bracket.low.denominator.val bracket.high.numerator.val
        bracket.high.denominator.val).RefutesFirstContact (slicePoly p) :=
  ⟨(bracket_of_ok refuted).2.2.2.2, (bracket_of_ok refuted).2.2.2.2⟩

/-- An accepted bracket proves a real root of `Σ_i p_i u^i` strictly between its ends, which
lie in `[0, 1]`. -/
theorem refute_bracket_root {claim : kernel.UnitBracketClaim} {p : Slice I128}
    {bracket : kernel.UnitSignBracket} {w : kernel.UnitSignBracketRefutation}
    (refuted : kernel.refute_unit_sign_bracket claim p bracket = ok (.Ok w)) :
    0 ≤ (bracket.low.numerator.val : ℝ) / bracket.low.denominator.val ∧
      (bracket.high.numerator.val : ℝ) / bracket.high.denominator.val ≤ 1 ∧
      ∃ u ∈ Set.Ioo ((bracket.low.numerator.val : ℝ) / bracket.low.denominator.val)
          ((bracket.high.numerator.val : ℝ) / bracket.high.denominator.val),
        ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ) = 0 := by
  have accepted := (bracket_of_ok refuted).2.2.2.2
  obtain ⟨z, zIn, root⟩ :=
    Navier.Semantics.UnitSign.Decision.BracketValid.root
      (Navier.Semantics.UnitSign.Decision.bracket_toRat accepted)
  rw [Navier.Semantics.UnitSign.Decision.aeval_int_map, aeval_slicePoly] at root
  obtain ⟨_, _, dbPos, _, _, highLe, _⟩ := accepted
  push_cast at zIn
  refine ⟨by positivity, ?_, z, zIn, root⟩
  have dbPos' : (0 : ℝ) < bracket.high.denominator.val := by exact_mod_cast dbPos
  rw [div_le_one₀ dbPos']
  exact_mod_cast highLe

/-- A `Positive` bracket refutation proves the claim false. -/
theorem refute_bracket_positive {p : Slice I128} {bracket : kernel.UnitSignBracket}
    {w : kernel.UnitSignBracketRefutation}
    (refuted : kernel.refute_unit_sign_bracket .Positive p bracket = ok (.Ok w)) :
    ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ) := by
  obtain ⟨lowNonneg, highLe, u, ⟨lowLt, ltHigh⟩, root⟩ := refute_bracket_root refuted
  intro positive
  exact (positive u ⟨lowNonneg.trans lowLt.le, ltHigh.le.trans highLe⟩).ne' root

/-- A `FirstContact` bracket refutation proves the claim false: the root lies before `1`. -/
theorem refute_bracket_first_contact {p : Slice I128} {bracket : kernel.UnitSignBracket}
    {w : kernel.UnitSignBracketRefutation}
    (refuted : kernel.refute_unit_sign_bracket .FirstContact p bracket = ok (.Ok w)) :
    ¬ ((∀ u ∈ Set.Ico (0 : ℝ) 1, 0 < ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * u ^ (i : ℕ)) ∧
      ∑ i : Fin p.val.length, ((p.val[i]).val : ℝ) * (1 : ℝ) ^ (i : ℕ) = 0) := by
  obtain ⟨lowNonneg, highLe, u, ⟨lowLt, ltHigh⟩, root⟩ := refute_bracket_root refuted
  rintro ⟨positive, -⟩
  exact (positive u ⟨lowNonneg.trans lowLt.le, ltHigh.trans_le highLe⟩).ne' root

/-- A bracket refutation names the claim, the ends and the exact slice refuted. -/
theorem refute_bracket_token {claim : kernel.UnitBracketClaim} {p : Slice I128}
    {bracket : kernel.UnitSignBracket} {w : kernel.UnitSignBracketRefutation}
    (refuted : kernel.refute_unit_sign_bracket claim p bracket = ok (.Ok w)) :
    w.claim = claim ∧ w.low = bracket.low ∧ w.high = bracket.high ∧ w.polynomial = p := by
  obtain ⟨claimIs, lowIs, highIs, polynomialIs, _⟩ := bracket_of_ok refuted
  exact ⟨claimIs, lowIs, highIs, polynomialIs⟩

end Navier.UnitSignCapture

/-- info: 'Navier.UnitSignCapture.refute_bracket_decision' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.refute_bracket_decision

/-- info: 'Navier.UnitSignCapture.refute_bracket_root' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.refute_bracket_root

/-- info: 'Navier.UnitSignCapture.refute_bracket_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.refute_bracket_positive

/-- info: 'Navier.UnitSignCapture.refute_bracket_first_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.refute_bracket_first_contact

/-- info: 'Navier.UnitSignCapture.refute_bracket_token' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.UnitSignCapture.refute_bracket_token
