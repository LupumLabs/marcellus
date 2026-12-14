import Max.BackwardEuler.BackwardEulerAnchorDataChecks
import Max.BackwardEuler.BackwardEulerAnchorArithmetic

/-! # Facet inequalities for the extracted fitted-anchor verifier -/

namespace Max.BackwardEulerAnchorChecks

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerAnchorArithmetic
open Max.BackwardEulerWindowGrouped (below_slice next_value scalar_add_value scalar_mul_value)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)
open Max.BackwardEulerMomentAnchors (Certificate targetVector)
open scoped BigOperators

set_option autoImplicit false

private abbrev Targets := Std.Array Fraction 33#usize

variable {c : anchors.AnchorCertificate} {gamma : Fraction}

private def targetAt (gamma : Fraction) (c : anchors.AnchorCertificate) : ℕ → ℚ
  | 0 => 1
  | i + 1 => (1 + fractionValue gamma * (degreeAt c i : ℚ))⁻¹

private theorem targetAt_eq (i : Fin (width c)) :
    targetAt gamma c i.val = targetVector (target gamma c) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [targetAt, targetVector]
  · simp [targetAt, targetVector, target, degree]

private theorem target_spec (hg : fractionValid gamma) {d : U64} {out : Fraction}
    (run : anchors.target gamma d = ok (some out)) :
    fractionValid out ∧ fractionValue out = (1 + fractionValue gamma * d.val)⁻¹ := by
  unfold anchors.target at run
  obtain ⟨one, wholeOne, run⟩ := bind_ok_iff.mp run
  simp only [lift, bind_tc_ok] at run
  obtain ⟨df, wholeDegree, run⟩ := bind_ok_iff.mp run
  obtain ⟨_ | scaled, mulRun, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨_ | denominator, addRun, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨hOne, oneEq⟩ := whole_spec wholeOne
  obtain ⟨hDegree, degreeEq⟩ := whole_spec wholeDegree
  obtain ⟨hScaled, scaledEq⟩ := mul_spec hg hDegree mulRun
  obtain ⟨hDenominator, denominatorEq⟩ := add_spec hOne hScaled addRun
  obtain ⟨hOut, outEq⟩ := div_spec hOne hDenominator run
  refine ⟨hOut, ?_⟩
  rw [outEq, denominatorEq, scaledEq, degreeEq, U64.cast_U128_val_eq, oneEq]
  simp [one_div]

private def targetEntries (gamma : Fraction) (c : anchors.AnchorCertificate) (a : Targets)
    (count : ℕ) : Prop :=
  arrayPrefix a count (fun j x => fractionValid x ∧ fractionValue x = targetAt gamma c j)

private theorem euler_targets_spec (hg : fractionValid gamma) {a : Targets}
    (run : anchors.euler_targets gamma c = ok (.Ok a)) : targetEntries gamma c a (width c) := by
  unfold anchors.euler_targets at run
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  unfold anchors.euler_targets_loop at run
  suffices targetEntries gamma c a (degreeCount c + 1) from this
  refine scan_values _ (fun p : Targets × Usize => p.2.val) Prod.fst (degreeCount c)
    (fun k a => targetEntries gamma c a (k + 1)) ?_ ?_ (by simp) ?_ run
  · rintro ⟨a, j⟩ flow inside prior step passed
    simp only [anchors.euler_targets_loop.body, if_pos ((below_slice c.degrees j).mpr inside)] at step
    obtain ⟨d, read, step⟩ := bind_ok_iff.mp step
    anchor_some step value valueRun passed
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    obtain ⟨updated, update, step⟩ := bind_ok_iff.mp step
    cases step
    have advance := next_value inc
    refine ⟨_, rfl, advance, ?_⟩
    have old : targetEntries gamma c a next.val := advance ▸ prior
    exact arrayPrefix.extend old update ⟨(target_spec hg valueRun).1,
      by simpa only [advance, targetAt, degreeAt_read read] using (target_spec hg valueRun).2⟩
  · rintro ⟨a, j⟩ outside
    simp only [anchors.euler_targets_loop.body,
      if_neg ((below_slice c.degrees j).not.mpr (Nat.not_lt.mpr outside))]
  · intro j hj
    have eq : j = 0 := by simpa using hj
    subst j
    obtain ⟨hOne, oneEq⟩ := whole_spec oneRun
    exact ⟨one, by simp [Std.Array.repeat_val], hOne, by simpa [targetAt] using oneEq⟩

private def massPrefix (gamma : Fraction) (c : anchors.AnchorCertificate)
    (anchor columns : ℕ) : ℚ :=
  ∑ j ∈ Finset.range columns, inverseAt c anchor j * targetAt gamma c j

private def normPrefix (c : anchors.AnchorCertificate) (anchor columns : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (columns - 1), inverseAt c anchor (j + 1) ^ 2

private theorem massPrefix_eq (anchor : Fin (width c)) :
    massPrefix gamma c anchor.val (width c) = (decoded c).fittedMass (target gamma c) anchor := by
  calc
    _ = ∑ j : Fin (width c), inverseAt c anchor.val j.val * targetAt gamma c j.val := by
      exact (Fin.sum_univ_eq_sum_range (fun j => inverseAt c anchor.val j * targetAt gamma c j) _).symm
    _ = _ := by simp only [Certificate.fittedMass, Matrix.mulVec, dotProduct, decoded, targetAt_eq]

private theorem normPrefix_eq (anchor : Fin (width c)) :
    normPrefix c anchor.val (width c) = ∑ j : Fin (degreeCount c), (decoded c).inverse anchor j.succ ^ 2 := by
  exact (Fin.sum_univ_eq_sum_range (fun j => inverseAt c anchor.val (j + 1) ^ 2) _).symm

private structure FacetPrefix (gamma : Fraction) (c : anchors.AnchorCertificate)
    (anchor columns : ℕ) (data : SignedFraction × Fraction) : Prop where
  massValid : signedValid data.1
  normValid : fractionValid data.2
  massEq : signedValue data.1 = massPrefix gamma c anchor columns
  normEq : fractionValue data.2 = normPrefix c anchor columns
  nonempty : 1 ≤ columns

private theorem facet_sum_spec {a : Targets} {start : Usize} {anchor : ℕ} {constant : SignedFraction}
    {data : SignedFraction × Fraction} (targetsSpec : targetEntries gamma c a (width c))
    (hStart : start.val = anchor * width c) (hConstant : signedValid constant)
    (constantEq : signedValue constant = inverseAt c anchor 0)
    (run : anchors.facet_sum a c start constant = ok (.Ok data)) :
    FacetPrefix gamma c anchor (width c) data := by
  unfold anchors.facet_sum at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨zero, zeroRun, run⟩ := bind_ok_iff.mp run
  unfold anchors.facet_sum_loop at run
  have hw := width_value widthRun
  refine scan_values _ (fun q : SignedFraction × Fraction × Usize => q.2.2.val)
    (fun q => (q.1, q.2.1)) (width c) (FacetPrefix gamma c anchor) ?_ ?_ (by simp) ?_ run
  · rintro ⟨mass, norm, column⟩ flow inside prior step passed
    change column.val < width c at inside
    change FacetPrefix gamma c anchor column.val (mass, norm) at prior
    have hColumn : column < w := show column.val < w.val from hw ▸ inside
    simp only [anchors.facet_sum_loop.body, if_pos hColumn] at step
    obtain ⟨slot, addSlot, step⟩ := bind_ok_iff.mp step
    obtain ⟨raw, readSlot, step⟩ := bind_ok_iff.mp step
    anchor_some step inverse inverseRun passed
    obtain ⟨value, readTarget, step⟩ := bind_ok_iff.mp step
    obtain ⟨target, unsignedRun, step⟩ := bind_ok_iff.mp step
    anchor_some step term termRun passed
    anchor_some step massSum massRun passed
    obtain ⟨magnitude, absRun, step⟩ := bind_ok_iff.mp step
    anchor_some step square squareRun passed
    anchor_some step normSum normRun passed
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨hInverse, decodedEq⟩ := signed_new_spec inverseRun
    have slotEq : slot.val = anchor * width c + column.val := by
      rw [scalar_add_value addSlot, hStart]
    have inverseEq : signedValue inverse = inverseAt c anchor column.val := by
      simpa only [inverseAt, ← slotEq, signedAt_read readSlot, signedRatioValue] using decodedEq
    obtain ⟨hValue, valueEq⟩ := arrayPrefix.read targetsSpec inside readTarget
    obtain ⟨hTarget, targetEq⟩ := signed_from_unsigned_spec hValue unsignedRun
    obtain ⟨hTerm, termEq⟩ := signed_mul_spec hInverse hTarget termRun
    obtain ⟨hMass, massEq⟩ := signed_add_spec prior.massValid hTerm massRun
    obtain ⟨hMagnitude, magnitudeEq⟩ := signed_abs_spec hInverse absRun
    obtain ⟨hSquare, squareEq⟩ := mul_spec hMagnitude hMagnitude squareRun
    obtain ⟨hNorm, normEq⟩ := add_spec prior.normValid hSquare normRun
    have squareValue : fractionValue square = inverseAt c anchor column.val ^ 2 := by
      rw [squareEq, magnitudeEq, ← pow_two, sq_abs, inverseEq]
    have advance := next_value inc
    have columnSub := Nat.sub_add_cancel prior.nonempty
    have nextSub : next.val - 1 = (column.val - 1) + 1 := by
      rw [advance, Nat.add_sub_cancel, columnSub]
    have positiveNext : 1 ≤ next.val := by rw [advance]; exact Nat.succ_pos _
    refine ⟨_, rfl, advance, hMass, hNorm, ?_, ?_, positiveNext⟩
    · change signedValue massSum = massPrefix gamma c anchor next.val
      rw [massEq, prior.massEq, termEq, inverseEq, targetEq, valueEq, advance]
      simp only [massPrefix, Finset.sum_range_succ]
    · change fractionValue normSum = normPrefix c anchor next.val
      calc
        _ = normPrefix c anchor column.val + inverseAt c anchor column.val ^ 2 := by
          rw [normEq, prior.normEq, squareValue]
        _ = _ := by
          simp only [normPrefix]
          rw [nextSub, Finset.sum_range_succ, columnSub]
  · rintro ⟨mass, norm, column⟩ outside
    have hColumn : ¬ column < w := show ¬ column.val < w.val from hw ▸ Nat.not_lt.mpr outside
    simp only [anchors.facet_sum_loop.body, if_neg hColumn]
  · obtain ⟨hZero, zeroEq⟩ := whole_spec zeroRun
    exact ⟨hConstant, hZero, by simpa [massPrefix, targetAt] using constantEq,
      by simpa [normPrefix] using zeroEq, by simp⟩

private theorem facet_mass_and_norm_spec {a : Targets} {anchor : Usize}
    {data : SignedFraction × Fraction} (targetsSpec : targetEntries gamma c a (width c))
    (run : anchors.facet_mass_and_norm a c anchor = ok (.Ok data)) :
    FacetPrefix gamma c anchor.val (width c) data := by
  unfold anchors.facet_mass_and_norm at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨start, mulRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨raw, read, run⟩ := bind_ok_iff.mp run
  obtain ⟨_ | constant, constantRun, run⟩ := bind_ok_iff.mp run
  · cases run
  obtain ⟨hConstant, decodeEq⟩ := signed_new_spec constantRun
  have hStart : start.val = anchor.val * width c := by
    rw [scalar_mul_value mulRun, width_value widthRun]
  have constantEq : signedValue constant = inverseAt c anchor.val 0 := by
    simpa only [inverseAt, Nat.add_zero, ← hStart, signedAt_read read, signedRatioValue] using decodeEq
  exact facet_sum_spec targetsSpec hStart hConstant constantEq run

/-- The arithmetic phase of a fitted facet has the same mass and squared row
norm as the decoded certificate. -/
theorem fitted_facet_data_spec (hg : fractionValid gamma) {a : Targets} {anchor : Usize}
    (inside : anchor.val < width c)
    (targetsRun : anchors.euler_targets gamma c = ok (.Ok a))
    {mass : SignedFraction} {norm : Fraction}
    (run : anchors.facet_mass_and_norm a c anchor = ok (.Ok (mass, norm))) :
    signedValid mass ∧ fractionValid norm ∧
      signedValue mass = (decoded c).fittedMass (target gamma c) ⟨anchor.val, inside⟩ ∧
      fractionValue norm = ∑ i : Fin (degreeCount c),
        (decoded c).inverse ⟨anchor.val, inside⟩ i.succ ^ 2 := by
  have data := facet_mass_and_norm_spec (euler_targets_spec hg targetsRun) run
  let k : Fin (width c) := ⟨anchor.val, inside⟩
  have massEq := massPrefix_eq (gamma := gamma) k
  have normEq := normPrefix_eq k
  refine ⟨data.massValid, data.normValid, ?_, ?_⟩
  · rw [← massEq]
    exact data.massEq
  · rw [← normEq]
    exact data.normEq

private theorem check_fitted_facets_spec {a : Targets} {radiusSquared : Fraction}
    (targetsSpec : targetEntries gamma c a (width c)) (hRadius : fractionValid radiusSquared)
    (run : anchors.check_fitted_facets a radiusSquared c = ok (.Ok ())) :
    ∀ anchor < width c, 0 < massPrefix gamma c anchor (width c) ∧
      fractionValue radiusSquared * normPrefix c anchor (width c) ≤
        massPrefix gamma c anchor (width c) ^ 2 := by
  unfold anchors.check_fitted_facets at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  unfold anchors.check_fitted_facets_loop at run
  have hw := width_value widthRun
  refine scan_all _ (width c) _ ?_ ?_ run
  · intro anchor flow inside step passed
    have hj : anchor < w := show anchor.val < w.val from hw ▸ inside
    simp only [anchors.check_fitted_facets_loop.body, if_pos hj] at step
    anchor_ok step data facetRun passed
    obtain ⟨mass, norm⟩ := data
    obtain ⟨b, positive, step⟩ := bind_ok_iff.mp step
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨magnitude, absRun, step⟩ := bind_ok_iff.mp step
    anchor_some step massSquared massSquaredRun passed
    anchor_some step scaledNorm scaledNormRun passed
    obtain ⟨bound, compare, step⟩ := bind_ok_iff.mp step
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    have facet := facet_mass_and_norm_spec targetsSpec facetRun
    have massPos := (signed_is_positive_spec facet.massValid positive).mp rfl
    obtain ⟨hMagnitude, magnitudeEq⟩ := signed_abs_spec facet.massValid absRun
    obtain ⟨hMassSquared, massSquaredEq⟩ := mul_spec hMagnitude hMagnitude massSquaredRun
    obtain ⟨hScaledNorm, scaledNormEq⟩ := mul_spec hRadius facet.normValid scaledNormRun
    have order := (le_spec hScaledNorm hMassSquared compare).mp rfl
    change 0 < signedValue mass at massPos
    rw [facet.massEq] at massPos
    have square : fractionValue massSquared = signedValue mass ^ 2 := by
      rw [massSquaredEq, magnitudeEq, ← pow_two, sq_abs]
    rw [scaledNormEq, square, facet.massEq, facet.normEq] at order
    exact ⟨_, rfl, next_value inc, massPos, order⟩
  · intro anchor outside
    have hj : ¬ anchor < w := show ¬ anchor.val < w.val from hw ▸ Nat.not_lt.mpr outside
    simp only [anchors.check_fitted_facets_loop.body, if_neg hj]

/-- Successful native facet replay gives positive fitted masses and the spatial inverse-row bounds. -/
theorem check_facets_spec (hg : fractionValid gamma) {radiusSquared : Fraction}
    (hRadius : fractionValid radiusSquared)
    (run : anchors.check_facets gamma radiusSquared c = ok (.Ok ())) :
    (∀ k, 0 < (decoded c).fittedMass (target gamma c) k) ∧
      ∀ k, fractionValue radiusSquared * (∑ i : Fin (degreeCount c), (decoded c).inverse k i.succ ^ 2) ≤
        ((decoded c).fittedMass (target gamma c) k) ^ 2 := by
  unfold anchors.check_facets at run
  obtain ⟨a | _, targetsRun, run⟩ := bind_ok_iff.mp run
  swap
  · cases run
  have checks := check_fitted_facets_spec (euler_targets_spec hg targetsRun) hRadius run
  exact ⟨fun k => (massPrefix_eq k) ▸ (checks k.val k.isLt).1,
    fun k => by simpa only [massPrefix_eq k, normPrefix_eq k] using (checks k.val k.isLt).2⟩

private theorem fitted_mass_spec {a : Targets} {anchor : Usize} {mass : SignedFraction}
    (targetsSpec : targetEntries gamma c a (width c))
    (run : anchors.fitted_mass a c anchor = ok (.Ok mass)) :
    signedValid mass ∧ signedValue mass = massPrefix gamma c anchor.val (width c) := by
  unfold anchors.fitted_mass at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨start, startRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨raw, read, run⟩ := bind_ok_iff.mp run
  obtain ⟨_ | constant, constantRun, run⟩ := bind_ok_iff.mp run
  · cases run
  have hw := width_value widthRun
  have hStart : start.val = anchor.val * width c := by rw [scalar_mul_value startRun, hw]
  unfold anchors.fitted_mass_sum at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  have hw := width_value widthRun
  unfold anchors.fitted_mass_sum_loop at run
  refine scan_values _ (fun p : SignedFraction × Usize => p.2.val) Prod.fst (width c)
    (fun columns value => signedValid value ∧
      signedValue value = massPrefix gamma c anchor.val columns) ?_ ?_ (by simp) ?_ run
  · rintro ⟨previous, column⟩ flow inside ⟨previousValid, previousValue⟩ step passed
    have hColumn : column < w := show column.val < w.val from hw ▸ inside
    simp only [anchors.fitted_mass_sum_loop.body, if_pos hColumn] at step
    obtain ⟨slot, slotRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨input, read, step⟩ := bind_ok_iff.mp step
    anchor_some step inverse inverseRun passed
    obtain ⟨value, readTarget, step⟩ := bind_ok_iff.mp step
    obtain ⟨target, unsignedRun, step⟩ := bind_ok_iff.mp step
    anchor_some step term termRun passed
    anchor_some step sum sumRun passed
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨inverseValid, inverseValue⟩ := signed_slot read inverseRun
    obtain ⟨targetValid, targetValue⟩ := targetsSpec.read inside readTarget
    obtain ⟨unsignedValid, unsignedValue⟩ := signed_from_unsigned_spec targetValid unsignedRun
    obtain ⟨termValid, termValue⟩ := signed_mul_spec inverseValid unsignedValid termRun
    obtain ⟨sumValid, sumValue⟩ := signed_add_spec previousValid termValid sumRun
    have slotEq : slot.val = anchor.val * width c + column.val := by
      rw [scalar_add_value slotRun, hStart]
    refine ⟨_, rfl, next_value inc, sumValid, ?_⟩
    change signedValue sum = massPrefix gamma c anchor.val next.val
    rw [sumValue, previousValue, termValue, unsignedValue, targetValue, inverseValue, slotEq, next_value inc]
    simp only [massPrefix, Finset.sum_range_succ, inverseAt]
  · rintro ⟨previous, column⟩ outside
    have stop : ¬ column < w := show ¬ column.val < w.val from hw ▸ Nat.not_lt.mpr outside
    simp only [anchors.fitted_mass_sum_loop.body, if_neg stop]
  · obtain ⟨valid, value⟩ := signed_slot read constantRun
    exact ⟨valid, by simpa [massPrefix, targetAt, hStart, inverseAt] using value⟩

/-- Exact fitted replay checks the signed inverse-target product directly. -/
theorem check_fitted_masses_spec (hg : fractionValid gamma)
    (run : anchors.check_fitted_masses gamma c = ok (.Ok ())) :
    ∀ k, 0 < (decoded c).fittedMass (target gamma c) k := by
  unfold anchors.check_fitted_masses at run
  obtain ⟨a | _, targetsRun, run⟩ := bind_ok_iff.mp run
  swap
  · cases run
  have targetsSpec := euler_targets_spec hg targetsRun
  unfold anchors.check_positive_masses at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  unfold anchors.check_positive_masses_loop at run
  have hw := width_value widthRun
  have positive : ∀ i < width c, 0 < massPrefix gamma c i (width c) := by
    refine scan_all _ (width c) _ ?_ ?_ run
    · intro anchor flow inside step passed
      have slotInside : anchor < w := show anchor.val < w.val from hw ▸ inside
      simp only [anchors.check_positive_masses_loop.body, if_pos slotInside] at step
      anchor_ok step mass massRun passed
      obtain ⟨_, positive, step⟩ := bind_ok_iff.mp step
      obtain ⟨rfl, step⟩ := step_true passed step
      obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
      cases step
      obtain ⟨valid, value⟩ := fitted_mass_spec targetsSpec massRun
      exact ⟨next, rfl, next_value inc, value ▸ (signed_is_positive_spec valid positive).mp rfl⟩
    · intro anchor outside
      have stop : ¬ anchor < w := show ¬ anchor.val < w.val from hw ▸ Nat.not_lt.mpr outside
      simp only [anchors.check_positive_masses_loop.body, if_neg stop]
  intro k
  rw [← massPrefix_eq k]
  exact positive k.val k.isLt

/-- In one moment dimension the direct signed mass and absolute slope
comparison imply the squared facet inequality in rational arithmetic. -/
theorem check_linear_facets_spec (hg : fractionValid gamma) (one : degreeCount c = 1)
    {radius : Fraction} (radiusValid : fractionValid radius)
    (run : anchors.check_linear_facets gamma radius c = ok (.Ok ())) :
    (∀ k, 0 < (decoded c).fittedMass (target gamma c) k) ∧
      ∀ k, fractionValue radius ^ 2 * (∑ i : Fin (degreeCount c), (decoded c).inverse k i.succ ^ 2) ≤
        ((decoded c).fittedMass (target gamma c) k) ^ 2 := by
  unfold anchors.check_linear_facets at run
  obtain ⟨a | _, targetsRun, run⟩ := bind_ok_iff.mp run
  swap
  · cases run
  have targetsSpec := euler_targets_spec hg targetsRun
  unfold anchors.check_linear_fitted_facets anchors.check_linear_fitted_facets_loop at run
  have widthEq : width c = 2 := by change degreeCount c + 1 = 2; omega
  have checked : ∀ k < 2, 0 < massPrefix gamma c k (width c) ∧
      fractionValue radius * |inverseAt c k 1| ≤ massPrefix gamma c k (width c) := by
    refine scan_all _ 2 _ ?_ ?_ run
    · intro anchor flow inside step passed
      have slotInside : anchor < 2#usize := inside
      simp only [anchors.check_linear_fitted_facets_loop.body, if_pos slotInside] at step
      anchor_ok step mass massRun passed
      obtain ⟨_, positive, step⟩ := bind_ok_iff.mp step
      obtain ⟨rfl, step⟩ := step_true passed step
      obtain ⟨start, startRun, step⟩ := bind_ok_iff.mp step
      obtain ⟨slot, slotRun, step⟩ := bind_ok_iff.mp step
      obtain ⟨raw, read, step⟩ := bind_ok_iff.mp step
      anchor_some step slope slopeRun passed
      obtain ⟨absolute, absRun, step⟩ := bind_ok_iff.mp step
      anchor_some step scale scaleRun passed
      obtain ⟨magnitude, magnitudeRun, step⟩ := bind_ok_iff.mp step
      obtain ⟨_, compare, step⟩ := bind_ok_iff.mp step
      obtain ⟨rfl, step⟩ := step_true passed step
      obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
      cases step
      obtain ⟨massValid, massValue⟩ := fitted_mass_spec targetsSpec massRun
      obtain ⟨slopeValid, slopeValue⟩ := signed_slot read slopeRun
      obtain ⟨absValid, absValue⟩ := signed_abs_spec slopeValid absRun
      obtain ⟨scaleValid, scaleValue⟩ := mul_spec radiusValid absValid scaleRun
      obtain ⟨magnitudeValid, magnitudeValue⟩ := signed_abs_spec massValid magnitudeRun
      have massPositive : 0 < signedValue mass := (signed_is_positive_spec massValid positive).mp rfl
      have slotEq : slot.val = anchor.val * width c + 1 := by
        rw [scalar_add_value slotRun, scalar_mul_value startRun, widthEq]
        change 2 * anchor.val + 1 = anchor.val * 2 + 1
        rw [Nat.mul_comm]
      have fittedSlope : signedValue slope = inverseAt c anchor.val 1 := by
        simpa only [inverseAt, slotEq] using slopeValue
      have order := (le_spec scaleValid magnitudeValid compare).mp rfl
      rw [scaleValue, absValue, fittedSlope, magnitudeValue, abs_of_pos massPositive, massValue] at order
      exact ⟨next, rfl, next_value inc, massValue ▸ massPositive, order⟩
    · intro anchor outside
      have stop : ¬ anchor < 2#usize := Nat.not_lt.mpr outside
      simp only [anchors.check_linear_fitted_facets_loop.body, if_neg stop]
  have atAnchor (k : Fin (width c)) := checked k.val (widthEq ▸ k.isLt)
  refine ⟨fun k => massPrefix_eq k ▸ (atAnchor k).1, fun k => ?_⟩
  have bound := (atAnchor k).2
  rw [massPrefix_eq k] at bound
  rw [single_degree_sum one]
  change fractionValue radius ^ 2 * inverseAt c k.val 1 ^ 2 ≤
    ((decoded c).fittedMass (target gamma c) k) ^ 2
  have slopeNonneg : 0 ≤ fractionValue radius * |inverseAt c k.val 1| :=
    mul_nonneg (fractionValue_nonneg _) (abs_nonneg _)
  simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ slopeNonneg bound 2

end Max.BackwardEulerAnchorChecks
