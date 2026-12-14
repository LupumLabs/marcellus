import Navier.GroundedCancellationSource.Generated
import Navier.GroundedCancellation.Words

/-! The exact limits and verdicts of the extracted Rust comparison. The
original-row balances and word decoding are supplied at the public boundary. -/

open Aeneas Aeneas.Std Result

namespace Navier.GroundedCancellationSource

def Fits (z : ℤ) : Prop := IScalar.min .I128 ≤ z ∧ z ≤ IScalar.max .I128

def centerWord (corrected cross : ℤ) : ℤ := 4 * corrected + cross

def Admitted (corrected cross primal dual : ℤ) : Prop :=
  0 ≤ primal ∧ 0 ≤ dual ∧ Fits (4 * corrected) ∧ Fits (centerWord corrected cross) ∧
    ((primal = 0 ∨ dual = 0) ∨ Fits (centerWord corrected cross ^ 2) ∧ Fits (primal * dual))

def SignCode (center code : ℤ) : Prop :=
  (code = 1 ∧ 0 < center) ∨ (code = -1 ∧ center < 0) ∨ (code = 2 ∧ center = 0)

def Verdict (center primal dual code : ℤ) : Prop :=
  (((primal = 0 ∨ dual = 0) ∨ primal * dual < center ^ 2) ∧ SignCode center code) ∨
    (primal ≠ 0 ∧ dual ≠ 0 ∧ center ^ 2 ≤ primal * dual ∧ code = 0)

private theorem mul_checked {x y z : I128} (run : I128.checked_mul x y = some z) :
    Fits (x.val * y.val) ∧ z.val = x.val * y.val := by
  have h := core.num.checked_mul_IScalar_bv_spec x y
  have run' : core.num.checked_mul_IScalar x y = some z := run
  rw [run'] at h
  exact ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩

private theorem mul_refused {x y : I128} (run : I128.checked_mul x y = none) :
    ¬ Fits (x.val * y.val) := by
  have h := core.num.checked_mul_IScalar_bv_spec x y
  have run' : core.num.checked_mul_IScalar x y = none := run
  rw [run'] at h
  exact h

private theorem add_checked {x y z : I128} (run : I128.checked_add x y = some z) :
    Fits (x.val + y.val) ∧ z.val = x.val + y.val := by
  have h := core.num.checked_add_IScalar_bv_spec x y
  have run' : core.num.checked_add_IScalar x y = some z := run
  rw [run'] at h
  exact ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩

private theorem add_refused {x y : I128} (run : I128.checked_add x y = none) :
    ¬ Fits (x.val + y.val) := by
  have h := core.num.checked_add_IScalar_bv_spec x y
  have run' : core.num.checked_add_IScalar x y = none := run
  rw [run'] at h
  exact h

private theorem zero_val : (0#i128).val = 0 := rfl
private theorem four_val : (4#i128).val = 4 := rfl

private theorem sign_code (center : I128) :
    ∃ code : I8, (if center > 0#i128 then ok 1#i8
                  else if center < 0#i128 then ok (-1)#i8 else ok 2#i8) = ok code ∧
      SignCode center.val code.val := by
  by_cases positive : 0#i128 < center
  · have h : 0 < center.val := by simpa only [IScalar.lt_equiv, zero_val] using positive
    exact ⟨1#i8, by simp [positive], Or.inl ⟨rfl, h⟩⟩
  by_cases negative : center < 0#i128
  · have h : center.val < 0 := by simpa only [IScalar.lt_equiv, zero_val] using negative
    exact ⟨(-1)#i8, by simp [positive, negative], Or.inr (Or.inl ⟨rfl, h⟩)⟩
  have hp : ¬ 0 < center.val := by simpa only [IScalar.lt_equiv, zero_val] using positive
  have hn : ¬ center.val < 0 := by simpa only [IScalar.lt_equiv, zero_val] using negative
  exact ⟨2#i8, by simp [positive, negative], Or.inr (Or.inr ⟨rfl, by omega⟩)⟩

/-- The emitted program returns a typed result. Its refusal means a negative
Gram diagonal or a checked range failure on the applicable path. -/
theorem checked_sign_refines (corrected cross primal dual : I128) :
    ∃ out, NavierGroundedCancellationSource.checked_sign corrected cross primal dual = ok out ∧
      match out with
      | none => ¬ Admitted corrected.val cross.val primal.val dual.val
      | some code => Admitted corrected.val cross.val primal.val dual.val ∧
          Verdict (centerWord corrected.val cross.val) primal.val dual.val code.val := by
  let run := NavierGroundedCancellationSource.checked_sign corrected cross primal dual
  change ∃ out, run = ok out ∧ _
  by_cases primalNegative : primal < 0#i128
  · have negative : primal.val < 0 := by simpa only [IScalar.lt_equiv, zero_val] using primalNegative
    exact ⟨none, by simp [run, NavierGroundedCancellationSource.checked_sign, primalNegative],
      fun h => (not_lt_of_ge h.1) negative⟩
  by_cases dualNegative : dual < 0#i128
  · have negative : dual.val < 0 := by simpa only [IScalar.lt_equiv, zero_val] using dualNegative
    exact ⟨none, by simp [run, NavierGroundedCancellationSource.checked_sign, primalNegative, dualNegative],
      fun h => (not_lt_of_ge h.2.1) negative⟩
  have primalNonnegative : 0 ≤ primal.val := le_of_not_gt
    (by simpa only [IScalar.lt_equiv, zero_val] using primalNegative)
  have dualNonnegative : 0 ≤ dual.val := le_of_not_gt
    (by simpa only [IScalar.lt_equiv, zero_val] using dualNegative)
  cases multiplied : I128.checked_mul corrected 4#i128 with
  | none =>
    have notFit : ¬ Fits (4 * corrected.val) := by
      simpa only [four_val, Int.mul_comm] using mul_refused multiplied
    exact ⟨none, by simp [run, NavierGroundedCancellationSource.checked_sign, *, lift],
      fun h => notFit h.2.2.1⟩
  | some multiple =>
    obtain ⟨multipleFits, multipleValue⟩ := mul_checked multiplied
    have scaledValue : multiple.val = 4 * corrected.val := by
      simpa only [four_val, Int.mul_comm] using multipleValue
    have scaledFits : Fits (4 * corrected.val) := by
      simpa only [four_val, Int.mul_comm] using multipleFits
    cases added : I128.checked_add multiple cross with
    | none =>
      have notFit : ¬ Fits (centerWord corrected.val cross.val) := by
        simpa only [scaledValue, centerWord] using add_refused added
      exact ⟨none, by simp [run, NavierGroundedCancellationSource.checked_sign, *, lift],
        fun h => notFit h.2.2.2.1⟩
    | some center =>
      obtain ⟨centerFits', centerValue'⟩ := add_checked added
      have centerValue : center.val = centerWord corrected.val cross.val := by
        simpa only [scaledValue, centerWord] using centerValue'
      have centerFits : Fits (centerWord corrected.val cross.val) := by
        simpa only [scaledValue, centerWord] using centerFits'
      obtain ⟨code, codeEq, codeSign⟩ := sign_code center
      have tag : SignCode (centerWord corrected.val cross.val) code.val := centerValue ▸ codeSign
      by_cases primalZero : primal = 0#i128
      · have zero : primal.val = 0 := by simp only [primalZero, zero_val]
        have degenerate : primal.val = 0 ∨ dual.val = 0 := Or.inl zero
        exact ⟨some code, by simp only [run, NavierGroundedCancellationSource.checked_sign,
            if_neg primalNegative, if_neg dualNegative, multiplied, added, lift, bind_tc_ok, codeEq, if_pos primalZero],
          ⟨primalNonnegative, dualNonnegative, scaledFits, centerFits, Or.inl degenerate⟩,
          Or.inl ⟨Or.inl degenerate, tag⟩⟩
      by_cases dualZero : dual = 0#i128
      · have zero : dual.val = 0 := by simp only [dualZero, zero_val]
        have degenerate : primal.val = 0 ∨ dual.val = 0 := Or.inr zero
        exact ⟨some code, by simp only [run, NavierGroundedCancellationSource.checked_sign,
            if_neg primalNegative, if_neg dualNegative, multiplied, added, lift, bind_tc_ok, codeEq, if_neg primalZero, if_pos dualZero],
          ⟨primalNonnegative, dualNonnegative, scaledFits, centerFits, Or.inl degenerate⟩,
          Or.inl ⟨Or.inl degenerate, tag⟩⟩
      have primalNe : primal.val ≠ 0 := by simpa only [IScalar.neq_to_neq_val, zero_val] using primalZero
      have dualNe : dual.val ≠ 0 := by simpa only [IScalar.neq_to_neq_val, zero_val] using dualZero
      cases squared : I128.checked_mul center center with
      | none =>
        have notFit : ¬ Fits (centerWord corrected.val cross.val ^ 2) := by
          simpa only [centerValue, pow_two] using mul_refused squared
        refine ⟨none, by simp only [run, NavierGroundedCancellationSource.checked_sign,
            if_neg primalNegative, if_neg dualNegative, multiplied, added, lift, bind_tc_ok, codeEq, if_neg primalZero, if_neg dualZero, squared], ?_⟩
        rintro ⟨_, _, _, _, degeneracy | ⟨fitted, _⟩⟩
        · exact degeneracy.elim primalNe dualNe
        · exact notFit fitted
      | some centerSquared =>
        obtain ⟨centerSquareFits', centerSquareValue'⟩ := mul_checked squared
        have centerSquareFits : Fits (centerWord corrected.val cross.val ^ 2) := by
          simpa only [centerValue, pow_two] using centerSquareFits'
        have centerSquareValue : centerSquared.val = centerWord corrected.val cross.val ^ 2 := by
          simpa only [centerValue, pow_two] using centerSquareValue'
        cases product : I128.checked_mul primal dual with
        | none =>
          have notFit := mul_refused product
          refine ⟨none, by simp only [run, NavierGroundedCancellationSource.checked_sign,
            if_neg primalNegative, if_neg dualNegative, multiplied, added, lift, bind_tc_ok, codeEq, if_neg primalZero, if_neg dualZero, squared, product], ?_⟩
          rintro ⟨_, _, _, _, degeneracy | ⟨_, fitted⟩⟩
          · exact degeneracy.elim primalNe dualNe
          · exact notFit fitted
        | some radiusSquared =>
          obtain ⟨radiusFits, radiusValue⟩ := mul_checked product
          have admitted : Admitted corrected.val cross.val primal.val dual.val :=
            ⟨primalNonnegative, dualNonnegative, scaledFits, centerFits, Or.inr ⟨centerSquareFits, radiusFits⟩⟩
          by_cases separated : radiusSquared < centerSquared
          · have margin : primal.val * dual.val < centerWord corrected.val cross.val ^ 2 := by
              simpa only [IScalar.lt_equiv, radiusValue, centerSquareValue] using separated
            exact ⟨some code, by simp only [run, NavierGroundedCancellationSource.checked_sign,
            if_neg primalNegative, if_neg dualNegative, multiplied, added, lift, bind_tc_ok, codeEq, if_neg primalZero, if_neg dualZero, squared, product, if_pos separated], admitted,
              Or.inl ⟨Or.inr margin, tag⟩⟩
          have touching : centerWord corrected.val cross.val ^ 2 ≤ primal.val * dual.val := le_of_not_gt
            (by simpa only [IScalar.lt_equiv, radiusValue, centerSquareValue] using separated)
          exact ⟨some 0#i8, by simp only [run, NavierGroundedCancellationSource.checked_sign,
            if_neg primalNegative, if_neg dualNegative, multiplied, added, lift, bind_tc_ok, codeEq, if_neg primalZero, if_neg dualZero, squared, product, if_neg separated], admitted,
            Or.inr ⟨primalNe, dualNe, touching, rfl⟩⟩


/-- The overflow checks for the square products are required only for a
nondegenerate interval. A false admission predicate gives the native refusal. -/
theorem checked_sign_refuses_iff (corrected cross primal dual : I128) :
    NavierGroundedCancellationSource.checked_sign corrected cross primal dual = ok none ↔
      ¬ Admitted corrected.val cross.val primal.val dual.val := by
  obtain ⟨out, computed, spec⟩ := checked_sign_refines corrected cross primal dual
  cases out with
  | none => exact ⟨fun _ => spec, fun _ => computed⟩
  | some code => simp [computed, spec.1]

private theorem strict_margin {center primal dual : ℤ}
    (separated : (primal = 0 ∨ dual = 0) ∨ primal * dual < center ^ 2)
    (nonzero : center ≠ 0) : primal * dual < center ^ 2 := by
  rcases separated with (left | right) | strict
  · simpa [left] using sq_pos_of_ne_zero nonzero
  · simpa [right] using sq_pos_of_ne_zero nonzero
  · exact strict

/-- The actual returned sign tags are sound for an independently certified
scaled squared error. A touching nondegenerate interval returns tag zero. -/
theorem checked_sign_certifies {corrected cross primal dual : I128} {code : I8}
    {D : ℤ} {q : ℝ}
    (computed : NavierGroundedCancellationSource.checked_sign corrected cross primal dual =
      ok (some code))
    (denominator : 0 < D)
    (bound : (4 * (D : ℝ) ^ 2 * q - (centerWord corrected.val cross.val : ℝ)) ^ 2 ≤
      (primal.val : ℝ) * (dual.val : ℝ)) :
    (code.val = 1 → 0 < q) ∧ (code.val = -1 → q < 0) ∧ (code.val = 2 → q = 0) := by
  obtain ⟨out, run, spec⟩ := checked_sign_refines corrected cross primal dual
  have equal : out = some code := Result.ok.inj (run.symm.trans computed)
  subst out
  obtain ⟨admitted, verdict⟩ := spec
  rcases verdict with ⟨separated, sign⟩ | ⟨_, _, _, unresolved⟩
  · rcases sign with ⟨positiveCode, positive⟩ | ⟨negativeCode, negative⟩ | ⟨zeroCode, zero⟩
    · have positiveSign := (GroundedCancellation.native_strict_sign denominator bound
        (strict_margin separated (ne_of_gt positive))).1 positive
      simp [positiveCode, positiveSign]
    · have negativeSign := (GroundedCancellation.native_strict_sign denominator bound
        (strict_margin separated (ne_of_lt negative))).2 negative
      simp [negativeCode, negativeSign]
    · have zeroDiagonal : primal.val = 0 ∨ dual.val = 0 := separated.resolve_right (by
        rw [zero]
        simpa using not_lt_of_ge (mul_nonneg admitted.1 admitted.2.1))
      have zeroSign := GroundedCancellation.native_exact_zero denominator bound zero zeroDiagonal
      simp [zeroCode, zeroSign]
  · simp [unresolved]

open LocalVelocity ProbeImpedance GroundedCancellation

/-- Connect the native arithmetic verdict to the original grounded rows.

The trial, load, goal and both current columns are the mathematical decodings
of the supplied words. The native caller must establish the two original-row
balances and identify its four arithmetic inputs with the exact contractions.
The translated comparison itself has no access to a voxel domain. -/
theorem decoded_original_rows {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (G : GroundedGraph V E)
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1)
    {D : ℤ} (denominator : 0 < D) (load goal trial dualTrial : V → ℤ)
    (left right : E → ℤ) (x : V → ℝ) (solves : G.apply x = fun v => (load v : ℝ))
    (leftBalance : outgoingWord G left = residualWord G D load trial)
    (rightBalance : outgoingWord G right = residualWord G D goal dualTrial)
    {corrected cross primal dual : I128} {code : I8}
    (correctedDecoded : corrected.val = correctedWord G D load goal trial dualTrial)
    (crossDecoded : cross.val = gramWord G left right)
    (primalDecoded : primal.val = gramWord G left left)
    (dualDecoded : dual.val = gramWord G right right)
    (computed : NavierGroundedCancellationSource.checked_sign corrected cross primal dual =
      ok (some code)) :
    (code.val = 1 → 0 < pairing x (fun v => (goal v : ℝ))) ∧
    (code.val = -1 → pairing x (fun v => (goal v : ℝ)) < 0) ∧
    (code.val = 2 → pairing x (fun v => (goal v : ℝ)) = 0) := by
  apply checked_sign_certifies computed denominator
  simpa only [centerWord, centerNumerator, correctedDecoded, crossDecoded,
    primalDecoded, dualDecoded] using
    native_squared_error G conductance denominator load goal trial dualTrial left right x
      solves leftBalance rightBalance

end Navier.GroundedCancellationSource
