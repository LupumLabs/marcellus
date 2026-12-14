import Max.Generated.ContactHeatSource
import Max.Whitney.CurlBudgetScans
import Mathlib.Data.Nat.GCD.Basic

/-! Integer semantics of the extracted contact heat word kernel. -/

namespace Max.ContactHeatWords

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxContactHeatSource.contact_heat.kernel
open CurlBudgetScans (entry32 entry64)

set_option autoImplicit false

/-- Exact signed dot product of a Laplacian row with a witness row. -/
def rowDot (laplacian : Slice I32) (witness : Slice I64) : Int :=
  ∑ i ∈ Finset.range witness.length, entry32 laplacian i * entry64 witness i

/-- The numerator of the checked equation, with the two capacitance cofactors. -/
def equationValue (leftLaplacian rightLaplacian : Slice I32)
    (leftWitness rightWitness : Slice I64) (leftCapacitance rightCapacitance : U16) : Int :=
  rowDot leftLaplacian rightWitness * (rightCapacitance.val : Int) +
    rowDot rightLaplacian leftWitness * (leftCapacitance.val : Int)

private theorem run_row_dot (laplacian : Slice I32) (witness : Slice I64)
    (shape : laplacian.length = witness.length) (width : witness.length ≤ 16) :
    ∃ n : I128, MaxContactHeatSource.work_curl.kernel.dot laplacian 0#usize 1#usize witness = ok n ∧
      n.val = rowDot laplacian witness ∧ n.val.natAbs ≤ 2 ^ 100 := by
  have wide : witness.length ≤ 64 := width.trans (by decide)
  have addresses (i : Nat) (hi : i < witness.length) :
      (0#usize : Usize).val + i * (1#usize : Usize).val < laplacian.length := by
    simpa only [show (0#usize : Usize).val = 0 by rfl,
      show (1#usize : Usize).val = 1 by rfl, Nat.zero_add, Nat.mul_one, shape] using hi
  obtain ⟨n, ran, value⟩ :=
    WorkCurlArithmetic.dot_spec laplacian 0#usize 1#usize witness wide addresses
  refine ⟨n, ran, ?_, WorkCurlArithmetic.dot_bound laplacian 0#usize 1#usize witness wide addresses ran⟩
  simpa only [rowDot, entry32, entry64, show (0#usize : Usize).val = 0 by rfl,
    show (1#usize : Usize).val = 1 by rfl, Nat.zero_add, Nat.mul_one] using value

/-- The signed i128 range. -/
def SignedFits (n : Int) : Prop := I128.min ≤ n ∧ n ≤ I128.max

private theorem small_signed_fits {n : Int} (h : n.natAbs ≤ 2 ^ 117) : SignedFits n := by
  have absolute : (n.natAbs : Int) ≤ (2 : Int) ^ 117 := by exact_mod_cast h
  rw [Int.natCast_natAbs, abs_le] at absolute
  rw [SignedFits, I128.min_eq, I128.max_eq]
  omega

private theorem widen_capacitance (word : U16) :
    (UScalar.hcast .I128 word).val = (word.val : Int) := by
  have small : word.val < 2 ^ 16 := word.bv.isLt
  have fits : (word.val : Int) ≤ IScalar.max .I128 := by
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I128 word fits

private theorem scale_dot (n : I128) (capacitance : U16) (bound : n.val.natAbs ≤ 2 ^ 100) :
    ∃ out : I128, n * UScalar.hcast .I128 capacitance = ok out ∧
      out.val = n.val * (capacitance.val : Int) ∧ out.val.natAbs ≤ 2 ^ 116 := by
  have small : capacitance.val < 2 ^ 16 := capacitance.bv.isLt
  have productBound : (n.val * (capacitance.val : Int)).natAbs ≤ 2 ^ 116 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul bound small.le).trans_eq (by decide)
  have fits : SignedFits (n.val * (UScalar.hcast .I128 capacitance).val) := by
    rw [widen_capacitance]
    exact small_signed_fits (productBound.trans (by decide))
  obtain ⟨out, ran, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  rw [widen_capacitance] at value
  exact ⟨out, ran, value, value ▸ productBound⟩

/-- The captured equation checker is total on matching rows of at most sixteen words. -/
theorem equation_matches_spec (leftLaplacian rightLaplacian : Slice I32)
    (leftWitness rightWitness : Slice I64) (leftCapacitance rightCapacitance : U16)
    (required : I128)
    (leftShape : leftLaplacian.length = rightWitness.length)
    (rightShape : rightLaplacian.length = leftWitness.length)
    (leftWidth : leftWitness.length ≤ 16) (rightWidth : rightWitness.length ≤ 16) :
    equation_matches leftLaplacian rightLaplacian leftWitness rightWitness
      leftCapacitance rightCapacitance required =
      ok (decide (equationValue leftLaplacian rightLaplacian leftWitness rightWitness
        leftCapacitance rightCapacitance = required.val)) := by
  obtain ⟨leftDot, leftRun, leftValue, leftBound⟩ :=
    run_row_dot leftLaplacian rightWitness leftShape rightWidth
  obtain ⟨rightDot, rightRun, rightValue, rightBound⟩ :=
    run_row_dot rightLaplacian leftWitness rightShape leftWidth
  obtain ⟨left, leftScale, leftScaledValue, leftScaledBound⟩ :=
    scale_dot leftDot rightCapacitance leftBound
  obtain ⟨right, rightScale, rightScaledValue, rightScaledBound⟩ :=
    scale_dot rightDot leftCapacitance rightBound
  have sumBound : (left.val + right.val).natAbs ≤ 2 ^ 117 :=
    ((Int.natAbs_add_le left.val right.val).trans
      (Nat.add_le_add leftScaledBound rightScaledBound)).trans_eq (by decide)
  have fits := small_signed_fits sumBound
  obtain ⟨total, sumRun, sumValue⟩ := spec_imp_exists (I128.add_spec fits.1 fits.2)
  have comparison :
      total = required ↔
        equationValue leftLaplacian rightLaplacian leftWitness rightWitness
          leftCapacitance rightCapacitance = required.val := by
    rw [IScalar.eq_equiv, sumValue, leftScaledValue, rightScaledValue, leftValue, rightValue]
    rfl
  simp only [equation_matches, leftRun, rightRun, lift, bind_tc_ok, leftScale, rightScale,
    sumRun, comparison]

theorem equation_matches_true_iff (leftLaplacian rightLaplacian : Slice I32)
    (leftWitness rightWitness : Slice I64) (leftCapacitance rightCapacitance : U16)
    (required : I128)
    (leftShape : leftLaplacian.length = rightWitness.length)
    (rightShape : rightLaplacian.length = leftWitness.length)
    (leftWidth : leftWitness.length ≤ 16) (rightWidth : rightWitness.length ≤ 16) :
    equation_matches leftLaplacian rightLaplacian leftWitness rightWitness
      leftCapacitance rightCapacitance required = ok true ↔
      equationValue leftLaplacian rightLaplacian leftWitness rightWitness
        leftCapacitance rightCapacitance = required.val := by
  rw [equation_matches_spec _ _ _ _ _ _ _ leftShape rightShape leftWidth rightWidth]
  simp

/-- The contribution of an ordered charge pair to the heat numerator. -/
def heatTerm (left right coefficient : Int) : Int := left * right * coefficient

/-- A zero factor bypasses multiplication. For nonzero factors every intermediate must fit. -/
def heatStepFits (sum left right coefficient : Int) : Prop :=
  left = 0 ∨ right = 0 ∨ coefficient = 0 ∨
    (SignedFits (left * right) ∧ SignedFits (heatTerm left right coefficient) ∧
      SignedFits (sum + heatTerm left right coefficient))

/-- Successful checked words have their exact value; a refusal witnesses an out-of-range stage. -/
def CheckedWord {α : Type} (fits : Prop) (value : α → Prop) : Option α → Prop
  | none => ¬ fits
  | some word => fits ∧ value word

private theorem checked_mul (left right : I128) :
    CheckedWord (SignedFits (left.val * right.val))
      (fun word : I128 => word.val = left.val * right.val) (I128.checked_mul left right) := by
  have spec := I128.checked_mul_bv_spec left right
  change CheckedWord _ _ (core.num.checked_mul_IScalar left right)
  cases run : core.num.checked_mul_IScalar left right with
  | none => rw [run] at spec; exact spec
  | some word => rw [run] at spec; exact ⟨⟨spec.1, spec.2.1⟩, spec.2.2.1⟩

private theorem checked_add (left right : I128) :
    CheckedWord (SignedFits (left.val + right.val))
      (fun word : I128 => word.val = left.val + right.val) (I128.checked_add left right) := by
  have spec := I128.checked_add_bv_spec left right
  change CheckedWord _ _ (core.num.checked_add_IScalar left right)
  cases run : core.num.checked_add_IScalar left right with
  | none => rw [run] at spec; exact spec
  | some word => rw [run] at spec; exact ⟨⟨spec.1, spec.2.1⟩, spec.2.2.1⟩

private theorem checked_mul_unsigned (left right : U128) :
    CheckedWord (left.val * right.val ≤ U128.max)
      (fun word : U128 => word.val = left.val * right.val) (U128.checked_mul left right) := by
  have spec := U128.checked_mul_bv_spec left right
  cases run : U128.checked_mul left right with
  | none => rw [run] at spec; exact not_le.mpr spec
  | some word => rw [run] at spec; exact ⟨spec.1, spec.2.1⟩

/-- The extracted signed step either returns the exact sum or refuses a checked stage. -/
theorem accumulate_heat_spec (sum left right : I128) (coefficient : I64) :
    ∃ out, accumulate_heat sum left right coefficient = ok out ∧
      CheckedWord (heatStepFits sum.val left.val right.val coefficient.val)
        (fun word => word.val = sum.val + heatTerm left.val right.val coefficient.val) out := by
  have leftZero : left = 0#i128 ↔ left.val = 0 := IScalar.eq_equiv left 0#i128
  have rightZero : right = 0#i128 ↔ right.val = 0 := IScalar.eq_equiv right 0#i128
  have coefficientZero : coefficient = 0#i64 ↔ coefficient.val = 0 :=
    IScalar.eq_equiv coefficient 0#i64
  by_cases lz : left.val = 0
  · exact ⟨some sum, by simp [accumulate_heat, leftZero.mpr lz],
      by simp [CheckedWord, heatStepFits, heatTerm, lz]⟩
  have leftNonzero := mt leftZero.mp lz
  by_cases rz : right.val = 0
  · exact ⟨some sum, by simp [accumulate_heat, leftNonzero, rightZero.mpr rz],
      by simp [CheckedWord, heatStepFits, heatTerm, rz]⟩
  have rightNonzero := mt rightZero.mp rz
  by_cases cz : coefficient.val = 0
  · exact ⟨some sum, by simp [accumulate_heat, leftNonzero, rightNonzero, coefficientZero.mpr cz],
      by simp [CheckedWord, heatStepFits, heatTerm, cz]⟩
  have coefficientNonzero := mt coefficientZero.mp cz
  have fits_iff : heatStepFits sum.val left.val right.val coefficient.val ↔
      SignedFits (left.val * right.val) ∧ SignedFits (heatTerm left.val right.val coefficient.val) ∧
        SignedFits (sum.val + heatTerm left.val right.val coefficient.val) := by
    simp [heatStepFits, lz, rz, cz]
  have productSpec := checked_mul left right
  cases productRun : I128.checked_mul left right with
  | none =>
    rw [productRun] at productSpec
    exact ⟨none, by simp [accumulate_heat, leftNonzero, rightNonzero, coefficientNonzero, lift, productRun],
      fun good => productSpec (fits_iff.mp good).1⟩
  | some product =>
    rw [productRun] at productSpec
    obtain ⟨productFits, productValue⟩ := productSpec
    have widenedValue : (IScalar.cast .I128 coefficient).val = coefficient.val :=
      IScalar.val_mod_pow_greater_numBits .I128 coefficient (by decide)
    have termValue : product.val * (IScalar.cast .I128 coefficient).val =
        heatTerm left.val right.val coefficient.val := by
      rw [productValue, widenedValue, heatTerm]
    have termSpec := checked_mul product (IScalar.cast .I128 coefficient)
    rw [termValue] at termSpec
    cases termRun : I128.checked_mul product (IScalar.cast .I128 coefficient) with
    | none =>
      rw [termRun] at termSpec
      exact ⟨none, by simp [accumulate_heat, leftNonzero, rightNonzero, coefficientNonzero,
          lift, productRun, termRun],
        fun good => termSpec (fits_iff.mp good).2.1⟩
    | some term =>
      rw [termRun] at termSpec
      obtain ⟨termFits, termExact⟩ := termSpec
      have sumSpec := checked_add sum term
      rw [termExact] at sumSpec
      refine ⟨I128.checked_add sum term, ?_, ?_⟩
      · simp [accumulate_heat, leftNonzero, rightNonzero, coefficientNonzero, lift, productRun,
          termRun]
      · cases sumRun : I128.checked_add sum term with
        | none =>
          rw [sumRun] at sumSpec
          exact fun good => sumSpec (fits_iff.mp good).2.2
        | some word =>
          rw [sumRun] at sumSpec
          exact ⟨fits_iff.mpr ⟨productFits, termFits, sumSpec.1⟩, sumSpec.2⟩

/-- The mathematical denominator before canceling numerator factors. -/
def denominatorValue (charge coefficient : Nat) : Nat := charge * charge * coefficient

/-- The denominator in lowest terms, computed as a natural number without a word limit. -/
def reducedDenominatorValue (numerator charge coefficient : Nat) : Nat :=
  let denominator := denominatorValue charge coefficient
  denominator / Nat.gcd numerator denominator

private theorem gcd_loop_execution (a b : U128) :
    ∃ out : U128, gcd_loop a b = ok out ∧ out.val = Nat.gcd a.val b.val := by
  by_cases zero : b = 0#u128
  · refine ⟨a, ?_, ?_⟩
    · change loop _ (a, b) = _
      rw [loop.eq_1]
      simp [gcd_loop.body, zero]
    · rw [zero]
      change a.val = Nat.gcd a.val 0
      rw [Nat.gcd_zero_right]
  · have nonzero : b.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    obtain ⟨rem, remRun, remVal⟩ := spec_imp_exists (UScalar.rem_spec a nonzero)
    obtain ⟨out, run, value⟩ := gcd_loop_execution b rem
    have step : gcd_loop.body a b = ok (cont (b, rem)) := by
      simp [gcd_loop.body, zero, remRun]
    refine ⟨out, ?_, ?_⟩
    · change loop _ (a, b) = _
      rw [loop.eq_1]
      dsimp only
      rw [step]
      exact run
    · calc
        out.val = Nat.gcd b.val rem.val := value
        _ = Nat.gcd (a.val % b.val) b.val := by rw [remVal, Nat.gcd_comm]
        _ = Nat.gcd b.val a.val := (Nat.gcd_rec b.val a.val).symm
        _ = Nat.gcd a.val b.val := Nat.gcd_comm _ _
termination_by b.val
decreasing_by
  rw [remVal]
  exact Nat.mod_lt _ (Nat.pos_of_ne_zero nonzero)

private theorem reduce_execution (numerator denominator : U128) (positive : 0 < denominator.val) :
    ∃ n d : U128, reduce numerator denominator = ok (n, d) ∧ 0 < d.val ∧
      n.val * Nat.gcd numerator.val denominator.val = numerator.val ∧
      d.val * Nat.gcd numerator.val denominator.val = denominator.val ∧ Nat.Coprime n.val d.val := by
  obtain ⟨divisor, gcdRun, gcdValue⟩ := gcd_loop_execution numerator denominator
  have divisorPositive : 0 < divisor.val := by
    rw [gcdValue]
    exact Nat.gcd_pos_of_pos_right _ positive
  obtain ⟨n, nRun, nValue⟩ := UScalar.div_spec numerator divisorPositive.ne'
  obtain ⟨d, dRun, dValue⟩ := UScalar.div_spec denominator divisorPositive.ne'
  have gcdRan : gcd numerator denominator = ok divisor := gcdRun
  rw [gcdValue] at nValue dValue
  have numeratorDvd := Nat.gcd_dvd_left numerator.val denominator.val
  have denominatorDvd := Nat.gcd_dvd_right numerator.val denominator.val
  refine ⟨n, d, by simp [reduce, gcdRan, nRun, dRun], ?_, ?_, ?_, ?_⟩
  · rw [dValue]
    exact Nat.div_pos (Nat.le_of_dvd positive denominatorDvd) (gcdValue ▸ divisorPositive)
  · rw [nValue, Nat.div_mul_cancel numeratorDvd]
  · rw [dValue, Nat.div_mul_cancel denominatorDvd]
  · rw [nValue, dValue]
    exact Nat.coprime_div_gcd_div_gcd (gcdValue ▸ divisorPositive)

/-- The captured kernel forms the exact fraction in lowest terms, or detects overflow of its
reduced denominator. Both input denominator scales are positive. -/
theorem heat_fraction_spec (numerator charge : U128) (coefficient : U64)
    (chargePositive : 0 < charge.val) (coefficientPositive : 0 < coefficient.val) :
    ∃ out, heat_fraction numerator charge coefficient = ok out ∧
      CheckedWord (reducedDenominatorValue numerator.val charge.val coefficient.val ≤ U128.max)
        (fun words : U128 × U128 => 0 < words.2.val ∧
          words.1.val * denominatorValue charge.val coefficient.val = numerator.val * words.2.val ∧
          Nat.Coprime words.1.val words.2.val) out := by
  obtain ⟨n₁, first, firstRun, firstPositive, firstNum, firstDen, firstCoprime⟩ :=
    reduce_execution numerator charge chargePositive
  obtain ⟨n₂, second, secondRun, secondPositive, secondNum, secondDen, secondCoprime⟩ :=
    reduce_execution n₁ charge chargePositive
  let widened := UScalar.cast .U128 coefficient
  have widenedValue : widened.val = coefficient.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U128 coefficient (by decide)
  have widenedPositive : 0 < widened.val := widenedValue ▸ coefficientPositive
  obtain ⟨n₃, third, thirdRun, thirdPositive, thirdNum, thirdDen, thirdCoprime⟩ :=
    reduce_execution n₂ widened widenedPositive
  let g₁ := Nat.gcd numerator.val charge.val
  let g₂ := Nat.gcd n₁.val charge.val
  let g₃ := Nat.gcd n₂.val widened.val
  let scale := g₁ * g₂ * g₃
  let reduced := first.val * second.val * third.val
  have scalePositive : 0 < scale := Nat.mul_pos
    (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ chargePositive) (Nat.gcd_pos_of_pos_right _ chargePositive))
    (Nat.gcd_pos_of_pos_right _ widenedPositive)
  have numeratorFactor : numerator.val = n₃.val * scale := calc
    numerator.val = n₁.val * g₁ := firstNum.symm
    _ = n₂.val * g₂ * g₁ := congrArg (· * g₁) secondNum.symm
    _ = n₃.val * g₃ * g₂ * g₁ := congrArg (fun n => n * g₂ * g₁) thirdNum.symm
    _ = n₃.val * scale := by dsimp only [scale]; ac_rfl
  have denominatorFactor : denominatorValue charge.val coefficient.val = reduced * scale := calc
    denominatorValue charge.val coefficient.val = charge.val * charge.val * widened.val := by
      rw [widenedValue, denominatorValue]
    _ = (first.val * g₁) * (second.val * g₂) * (third.val * g₃) :=
      congrArg₂ Nat.mul (congrArg₂ Nat.mul firstDen.symm secondDen.symm) thirdDen.symm
    _ = reduced * scale := by dsimp only [reduced, scale]; ac_rfl
  have lastDvdSecond : n₃.val ∣ n₂.val := ⟨g₃, thirdNum.symm⟩
  have secondDvdFirst : n₂.val ∣ n₁.val := ⟨g₂, secondNum.symm⟩
  have coprime : Nat.Coprime n₃.val reduced :=
    ((Nat.Coprime.of_dvd_left (lastDvdSecond.trans secondDvdFirst) firstCoprime).mul_right
      (Nat.Coprime.of_dvd_left lastDvdSecond secondCoprime)).mul_right thirdCoprime
  have canonical : reducedDenominatorValue numerator.val charge.val coefficient.val = reduced := by
    rw [reducedDenominatorValue, numeratorFactor, denominatorFactor, Nat.gcd_mul_right,
      show Nat.gcd n₃.val reduced = 1 from coprime, Nat.one_mul]
    exact Nat.mul_div_cancel _ scalePositive
  have cross : n₃.val * denominatorValue charge.val coefficient.val = numerator.val * reduced := by
    rw [numeratorFactor, denominatorFactor]
    ac_rfl
  have pairSpec := checked_mul_unsigned first second
  cases pairRun : U128.checked_mul first second with
  | none =>
    rw [pairRun] at pairSpec
    refine ⟨none, by simp [heat_fraction, firstRun, secondRun, thirdRun, widened, lift, pairRun], ?_⟩
    change ¬ reducedDenominatorValue numerator.val charge.val coefficient.val ≤ U128.max
    rw [canonical]
    exact fun fits => pairSpec ((Nat.le_mul_of_pos_right _ thirdPositive).trans fits)
  | some pair =>
    rw [pairRun] at pairSpec
    have productValue : pair.val * third.val = reduced := by rw [pairSpec.2]
    have productSpec := checked_mul_unsigned pair third
    rw [productValue] at productSpec
    cases productRun : U128.checked_mul pair third with
    | none =>
      rw [productRun] at productSpec
      refine ⟨none, by simp [heat_fraction, firstRun, secondRun, thirdRun, widened, lift,
        pairRun, productRun], ?_⟩
      simpa only [CheckedWord, canonical] using productSpec
    | some denominator =>
      rw [productRun] at productSpec
      refine ⟨some (n₃, denominator), by simp [heat_fraction, firstRun, secondRun, thirdRun,
        widened, lift, pairRun, productRun], ?_⟩
      change reducedDenominatorValue numerator.val charge.val coefficient.val ≤ U128.max ∧
        0 < denominator.val ∧
        n₃.val * denominatorValue charge.val coefficient.val = numerator.val * denominator.val ∧
        Nat.Coprime n₃.val denominator.val
      rw [canonical, productSpec.2]
      exact ⟨productSpec.1, Nat.mul_pos (Nat.mul_pos firstPositive secondPositive) thirdPositive,
        cross, coprime⟩

private theorem resolved_value {α : Type} {operation : Result (Option α)} {word : α}
    {fits : Prop} {value : α → Prop}
    (spec : ∃ out, operation = ok out ∧ CheckedWord fits value out)
    (run : operation = ok (some word)) : value word := by
  obtain ⟨out, ran, exactValue⟩ := spec
  have equal : out = some word := Result.ok.inj (ran.symm.trans run)
  rw [equal] at exactValue
  exact exactValue.2

private theorem resolved_refusal {α : Type} {operation : Result (Option α)}
    {fits : Prop} {value : α → Prop}
    (spec : ∃ out, operation = ok out ∧ CheckedWord fits value out) :
    operation = ok none ↔ ¬ fits := by
  obtain ⟨out, run, verdict⟩ := spec
  cases out with
  | none => simp only [run, true_iff]; exact verdict
  | some word =>
    constructor
    · intro impossible
      rw [run] at impossible
      cases impossible
    · intro excludes
      exact (excludes verdict.1).elim

theorem accumulate_heat_value {sum left right out : I128} {coefficient : I64}
    (run : accumulate_heat sum left right coefficient = ok (some out)) :
    out.val = sum.val + heatTerm left.val right.val coefficient.val :=
  resolved_value (value := fun word : I128 =>
    word.val = sum.val + heatTerm left.val right.val coefficient.val)
    (accumulate_heat_spec sum left right coefficient) run

theorem accumulate_heat_none_iff (sum left right : I128) (coefficient : I64) :
    accumulate_heat sum left right coefficient = ok none ↔
      ¬ heatStepFits sum.val left.val right.val coefficient.val :=
  resolved_refusal (accumulate_heat_spec sum left right coefficient)

theorem heat_fraction_value {numerator charge outNumerator outDenominator : U128} {coefficient : U64}
    (chargePositive : 0 < charge.val) (coefficientPositive : 0 < coefficient.val)
    (run : heat_fraction numerator charge coefficient = ok (some (outNumerator, outDenominator))) :
    0 < outDenominator.val ∧
      outNumerator.val * denominatorValue charge.val coefficient.val = numerator.val * outDenominator.val ∧
      Nat.Coprime outNumerator.val outDenominator.val :=
  resolved_value (value := fun words : U128 × U128 => 0 < words.2.val ∧
    words.1.val * denominatorValue charge.val coefficient.val = numerator.val * words.2.val ∧
    Nat.Coprime words.1.val words.2.val)
    (heat_fraction_spec numerator charge coefficient chargePositive coefficientPositive) run

theorem heat_fraction_none_iff (numerator charge : U128) (coefficient : U64)
    (chargePositive : 0 < charge.val) (coefficientPositive : 0 < coefficient.val) :
    heat_fraction numerator charge coefficient = ok none ↔
      U128.max < reducedDenominatorValue numerator.val charge.val coefficient.val := by
  simpa only [not_le] using
    resolved_refusal (heat_fraction_spec numerator charge coefficient chargePositive coefficientPositive)

end Max.ContactHeatWords
