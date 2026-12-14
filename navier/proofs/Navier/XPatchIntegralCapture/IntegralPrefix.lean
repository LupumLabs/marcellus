import Navier.XPatchIntegralCapture.IntegralBase
import Navier.XPatchIntegralCapture.IntegralMode

/-! Ordered signed tangent sums and separate counts for modes, phases and debits. -/

open Aeneas Aeneas.Std Finset NavierXPatchIntegralCapture

namespace Navier.XPatchIntegralCapture.IntegralPrefix

open cartesian.stokes3.stress.patch (TurnSpan3)
open cartesian.stokes3.stress.patch.weights (WeightWork)
open IntegralControl (band wholePeriod)
open IntegralMode (Contribution)
open IntegralBase (spanValue)
open Navier.Grid3.XPatchPressure (integral integratedMode)

set_option autoImplicit false

local notation "Q" => (2 : ℝ)^48

def phaseMode (span : TurnSpan3) (m : ℕ) : ℕ := if wholePeriod span m then 0 else 1

def phaseModes (span : TurnSpan3) (visited : ℕ) : ℕ := ∑ j ∈ range visited, phaseMode span (j+1)

theorem phaseModes_next (span : TurnSpan3) (k : ℕ) :
    phaseModes span (k+1) = phaseModes span k + phaseMode span (k+1) := by
  simp only [phaseModes,sum_range_succ]

theorem phaseModes_le (span : TurnSpan3) (visited : ℕ) : phaseModes span visited ≤ visited := by
  calc
    _ ≤ ∑ _ ∈ range visited, 1 := by
      apply sum_le_sum
      intro j _
      unfold phaseMode
      split <;> omega
    _ = _ := by simp

structure Processed (span : TurnSpan3) (initial current : WeightWork) (visited : ℕ) : Prop where
  modes : current.modes.val = initial.modes.val + visited
  calls : current.calls.val = initial.calls.val + 2 * phaseModes span visited
  spent : current.budget.remaining.val + visited + 2 * phaseModes span visited = initial.budget.remaining.val
  observed : current.budget.observations = initial.budget.observations.map
    (List.drop (visited + phaseModes span visited))

def signedPrefix (base : ℤ) (terms : ℕ → ℤ) (visited : ℕ) : ℤ := base + ∑ j ∈ range visited, terms (j+1)

structure Prefix (span : TurnSpan3) (count : Usize) (start : ℝ) (index : Fin count.val)
    (initial current : WeightWork) (baseLow baseHigh lower upper : I128) (visited : ℕ)
    (terms : ℕ → ℤ × ℤ) : Prop where
  processed : Processed span initial current visited
  lowerExact : lower.val = signedPrefix baseLow.val (fun j => (terms j).1) visited
  upperExact : upper.val = signedPrefix baseHigh.val (fun j => (terms j).2) visited
  enclosed : ∀ k, k < visited → Contribution (integratedMode count.val (k+1) start (spanValue span) index)
    (terms (k+1)).1 (terms (k+1)).2

private theorem word_extension (base : ℤ) (terms : ℕ → ℤ × ℤ) (projection : ℤ × ℤ → ℤ)
    (k : ℕ) (entry : ℤ × ℤ) :
    signedPrefix base (fun j => projection (Function.update terms (k+1) entry j)) (k+1) =
      signedPrefix base (fun j => projection (terms j)) k + projection entry := by
  simp only [signedPrefix,sum_range_succ,Function.update_self,add_assoc]
  congr 2
  apply sum_congr rfl
  intro j member
  rw [Function.update_of_ne (by have := mem_range.mp member; omega)]

theorem Prefix.next {span : TurnSpan3} {count : Usize} {start : ℝ} {index : Fin count.val}
    {initial current after : WeightWork} {baseLow baseHigh lower upper nextLow nextHigh : I128}
    {k : ℕ} {terms : ℕ → ℤ × ℤ}
    (prior : Prefix span count start index initial current baseLow baseHigh lower upper k terms)
    (entry : ℤ × ℤ)
    (modes : after.modes.val = current.modes.val + 1)
    (calls : after.calls.val = current.calls.val + 2 * phaseMode span (k+1))
    (spent : after.budget.remaining.val + 1 + 2 * phaseMode span (k+1) = current.budget.remaining.val)
    (observed : after.budget.observations = initial.budget.observations.map
      (List.drop (k + 1 + phaseModes span (k+1))))
    (lowerValue : nextLow.val = lower.val + entry.1) (upperValue : nextHigh.val = upper.val + entry.2)
    (term : Contribution (integratedMode count.val (k+1) start (spanValue span) index) entry.1 entry.2) :
    Prefix span count start index initial after baseLow baseHigh nextLow nextHigh (k+1)
      (Function.update terms (k+1) entry) := by
  refine ⟨⟨?_,?_,?_,observed⟩,?_,?_,?_⟩
  · rw [modes,prior.processed.modes]; omega
  · rw [calls,prior.processed.calls,phaseModes_next]; omega
  · have := prior.processed.spent
    rw [phaseModes_next]
    omega
  · rw [lowerValue,prior.lowerExact,word_extension baseLow.val terms Prod.fst]
  · rw [upperValue,prior.upperExact,word_extension baseHigh.val terms Prod.snd]
  · intro j member
    by_cases fresh : j = k
    · subst j
      simpa only [Function.update_self] using term
    · have earlier : j < k := by omega
      have distinct : j+1 ≠ k+1 := by omega
      simpa only [Function.update_of_ne distinct] using prior.enclosed j earlier

private theorem prefix_cap (base : ℤ) (fits : -(2^48) ≤ base ∧ base ≤ 2^48)
    (term : ℕ → ℤ) (k : ℕ)
    (bounded : ∀ j, j < k → -(2^63) ≤ term (j+1) ∧ term (j+1) ≤ 2^63) :
    -(2^48 + (k : ℤ)*2^63) ≤ signedPrefix base term k ∧ signedPrefix base term k ≤ 2^48 + (k : ℤ)*2^63 := by
  induction k with
  | zero => simpa [signedPrefix] using fits
  | succ k ih =>
    have prev := ih (fun j earlier => bounded j (by omega))
    have last := bounded k (by omega)
    rw [signedPrefix, sum_range_succ, ← add_assoc]
    change -(2^48 + (↑(k+1) : ℤ)*2^63) ≤ signedPrefix base term k + term (k+1) ∧
      signedPrefix base term k + term (k+1) ≤ 2^48 + (↑(k+1) : ℤ)*2^63
    push_cast
    omega

theorem Prefix.caps {span : TurnSpan3} {count : Usize} {start : ℝ} {index : Fin count.val}
    {initial current : WeightWork} {baseLow baseHigh lower upper : I128}
    {k : ℕ} {terms : ℕ → ℤ × ℤ}
    (prior : Prefix span count start index initial current baseLow baseHigh lower upper k terms)
    (lowerFits : -(2^48) ≤ baseLow.val ∧ baseLow.val ≤ 2^48)
    (upperFits : -(2^48) ≤ baseHigh.val ∧ baseHigh.val ≤ 2^48) (kSmall : k ≤ 2^52) :
    (-(2^117) ≤ lower.val ∧ lower.val ≤ 2^117) ∧ (-(2^117) ≤ upper.val ∧ upper.val ≤ 2^117) := by
  have small : (k : ℤ) ≤ 2^52 := by exact_mod_cast kSmall
  have left := prefix_cap _ lowerFits (fun j => (terms j).1) k (fun j h => (prior.enclosed j h).lowerBound)
  have right := prefix_cap _ upperFits (fun j => (terms j).2) k (fun j h => (prior.enclosed j h).upperBound)
  rw [prior.lowerExact,prior.upperExact]
  omega

private theorem scale_prefix (base : ℤ) (terms : ℕ → ℤ) (k : ℕ) :
    ((signedPrefix base terms k : ℤ) : ℝ)/Q = (base : ℝ)/Q + ∑ j ∈ range k, ((terms (j+1) : ℤ) : ℝ)/Q := by
  simp only [signedPrefix,Int.cast_add,Int.cast_sum,add_div,sum_div]

theorem Prefix.bounds {span : TurnSpan3} {count : Usize} {start : ℝ} {index : Fin count.val}
    {initial current : WeightWork} {baseLow baseHigh lower upper : I128} {terms : ℕ → ℤ × ℤ}
    (complete : Prefix span count start index initial current baseLow baseHigh lower upper (band count) terms)
    (baseLo : (baseLow.val : ℝ)/Q ≤ spanValue span) (baseHi : spanValue span ≤ (baseHigh.val : ℝ)/Q) :
    ((lower.val : ℝ)/count.val)/Q ≤ integral count.val start (spanValue span) index ∧
      integral count.val start (spanValue span) index ≤ ((upper.val : ℝ)/count.val)/Q := by
  have nonneg : 0 ≤ (count.val : ℝ) := by positivity
  have lo := sum_le_sum (s := range (band count)) (fun j member => (complete.enclosed j (mem_range.mp member)).enclosed.1)
  have hi := sum_le_sum (s := range (band count)) (fun j member => (complete.enclosed j (mem_range.mp member)).enclosed.2)
  constructor
  · rw [div_div,mul_comm,← div_div,complete.lowerExact,scale_prefix,integral]
    exact div_le_div_of_nonneg_right (add_le_add baseLo lo) nonneg
  · rw [div_div,mul_comm,← div_div,complete.upperExact,scale_prefix,integral]
    exact div_le_div_of_nonneg_right (add_le_add baseHi hi) nonneg

end Navier.XPatchIntegralCapture.IntegralPrefix

/-- info: 'Navier.XPatchIntegralCapture.IntegralPrefix.Prefix.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.IntegralPrefix.Prefix.next

/-- info: 'Navier.XPatchIntegralCapture.IntegralPrefix.Prefix.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchIntegralCapture.IntegralPrefix.Prefix.bounds
