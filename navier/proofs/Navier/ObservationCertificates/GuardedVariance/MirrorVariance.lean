import Navier.ObservationCertificates.AdaptiveVariance.Suffix

/-! The two cuts change the polarity of the second validator's terminal shift.
Mirroring keeps the second moments equal, so the squared means detect joint
acceptance. The payoff stored on each branch is an integer. -/

namespace Navier.ObservationCertificates.GuardedVariance

open AdaptiveVariance
open scoped BigOperators

abbrev MirrorBranch := Bool × Bool

def acceptanceIndicator (accepted : Bool) : ℤ := if accepted then 1 else 0

private def sign (negative : Bool) : ℤ := if negative then -1 else 1

/-- The first bit chooses the validator and the second bit chooses its sign.
In the second cut, the second validator uses a negative terminal shift. -/
def terminalPayoff (secondCut : Bool) (counter : Bool → ℤ) (accepted : Bool → Bool)
    (branch : MirrorBranch) : ℤ :=
  sign branch.2 * counter branch.1 +
    sign (secondCut && branch.1) * acceptanceIndicator (accepted branch.1)

theorem terminalPayoff_eq (secondCut : Bool) (counter : Bool → ℤ) (accepted : Bool → Bool)
    (branch : MirrorBranch) :
    terminalPayoff secondCut counter accepted branch =
      (if branch.2 then -counter branch.1 else counter branch.1) +
        (if accepted branch.1 then if secondCut && branch.1 then -1 else 1 else 0) := by
  cases hSign : branch.2 <;> cases hShift : (secondCut && branch.1) <;>
    cases hAccept : accepted branch.1 <;>
    simp only [terminalPayoff, sign, acceptanceIndicator, hSign, hShift, hAccept,
      Bool.false_eq_true, if_false, if_true, one_mul, neg_one_mul, mul_zero, add_zero]

def uniformPayoffLaw (payoff : MirrorBranch → ℤ) : PathSublaw Unit MirrorBranch where
  paths :=
    { state := fun _ => ()
      payoff := fun branch => payoff branch
      weight := fun _ => 1 / 4 }
  nonneg _ := by
    change (0 : ℚ) ≤ 1 / 4
    decide +kernel
  mass_le_one := by
    change (∑ _ : MirrorBranch, (1 / 4 : ℚ)) ≤ 1
    decide +kernel

theorem uniformPayoffLaw_normalized (payoff : MirrorBranch → ℤ) :
    (uniformPayoffLaw payoff).mass = 1 := by
  change (∑ _ : MirrorBranch, (1 / 4 : ℚ)) = 1
  decide +kernel

def terminalLaw (secondCut : Bool) (counter : Bool → ℤ) (accepted : Bool → Bool) :
    PathSublaw Unit MirrorBranch :=
  uniformPayoffLaw (terminalPayoff secondCut counter accepted)

private theorem expect_terminal (secondCut : Bool) (counter : Bool → ℤ) (accepted : Bool → Bool)
    (f : ℚ → ℚ) :
    (terminalLaw secondCut counter accepted).paths.expect (fun _ payoff => f payoff) =
      (f ((counter false : ℚ) + (acceptanceIndicator (accepted false) : ℚ)) +
        f (-(counter false : ℚ) + (acceptanceIndicator (accepted false) : ℚ)) +
        (f ((counter true : ℚ) + (sign secondCut : ℚ) * (acceptanceIndicator (accepted true) : ℚ)) +
          f (-(counter true : ℚ) +
            (sign secondCut : ℚ) * (acceptanceIndicator (accepted true) : ℚ)))) / 4 := by
  simp only [WeightedPaths.expect, terminalLaw, uniformPayoffLaw, Fintype.sum_prod_type, Fintype.sum_bool,
    terminalPayoff, Int.cast_add, Int.cast_mul, sign, Bool.and_false, Bool.and_true,
    if_false, if_true, Bool.false_eq_true, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
  ring

theorem terminal_means (counter : Bool → ℤ) (accepted : Bool → Bool) :
    (terminalLaw false counter accepted).paths.expect (fun _ payoff => payoff) =
      ((acceptanceIndicator (accepted false) : ℚ) + (acceptanceIndicator (accepted true) : ℚ)) / 2 ∧
    (terminalLaw true counter accepted).paths.expect (fun _ payoff => payoff) =
      ((acceptanceIndicator (accepted false) : ℚ) - (acceptanceIndicator (accepted true) : ℚ)) / 2 := by
  constructor <;> rw [expect_terminal] <;> simp only [sign, Bool.false_eq_true, if_false, if_true,
    Int.cast_one, Int.cast_neg] <;> ring

theorem terminal_second_eq (counter : Bool → ℤ) (accepted : Bool → Bool) :
    (terminalLaw false counter accepted).paths.expect (fun _ payoff => payoff ^ 2) =
      (terminalLaw true counter accepted).paths.expect (fun _ payoff => payoff ^ 2) := by
  rw [expect_terminal, expect_terminal]
  simp only [sign, Bool.false_eq_true, if_false, if_true, Int.cast_one, Int.cast_neg]
  ring

def uniformPayoffVariance (payoff : MirrorBranch → ℤ) : ℚ :=
  (uniformPayoffLaw payoff).pathVariance ([] : List (RoutedTable Unit Unit)) (by simp)
    (uniformPayoffLaw_normalized payoff)

def terminalVariance (secondCut : Bool) (counter : Bool → ℤ) (accepted : Bool → Bool) : ℚ :=
  uniformPayoffVariance (terminalPayoff secondCut counter accepted)

private theorem terminalVariance_eq (secondCut : Bool) (counter : Bool → ℤ) (accepted : Bool → Bool) :
    terminalVariance secondCut counter accepted =
      (terminalLaw secondCut counter accepted).paths.expect (fun _ payoff => payoff ^ 2) -
        ((terminalLaw secondCut counter accepted).paths.expect (fun _ payoff => payoff)) ^ 2 := by
  rw [terminalVariance, uniformPayoffVariance, PathSublaw.pathVariance_eq_polynomial]
  rfl

/-- Polarization of the squared mean detects acceptance by both validators. -/
theorem terminalVariance_difference (counter : Bool → ℤ) (accepted : Bool → Bool) :
    terminalVariance false counter accepted - terminalVariance true counter accepted =
      -(acceptanceIndicator (accepted false) : ℚ) * (acceptanceIndicator (accepted true) : ℚ) := by
  rw [terminalVariance_eq, terminalVariance_eq, terminal_second_eq,
    (terminal_means counter accepted).1, (terminal_means counter accepted).2]
  ring

theorem terminalVariance_ne_iff_accept_both (counter : Bool → ℤ) (accepted : Bool → Bool) :
    terminalVariance false counter accepted ≠ terminalVariance true counter accepted ↔
      accepted false = true ∧ accepted true = true := by
  rw [← sub_ne_zero, terminalVariance_difference]
  cases hA : accepted false <;> cases hB : accepted true <;> simp_all [acceptanceIndicator]

/-- Cleanup to zero gives the exact distinguishing variances zero and one. -/
theorem terminalVariance_cleanup :
    terminalVariance false (fun _ => 0) (fun _ => true) = 0 ∧
      terminalVariance true (fun _ => 0) (fun _ => true) = 1 := by
  decide +kernel

end Navier.ObservationCertificates.GuardedVariance
