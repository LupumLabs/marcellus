import Navier.FreeSurface.ResidualArithmetic

/-! Guarded construction of the emitted nonnegative rational. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic

namespace Navier.FreeSurface.ResidualRational

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

abbrev Stored := free_surface.residual.NonnegativeRational
abbrev Stage := free_surface.residual.Stage
abbrev Refusal := free_surface.residual.Refusal

def numeratorValue (out : Stored) : Nat := natValue out.numerator
def denominatorValue (out : Stored) : Nat := natValue out.denominator
def value (out : Stored) : ℚ := (numeratorValue out : ℚ) / denominatorValue out

def ZeroNormalized (out : Stored) : Prop :=
  out.numerator = reference.Register.ZERO 64#usize ∧ denominatorValue out = 1

def PositiveReply (input : Natural) (stage : Stage)
    (reply : core.result.Result (reference.NonZeroRegister 64#usize) Refusal) : Prop :=
  match reply with
  | .Ok out => out = input ∧ 0 < natValue input
  | .Err error => error = .ArithmeticInvariant stage ∧ natValue input = 0

theorem positive_equation (input : Natural) (stage : Stage) :
    free_surface.residual.positive input stage = ok
      (if natValue input = 0 then .Err (.ArithmeticInvariant stage) else .Ok input) := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (Navier.SourceProofs.Arithmetic.nonzero_new_spec input)
  change reply = if natValue input = 0 then none else some input at meaning
  rw [meaning] at called
  change reference.NonZeroRegister.new input = ok (if natValue input = 0 then none else some input) at called
  by_cases zero : natValue input = 0
  · simp only [free_surface.residual.positive, called, if_pos zero, bind_tc_ok]
  · simp only [free_surface.residual.positive, called, if_neg zero, bind_tc_ok]

theorem positive_spec (input : Natural) (stage : Stage) :
    free_surface.residual.positive input stage ⦃ reply => PositiveReply input stage reply ⦄ := by
  rw [positive_equation]
  by_cases zero : natValue input = 0
  · simp only [if_pos zero, spec_ok, PositiveReply]
    exact ⟨True.intro, zero⟩
  · simp only [if_neg zero, spec_ok, PositiveReply]
    exact ⟨True.intro, by omega⟩

def NewReply (numerator : Signed) (denominator : Natural) (stage : Stage)
    (reply : core.result.Result Stored Refusal) : Prop :=
  match reply with
  | .Ok out => numerator.negative = false ∧ 0 < natValue denominator ∧ 0 < denominatorValue out ∧
      value out = (signedValue numerator : ℚ) / natValue denominator ∧
      (natValue numerator.magnitude = 0 → ZeroNormalized out) ∧
      (natValue numerator.magnitude ≠ 0 → out.numerator = numerator.magnitude ∧ out.denominator = denominator)
  | .Err error => error = .ArithmeticInvariant stage ∧
      (numerator.negative = true ∨ natValue denominator = 0)

theorem numerator_accessor (out : Stored) :
    free_surface.residual.NonnegativeRational.impl.numerator out = ok out.numerator := by
  unfold free_surface.residual.NonnegativeRational.impl.numerator
  rfl

theorem denominator_accessor (out : Stored) :
    free_surface.residual.NonnegativeRational.impl.denominator out = ok out.denominator := by
  unfold free_surface.residual.NonnegativeRational.impl.denominator
  rfl

theorem new_spec (numerator : Signed) (denominator : Natural) (stage : Stage) :
    free_surface.residual.NonnegativeRational.new numerator denominator stage ⦃ reply =>
      NewReply numerator denominator stage reply ⦄ := by
  simp only [free_surface.residual.NonnegativeRational.new, is_negative_spec, bind_tc_ok]
  cases negative : numerator.negative with
  | true =>
    simp only [↓reduceIte, spec_ok, NewReply]
    exact ⟨True.intro, Or.inl negative⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨reply, called, meaning⟩ := spec_imp_exists (positive_spec denominator stage)
    rw [called, bind_tc_ok]
    cases reply with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok, NewReply]
      exact ⟨meaning.1, Or.inr meaning.2⟩
    | Ok nonzero =>
      obtain ⟨same, positive⟩ := meaning
      subst nonzero
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, magnitude_spec]
      obtain ⟨zero, zero_call, correct⟩ := spec_imp_exists (is_zero_spec numerator.magnitude)
      change reference.Register.is_zero numerator.magnitude = ok zero at zero_call
      rw [zero_call, bind_tc_ok]
      cases zero with
      | true =>
        have magnitude_zero : natValue numerator.magnitude = 0 := correct.mp rfl
        have signed_zero : signedValue numerator = 0 := by
          simp only [signedValue, negative, Bool.false_eq_true, ↓reduceIte, magnitude_zero, Int.natCast_zero]
        obtain ⟨one, natural_call, one_value⟩ := spec_imp_exists (natural_spec 1#u64)
        have one_exact : natValue one = 1 := by simpa using one_value
        have one_positive : free_surface.residual.positive one stage = ok (.Ok one) := by
          rw [positive_equation, if_neg (by omega : natValue one ≠ 0)]
        simp only [↓reduceIte, natural_call, bind_tc_ok, one_positive, spec_ok, NewReply]
        refine ⟨negative, positive, ?_, ?_, ?_, ?_⟩
        · simpa only [denominatorValue, one_exact] using (by decide : (0 : Nat) < 1)
        · simp only [value, numeratorValue, denominatorValue, zero_value, one_exact,
            signed_zero, Int.cast_zero, Nat.cast_zero, Nat.cast_one, zero_div]
        · exact fun _ => ⟨rfl, one_exact⟩
        · intro impossible
          exact False.elim (impossible magnitude_zero)
      | false =>
        have magnitude_nonzero : natValue numerator.magnitude ≠ 0 := by
          intro empty
          have impossible := correct.mpr empty
          cases impossible
        have cloned : reference.Register.Insts.CoreCloneClone.clone numerator.magnitude = ok numerator.magnitude :=
          Navier.SourceProofs.Arithmetic.clone_spec numerator.magnitude
        simp only [Bool.false_eq_true, ↓reduceIte, cloned, bind_tc_ok, spec_ok, NewReply]
        refine ⟨negative, positive, positive, ?_, ?_, fun _ => ⟨True.intro, True.intro⟩⟩
        · simp only [value, numeratorValue, denominatorValue, signedValue, negative,
            Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
        · intro impossible
          exact False.elim (magnitude_nonzero impossible)

theorem new_success (numerator : Signed) (denominator : Natural) (stage : Stage) (out : Stored)
    (actual : free_surface.residual.NonnegativeRational.new numerator denominator stage = ok (.Ok out)) :
    numerator.negative = false ∧ 0 < natValue denominator ∧ 0 < denominatorValue out ∧
      value out = (signedValue numerator : ℚ) / natValue denominator ∧
      (natValue numerator.magnitude = 0 → ZeroNormalized out) ∧
      (natValue numerator.magnitude ≠ 0 → out.numerator = numerator.magnitude ∧ out.denominator = denominator) := by
  have correct := new_spec numerator denominator stage
  rw [actual] at correct
  exact correct

theorem new_success_iff (numerator : Signed) (denominator : Natural) (stage : Stage) :
    (∃ out, free_surface.residual.NonnegativeRational.new numerator denominator stage = ok (.Ok out)) ↔
      numerator.negative = false ∧ 0 < natValue denominator := by
  constructor
  · rintro ⟨out, actual⟩
    have correct := new_success numerator denominator stage out actual
    exact ⟨correct.1, correct.2.1⟩
  · intro guards
    obtain ⟨reply, called, meaning⟩ := spec_imp_exists (new_spec numerator denominator stage)
    cases reply with
    | Ok out => exact ⟨out, called⟩
    | Err error =>
      rcases meaning.2 with negative | empty
      · rw [guards.1] at negative
        cases negative
      · omega

theorem new_refusal_iff (numerator : Signed) (denominator : Natural) (stage : Stage) :
    free_surface.residual.NonnegativeRational.new numerator denominator stage =
        ok (.Err (.ArithmeticInvariant stage)) ↔
      numerator.negative = true ∨ natValue denominator = 0 := by
  constructor
  · intro actual
    have correct := new_spec numerator denominator stage
    rw [actual] at correct
    exact correct.2
  · intro refused
    obtain ⟨reply, called, meaning⟩ := spec_imp_exists (new_spec numerator denominator stage)
    cases reply with
    | Err error => simpa only [meaning.1] using called
    | Ok out =>
      rcases refused with negative | empty
      · rw [meaning.1] at negative
        cases negative
      · have positive := meaning.2.1
        omega

theorem normalized_zero_value (out : Stored) (normalized : ZeroNormalized out) : value out = 0 := by
  simp only [value, numeratorValue, normalized.1, zero_value, Nat.cast_zero, zero_div]

theorem value_nonnegative (out : Stored) : 0 ≤ value out := by
  unfold value
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end
end Navier.FreeSurface.ResidualRational
