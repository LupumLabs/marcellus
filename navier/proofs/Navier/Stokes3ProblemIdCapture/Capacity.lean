import Navier.Stokes3ProblemIdCapture.Bytes

/-! Width of the complete canonical identity, including all ordered fields. -/

namespace Navier.Stokes3ProblemIdCapture

open Aeneas Aeneas.Std
open Navier.Stokes3OriginalPhasesCapture (Bytes RationalCode ModeCode problemTag problemIdBytes StoredProblemEncoding)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.problem (TerminalMode3 TerminalProblem3 AxisPressure3)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.stress.patch.initial_pressure.rational (ExactRational3)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch (RationalTurn3)

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem rational_bound (value : RationalCode) (width : ℕ)
    (num : value.numerator.length ≤ width) (den : value.denominator.length ≤ width) :
    value.bytes.length ≤ 5 + 2 * width := by
  simp only [RationalCode.bytes, Navier.Stokes3OriginalPhasesCapture.prefixed, List.length_cons, List.length_append]
  omega

private theorem exact_bound (value : ExactRational3) : (exactRationalCode value).bytes.length ≤ 37 :=
  rational_bound _ 16 (minimal_length _ _) (minimal_length _ _)

private theorem turn_bound (value : RationalTurn3) : (turnCode value).bytes.length ≤ 13 :=
  rational_bound _ 4 (minimal_length _ _) (minimal_length _ _)

private theorem concat_bound {A : Type} (encode : A → Bytes) (width : ℕ) (values : List A)
    (within : ∀ value ∈ values, (encode value).length ≤ width) :
    (values.flatMap encode).length ≤ values.length * width := by
  induction values with
  | nil => simp
  | cons first rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have a := within first (by simp)
    have b := ih (fun x inside => within x (List.mem_cons_of_mem _ inside))
    omega

private theorem three_velocity (mode : TerminalMode3) :
    ((modeCode mode).velocity.val.flatMap RationalCode.bytes).length ≤ 111 := by
  have bound := concat_bound RationalCode.bytes 37 (modeCode mode).velocity.val (by
    intro value member
    change value ∈ mode.sine.velocity.val.map exactRationalCode at member
    obtain ⟨word, _, rfl⟩ := List.mem_map.mp member
    exact exact_bound word)
  simpa only [(modeCode mode).velocity.property] using bound

private theorem mode_bound (mode : TerminalMode3) : (modeCode mode).bytes.length ≤ 173 := by
  let code := modeCode mode
  have vel := three_velocity mode
  have phase := turn_bound mode.sine.phase
  have pressure := exact_bound mode.pressure
  change code.phase.bytes.length ≤ 13 at phase
  change code.pressure.bytes.length ≤ 37 at pressure
  change (code.frequency.val ++ code.velocity.val.flatMap RationalCode.bytes ++ code.phase.bytes ++ code.pressure.bytes).length ≤ 173
  simp only [List.length_append, code.frequency.property]
  change (code.velocity.val.flatMap RationalCode.bytes).length ≤ 111 at vel
  omega

private theorem leading_bound (problem : TerminalProblem3) :
    ((encodedProblem problem).leading.val.flatMap RationalCode.bytes).length ≤ 185 := by
  let code := encodedProblem problem
  have bound := concat_bound RationalCode.bytes 37 code.leading.val (by
    intro value member
    change value ∈ problem.lengths.val.map exactRationalCode ++
      [exactRationalCode problem.viscosity, exactRationalCode problem.time] at member
    rw [List.mem_append] at member
    rcases member with member | member
    · obtain ⟨word, _, rfl⟩ := List.mem_map.mp member
      exact exact_bound word
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact exact_bound problem.viscosity
      · exact exact_bound problem.time)
  simpa only [code.leading.property] using bound

private theorem axes_bound (problem : TerminalProblem3) : (encodedProblem problem).suffix.length ≤ 153 := by
  have last := problem.axis_pressure.property
  change problem.axis_pressure.val.length = 3 at last
  have total := concat_bound
    (fun term : AxisPressure3 => (exactRationalCode term.amplitude).bytes ++ (turnCode term.phase).bytes)
    50 problem.axis_pressure.val (by
      intro entry _
      simp only [List.length_append]
      exact Nat.add_le_add (exact_bound entry.amplitude) (turn_bound entry.phase))
  rw [last] at total
  unfold encodedProblem
  simp only [List.length_append, List.length_cons, List.length_nil]
  exact Nat.add_le_add_right total _

/-- The native 1024-byte capacity is sufficient for the complete stored layout. -/
theorem problem_code_width (problem : TerminalProblem3) : (encodedProblem problem).bytes.length ≤ 892 := by
  let code := encodedProblem problem
  have header := leading_bound problem
  have m0 : (code.mode 0).bytes.length ≤ 173 := mode_bound _
  have m1 : (code.mode 1).bytes.length ≤ 173 := mode_bound _
  have m2 : (code.mode 2).bytes.length ≤ 173 := mode_bound _
  have suffix := axes_bound problem
  change (code.leading.val.flatMap RationalCode.bytes).length ≤ 185 at header
  change code.suffix.length ≤ 153 at suffix
  change (problemTag ++ code.leading.val.flatMap RationalCode.bytes ++
    (3 :: (code.mode 0).bytes ++ (code.mode 1).bytes ++ (code.mode 2).bytes ++ code.suffix)).length ≤ 892
  simp only [List.length_append, List.length_cons, show problemTag.length = 34 by decide]
  omega

/-- The complete writer equation implies the length admission. Truncation of
an invalid length would expose 1024 bytes, exceeding any valid encoding. -/
theorem written_id_length (problem : TerminalProblem3) (written : NativeIdWritten problem) :
    problem.id.len.val ≤ problem.id.bytes.val.length ∧
    problem.id.len.val = (encodedProblem problem).bytes.length := by
  have size := congrArg List.length written
  simp only [problemIdBytes, List.length_map, List.length_take] at size
  have bound := problem_code_width problem
  have fits : problem.id.len.val ≤ problem.id.bytes.val.length := by
    by_contra! exceeds
    rw [min_eq_right exceeds.le, problem.id.bytes.property, show (1024#usize).val = 1024 by decide] at size
    omega
  exact ⟨fits, (min_eq_left fits).symm.trans size⟩

theorem stored_problem_encoding (problem : TerminalProblem3)
    (turns : CanonicalModeTurns problem) (written : NativeIdWritten problem) : StoredProblemEncoding problem :=
  ⟨(written_id_length problem written).1, encodedProblem problem, written, encoded_problem_phase_codes problem turns⟩

end Navier.Stokes3ProblemIdCapture

/-- info: 'Navier.Stokes3ProblemIdCapture.problem_code_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdCapture.problem_code_width

/-- info: 'Navier.Stokes3ProblemIdCapture.stored_problem_encoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdCapture.stored_problem_encoding
