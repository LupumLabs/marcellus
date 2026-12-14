import Navier.Stokes3OriginalPhasesCapture.Source

/-! The complete ordered `problem::encode` format on the emitted problem fields. -/

namespace Navier.Stokes3ProblemIdCapture

open Aeneas Aeneas.Std Result
open Navier.Stokes3OriginalPhasesCapture
open Navier.FreeSurfaceResponseResidualSource.ClockWordTransport (readAt)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.certificate.problem
  (AxisPressure3 FieldClass ForcingConvention GaugeRule TerminalMode3 TerminalProblem3)
open NavierStokes3OriginalPhasesCapture.cartesian.stokes3.stress.patch.initial_pressure.rational (ExactRational3)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch (RationalTurn3)

set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- The retained big-endian byte words of a fixed-width unsigned bit pattern. -/
def fixedBytes : ℕ → ℕ → Bytes
  | 0, _ => []
  | width + 1, value => fixedBytes width (value / 256) ++ [value % 256]

theorem fixed_length (width value : ℕ) : (fixedBytes width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp [fixedBytes, ih]

private theorem fixed_value (width value : ℕ) (fits : value < 256 ^ width) :
    bigEndianValue (fixedBytes width value) = value := by
  induction width generalizing value with
  | zero =>
    have zero : value = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp fits)
    simp [fixedBytes, bigEndianValue, zero]
  | succ width ih =>
    have small : value / 256 < 256 ^ width :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).2 (by simpa only [pow_succ] using fits)
    change bigEndianValue (fixedBytes width (value / 256) ++ [value % 256]) = value
    have fold : bigEndianValue (fixedBytes width (value / 256) ++ [value % 256]) =
        256 * bigEndianValue (fixedBytes width (value / 256)) + value % 256 := by
      simp [bigEndianValue, List.foldl_append]
    rw [fold, ih _ small, Nat.add_comm]
    exact Nat.mod_add_div _ _

private theorem trimmed_value (bytes : Bytes) :
    bigEndianValue (bytes.dropWhile (· == 0)) = bigEndianValue bytes := by
  induction bytes with
  | nil => rfl
  | cons first rest ih =>
    by_cases zero : first = 0
    · subst first
      simpa [bigEndianValue, List.dropWhile] using ih
    · have flag : (first == 0) = false := by
        cases eq : first == 0
        · rfl
        · exact (zero (eq_of_beq eq)).elim
      simp [List.dropWhile, flag]

/-- `Encoder::natural` skips any high zero bytes before writing the magnitude. -/
def minimalBytes (width value : ℕ) : Bytes := (fixedBytes width value).dropWhile (· == 0)

theorem minimal_value (width value : ℕ) (fits : value < 256 ^ width) :
    bigEndianValue (minimalBytes width value) = value :=
  (trimmed_value _).trans (fixed_value width value fits)

private theorem trim_length (bytes : Bytes) : (bytes.dropWhile (· == 0)).length ≤ bytes.length := by
  induction bytes with
  | nil => simp
  | cons first rest ih =>
    by_cases zero : first = 0
    · simpa [List.dropWhile, zero] using ih.trans (Nat.le_succ rest.length)
    · have flag : (first == 0) = false := by
        cases eq : first == 0
        · rfl
        · exact (zero (eq_of_beq eq)).elim
      simp [List.dropWhile, flag]

theorem minimal_length (width value : ℕ) : (minimalBytes width value).length ≤ width := by
  exact (trim_length (fixedBytes width value)).trans_eq (fixed_length width value)

private def rationalCode (width : ℕ) (negative : Bool) (numerator denominator : ℕ) : RationalCode :=
  let common := Nat.gcd numerator denominator
  ⟨if negative && (numerator != 0) then 1 else 0,
    minimalBytes width (numerator / common), minimalBytes width (denominator / common)⟩

def exactRationalCode (value : ExactRational3) : RationalCode :=
  rationalCode 16 (decide (value.n.val < 0)) value.n.val.natAbs value.d.val.natAbs

def turnCode (value : RationalTurn3) : RationalCode :=
  rationalCode 4 false value.numerator.val value.denominator.val

private theorem turn_values (word : RationalTurn3) (coprime : word.numerator.val.Coprime word.denominator.val) :
    bigEndianValue (turnCode word).numerator = word.numerator.val ∧
    bigEndianValue (turnCode word).denominator = word.denominator.val := by
  have num : word.numerator.val < 256 ^ 4 := word.numerator.lt_succ_max
  have den : word.denominator.val < 256 ^ 4 := word.denominator.lt_succ_max
  simp only [turnCode, rationalCode, coprime.gcd_eq_one, Nat.div_one]
  exact ⟨minimal_value _ _ num, minimal_value _ _ den⟩

private def frequencyByteWords (word : I32) : Bytes := fixedBytes 4 word.bv.toNat

private theorem concat_length {A : Type} (encode : A → Bytes) (width : ℕ)
    (fixed : ∀ value, (encode value).length = width) (values : List A) :
    (values.flatMap encode).length = values.length * width := by
  induction values with
  | nil => simp
  | cons value values ih => simp [fixed, ih, Nat.succ_mul, Nat.add_comm]

def modeCode (mode : TerminalMode3) : ModeCode where
  frequency := ⟨mode.sine.frequency.val.flatMap frequencyByteWords, by
    rw [concat_length frequencyByteWords 4 (fun word => fixed_length 4 word.bv.toNat), mode.sine.frequency.property]
    rfl⟩
  velocity := ⟨mode.sine.velocity.val.map exactRationalCode, by
    rw [List.length_map, mode.sine.velocity.property]; rfl⟩
  phase := turnCode mode.sine.phase
  pressure := exactRationalCode mode.pressure

private def axisPressureBytes (term : AxisPressure3) : Bytes :=
  (exactRationalCode term.amplitude).bytes ++ (turnCode term.phase).bytes

private def gaugeByte : GaugeRule → ℕ
  | .MeanZero => 1

private def forcingByte : ForcingConvention → ℕ
  | .StationaryLinearReference => 1

private def fieldByte : FieldClass → ℕ
  | .Complex => 1
  | .Real => 2

/-- Both three-slot catalogues use the original written order and are
followed by the gauge, forcing and field bytes. -/
def encodedProblem (problem : TerminalProblem3) : ProblemCode where
  leading := ⟨problem.lengths.val.map exactRationalCode ++
    [exactRationalCode problem.viscosity, exactRationalCode problem.time], by
      rw [List.length_append, List.length_map, problem.lengths.property]; rfl⟩
  mode := fun i => modeCode (readAt problem.modes i)
  suffix := problem.axis_pressure.val.flatMap axisPressureBytes ++
    [gaugeByte problem.gauge, forcingByte problem.forcing, fieldByte problem.field]

/-- The native turn constructor ensures a positive reduced residue. -/
def CanonicalModeTurns (problem : TerminalProblem3) : Prop :=
  ∀ i : Fin 3, let turn := phaseAt problem i
    turn.numerator.val < turn.denominator.val ∧ turn.numerator.val.Coprime turn.denominator.val

theorem encoded_problem_phase_codes (problem : TerminalProblem3) (turns : CanonicalModeTurns problem) :
    StoredPhaseCodes (encodedProblem problem) (storedPhases problem) := by
  intro i
  rw [stored_phases_map, Navier.FreeSurfaceResponseResidualSource.ClockWordTransport.map_read]
  exact turn_values (phaseAt problem i) (turns i).2

/-- The remaining encoder contact relates the actual stored bytes to the
complete deterministic source-format computation on the same object. -/
def NativeIdWritten (problem : TerminalProblem3) : Prop :=
  problemIdBytes problem = (encodedProblem problem).bytes

end Navier.Stokes3ProblemIdCapture

/-- info: 'Navier.Stokes3ProblemIdCapture.encoded_problem_phase_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdCapture.encoded_problem_phase_codes
