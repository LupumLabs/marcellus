import Navier.Adapter
import Navier.Interval
import Navier.Transport.Flow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Exact stored-word reference. Native rate acquisition and clock subtraction
remain outside this mathematical boundary. -/

namespace Navier.Endpoint

open Navier.SourceProofs

abbrev NonnegativeWord := { word : Aeneas.Std.U64 // Word.Admitted word }

def decode (word : Aeneas.Std.U64) : ℚ :=
  (Word.magnitude word : ℚ) / (2 : ℚ) ^ 1074

theorem decode_nonneg (word : Aeneas.Std.U64) : 0 ≤ decode word := by
  unfold decode
  positivity

theorem decode_zero_iff (word : Aeneas.Std.U64) :
    decode word = 0 ↔ Word.magnitude word = 0 := by
  simp [decode]

structure Ring where
  cells : Nat
  minimum : 3 ≤ cells
  maximum : cells ≤ 64
  right : NonnegativeWord
  left : NonnegativeWord

abbrev State (ring : Ring) := Fin ring.cells → ℝ

def Ring.outgoing (ring : Ring) : ℚ := decode ring.right.val + decode ring.left.val

structure Field (ring : Ring) where
  input : Aeneas.Std.Slice NavierSource.F64
  shape : input.val.length = ring.cells
  admitted : ∀ i : Fin ring.cells, Word.Admitted (input.val[i.val]!).bits

def Field.word {ring : Ring} (field : Field ring) (i : Fin ring.cells) : NonnegativeWord :=
  ⟨(field.input.val[i.val]!).bits, field.admitted i⟩

def Field.rational {ring : Ring} (field : Field ring) (i : Fin ring.cells) : ℚ :=
  decode (field.word i).val

noncomputable def Field.real {ring : Ring} (field : Field ring) : State ring :=
  fun i => field.rational i

def Field.mass {ring : Ring} (field : Field ring) : ℚ := ∑ i, field.rational i

theorem Field.mass_nonneg {ring : Ring} (field : Field ring) : 0 ≤ field.mass := by
  exact Finset.sum_nonneg fun i _ => decode_nonneg (field.word i).val

theorem Field.copied_word {ring : Ring} (field : Field ring)
    (output : Aeneas.Std.Array Aeneas.Std.U64 64#usize)
    (copied : Adapter.Copied field.input output ring.cells) (i : Fin ring.cells) :
    output.val[i.val]! = (field.word i).val := copied i.val i.isLt

theorem Field.adapter_word {ring : Ring} (field : Field ring) (i : Fin ring.cells) :
    (Adapter.words field.input).val[i.val]! = (field.word i).val := by
  have inside : i.val < field.input.val.length := by rw [field.shape]; exact i.isLt
  simp [Adapter.words, Field.word, getElem!_pos, inside]

theorem positive_finite_admitted (value : NavierSource.F64)
    (positive : Interval.PositiveFinite value) : Word.Admitted value.bits := by
  refine ⟨Interval.positive_finite value positive, Or.inl ?_⟩
  unfold Interval.PositiveFinite at positive
  omega

def intervalWord (interval : Interval.AdmittedInterval) : NonnegativeWord :=
  ⟨interval.val.duration.bits, positive_finite_admitted _ interval.property.2⟩

theorem intervalWord_positive (interval : Interval.AdmittedInterval) :
    0 < decode (intervalWord interval).val := by
  have positive := interval.property.2
  have magnitude : 0 < Word.magnitude interval.val.duration.bits := by
    unfold Word.magnitude
    split_ifs with subnormal
    · unfold Interval.PositiveFinite at positive
      unfold Word.exponent at subnormal
      unfold Word.fraction
      omega
    · positivity
  unfold decode intervalWord
  exact div_pos (Nat.cast_pos.mpr magnitude) (by positivity)

structure Request where
  ring : Ring
  source : Field ring
  candidate : Field ring
  interval : Interval.AdmittedInterval

def Request.duration (request : Request) : ℚ := decode (intervalWord request.interval).val

theorem Request.duration_positive (request : Request) : 0 < request.duration :=
  intervalWord_positive request.interval

structure Policy where
  absolute : ℚ
  relative : ℚ
  absolute_nonneg : 0 ≤ absolute
  relative_nonneg : 0 ≤ relative

def Policy.threshold (policy : Policy) {ring : Ring} (source : Field ring) : ℚ :=
  policy.absolute + policy.relative * source.mass

theorem Policy.threshold_nonneg (policy : Policy) {ring : Ring} (source : Field ring) :
    0 ≤ policy.threshold source :=
  add_nonneg policy.absolute_nonneg (mul_nonneg policy.relative_nonneg source.mass_nonneg)

noncomputable section

def Ring.generatorLinear (ring : Ring) : State ring →ₗ[ℝ] State ring where
  toFun q i := (decode ring.right.val : ℝ) * q ((finRotate ring.cells).symm i) +
    (decode ring.left.val : ℝ) * q (finRotate ring.cells i) - (ring.outgoing : ℝ) * q i
  map_add' q r := by
    ext i
    dsimp
    ring
  map_smul' c q := by
    ext i
    dsimp
    ring

def Ring.generator (ring : Ring) : State ring →L[ℝ] State ring :=
  ring.generatorLinear.toContinuousLinearMap

theorem Ring.generator_apply (ring : Ring) (q : State ring) (i : Fin ring.cells) :
    ring.generator q i =
      (decode ring.right.val : ℝ) * q ((finRotate ring.cells).symm i) +
      (decode ring.left.val : ℝ) * q (finRotate ring.cells i) - (ring.outgoing : ℝ) * q i := rfl

theorem Ring.generator_constant (ring : Ring) (value : ℝ) :
    ring.generator (fun _ => value) = 0 := by
  ext i
  simp only [Ring.generator_apply, Ring.outgoing, Rat.cast_add, Pi.zero_apply]
  ring

theorem Ring.generator_zero_rates (ring : Ring)
    (right : Word.magnitude ring.right.val = 0) (left : Word.magnitude ring.left.val = 0) :
    ring.generator = 0 := by
  ext q i
  simp [Ring.generator_apply, Ring.outgoing, (decode_zero_iff _).mpr right,
    (decode_zero_iff _).mpr left]

theorem Ring.generator_mass (ring : Ring) (q : State ring) :
    ∑ i, ring.generator q i = 0 := by
  simp only [Ring.generator_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Equiv.sum_comp, Ring.outgoing, Rat.cast_add]
  ring

def Ring.endpoint (ring : Ring) (duration : ℝ) (source : State ring) : State ring :=
  (NormedSpace.exp (duration • ring.generator)) source

theorem exp_fixed {n : Nat} (operator : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (source : Fin n → ℝ) (stationary : operator source = 0) :
    (NormedSpace.exp operator) source = source :=
  Transport.exponential_fixed operator source stationary

theorem Ring.endpoint_zero (ring : Ring) (source : State ring) :
    ring.endpoint 0 source = source := by
  simp [Ring.endpoint]

theorem Ring.endpoint_stationary (ring : Ring) (duration : ℝ) (source : State ring)
    (stationary : ring.generator source = 0) :
    ring.endpoint duration source = source := by
  apply exp_fixed
  simp [stationary]

theorem Ring.endpoint_constant (ring : Ring) (duration value : ℝ) :
    ring.endpoint duration (fun _ => value) = fun _ => value :=
  ring.endpoint_stationary duration _ (ring.generator_constant value)

theorem Ring.endpoint_zero_rates (ring : Ring) (duration : ℝ) (source : State ring)
    (right : Word.magnitude ring.right.val = 0) (left : Word.magnitude ring.left.val = 0) :
    ring.endpoint duration source = source := by
  apply ring.endpoint_stationary
  rw [ring.generator_zero_rates right left]
  rfl

theorem Ring.endpoint_ode (ring : Ring) (duration : ℝ) (source : State ring) :
    HasDerivAt (fun time => ring.endpoint time source)
      (ring.generator (ring.endpoint duration source)) duration := by
  simpa [Ring.endpoint, mul_apply_eq_comp] using
    (hasDerivAt_exp_smul_const' ring.generator duration).clm_apply
      (hasDerivAt_const duration source)

def massMap (n : Nat) : (Fin n → ℝ) →L[ℝ] ℝ :=
  Transport.massMap n

theorem exp_preserves {n : Nat} (operator : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (observe : (Fin n → ℝ) →L[ℝ] ℝ) (source : Fin n → ℝ)
    (annihilates : ∀ q, observe (operator q) = 0) :
    observe ((NormedSpace.exp operator) source) = observe source :=
  Transport.exponential_preserves operator observe source annihilates

theorem Ring.endpoint_mass (ring : Ring) (duration : ℝ) (source : State ring) :
    ∑ i, ring.endpoint duration source i = ∑ i, source i := by
  apply exp_preserves (duration • ring.generator) (massMap ring.cells) source
  intro q
  change (∑ i, duration * ring.generator q i) = 0
  rw [← Finset.mul_sum, ring.generator_mass, mul_zero]

end
end Navier.Endpoint

/-- info: 'Navier.Endpoint.decode_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.decode_nonneg

/-- info: 'Navier.Endpoint.decode_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.decode_zero_iff

/-- info: 'Navier.Endpoint.Field.mass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Field.mass_nonneg

/-- info: 'Navier.Endpoint.Field.copied_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Field.copied_word

/-- info: 'Navier.Endpoint.Field.adapter_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Field.adapter_word

/-- info: 'Navier.Endpoint.positive_finite_admitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.positive_finite_admitted

/-- info: 'Navier.Endpoint.intervalWord_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.intervalWord_positive

/-- info: 'Navier.Endpoint.Request.duration_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Request.duration_positive

/-- info: 'Navier.Endpoint.Policy.threshold_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Policy.threshold_nonneg

/-- info: 'Navier.Endpoint.Ring.generator_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.generator_apply

/-- info: 'Navier.Endpoint.Ring.generator_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.generator_constant

/-- info: 'Navier.Endpoint.Ring.generator_zero_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.generator_zero_rates

/-- info: 'Navier.Endpoint.Ring.generator_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.generator_mass

/-- info: 'Navier.Endpoint.exp_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.exp_fixed

/-- info: 'Navier.Endpoint.Ring.endpoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_zero

/-- info: 'Navier.Endpoint.Ring.endpoint_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_stationary

/-- info: 'Navier.Endpoint.Ring.endpoint_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_constant

/-- info: 'Navier.Endpoint.Ring.endpoint_zero_rates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_zero_rates

/-- info: 'Navier.Endpoint.Ring.endpoint_ode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_ode

/-- info: 'Navier.Endpoint.exp_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.exp_preserves

/-- info: 'Navier.Endpoint.Ring.endpoint_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Ring.endpoint_mass
