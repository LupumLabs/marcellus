import Max.Generated.BackwardEulerWordSource
import Max.BackwardEuler.BackwardEulerWordCaptureAlgebra
import Max.BackwardEuler.GuardFaceEulerWordCaptureNative

/-! # Decoding the borrowed inputs of the backward Euler verifier -/

namespace Max.BackwardEulerWordCapture

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWordSource.euler_word
open Max.SwitchedQuadraticReadCapture (index_of_ok)
open scoped BigOperators Matrix NNReal

set_option autoImplicit false

/-- The signed numerator in the borrowed slice at a native index. Shape checks
ensure that every mathematical coordinate used by an admitted word is present. -/
def numerator (a : Slice I64) (k : ℕ) : ℤ := (a.val[k]?.map IScalar.val).getD 0

theorem numerator_of_index {a : Slice I64} {i : Usize} {x : I64}
    (h : a.index_usize i = ok x) : numerator a i.val = x.val := by
  simp [numerator, index_of_ok h]

noncomputable def decodeState (n : ℕ) (x : State) : Coordinates n :=
  stateValue n (numerator x.numerators) x.denominator.val

/-- Row-major storage with the generator's submitted common denominator. -/
noncomputable def decodeGenerator (n : ℕ) (g : Generator) : LossMatrix n :=
  matrixValue n (numerator g.numerators) g.denominator.val

noncomputable def decodeDuration (h : Duration) : ℝ≥0 :=
  durationValue h.numerator.val h.denominator.val

noncomputable def decodeStep (n : ℕ) (s : Step) : LossMatrix n × ℝ≥0 :=
  (decodeGenerator n s.generator, decodeDuration s.duration)

/-- The integer equality tested at row `i`. -/
def RowIdentity (n : ℕ) (x : State) (s : Step) (i : ℕ) : Prop :=
  numerator x.numerators i * s.next.denominator.val * s.duration.denominator.val *
      s.generator.denominator.val =
    (x.denominator.val : ℤ) *
      (numerator s.next.numerators i * s.duration.denominator.val * s.generator.denominator.val +
        (s.duration.numerator.val : ℤ) * ∑ j ∈ Finset.range n,
          numerator s.generator.numerators (i*n+j) * numerator s.next.numerators j)

theorem decodeState_apply {n : ℕ} (x : State) (i : Fin n) (hi : i.val < x.numerators.val.length) :
    (decodeState n x).ofLp i = ((x.numerators.val[i.val].val : ℝ) / x.denominator.val) := by
  simp [decodeState, stateValue, numerator, List.getElem?_eq_getElem hi]

theorem decodeGenerator_apply {n : ℕ} (g : Generator) (i j : Fin n)
    (hi : i.val * n + j.val < g.numerators.val.length) :
    decodeGenerator n g i j = (g.numerators.val[i.val*n+j.val].val : ℝ) / g.denominator.val := by
  simp [decodeGenerator, matrixValue, numerator, List.getElem?_eq_getElem hi]

theorem decodeDuration_coe (h : Duration) :
    (decodeDuration h : ℝ) = (h.numerator.val : ℝ) / h.denominator.val := rfl

/-- The row and shape checks describe every individual transition. The linear
equation holds on success even before a PSD certificate is supplied. -/
structure CheckedStep (n : ℕ) (x : State) (s : Step) : Prop where
  state_shape : s.next.numerators.val.length = n
  generator_shape : s.generator.numerators.val.length = n*n
  next_positive : 0 < s.next.denominator.val
  generator_positive : 0 < s.generator.denominator.val
  duration_positive : 0 < s.duration.denominator.val
  equation : (1 + (decodeDuration s.duration : ℝ) • decodeGenerator n s.generator).toEuclideanLin
    (decodeState n s.next) = decodeState n x

end Max.BackwardEulerWordCapture
