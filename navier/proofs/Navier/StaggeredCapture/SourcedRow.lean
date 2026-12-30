import Navier.StaggeredCapture.InjectionRow
import Navier.StaggeredCapture.BinaryInjection

/-! Combine end selection and the fast path with one final conversion per sourced cell. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture
open Navier.ExactRoundCapture (Op cost overflow)
open Navier.SourceProofs.Word (exponent)
open InjectionRow (edge side)

namespace BinaryInjection

def common (shared : List U64) := !(shared.all isZero)

def finish (shared : List U64) (cell source side : U64) := wide cell source (side :: shared)

def run (out source : Slice U64) (lo hi : U64) (shared : List U64) :=
  stencil.inject_row BinaryGradient.cp (InjectionRow.byte 0#u64) (InjectionRow.compareWords same)
    (DivergenceRow.plus Op.add.word) (BuiltinFn _ _) out source (edge lo hi) (common shared)
    (InjectionRow.callback (finish shared))

theorem lane (cell source s : U64) (shared : List U64) :
    InjectionRow.lane 0#u64 same Op.add.word (finish shared) (common shared) cell source s =
      word cell source (s :: shared) := by
  simp only [InjectionRow.lane, common, same_zero, word, List.all_cons, finish]
  by_cases all : shared.all isZero = true <;> simp [all]

theorem map (out source : Slice U64) (lo hi : U64) (shared : List U64)
    (positive : 0 < out.val.length) (fits : out.val.length ≤ source.val.length) :
    run out source lo hi shared ⦃ y =>
      y.val.length = out.val.length ∧ ∀ i < out.val.length,
        y.val[i]! = word out.val[i]! source.val[i]!
          (side 0#u64 lo hi i (out.val.length - 1) :: shared) ⦄ := by
  simpa only [run, lane] using InjectionRow.map 0#u64 same Op.add.word (finish shared) lo hi
    (common shared) BinaryGradient.cp out source positive fits

/-- The actual input slice comes from the two shared sweeps.
The source occupies the same dense cell. -/
def Applied (cell source : U64) (rates : List U64) (result : U64) : Prop :=
  ∃ (xs q ys : Slice U64) (lo hi : U64) (shared : List U64) (i : ℕ),
    xs.val.length ≤ q.val.length ∧ i < xs.val.length ∧ shared.length ≤ 3 ∧
    run xs q lo hi shared = ok ys ∧ xs.val[i]! = cell ∧ q.val[i]! = source ∧
    side 0#u64 lo hi i (xs.val.length - 1) :: shared = rates ∧ ys.val[i]! = result

namespace Applied

variable {cell source : U64} {rates : List U64} {result : U64} (h : Applied cell source rates result)
include h

theorem value : result = word cell source rates := by
  obtain ⟨xs, q, ys, lo, hi, shared, i, fit, inside, _, call, rfl, rfl, rfl, rfl⟩ := h
  have full := map xs q lo hi shared (by omega) fit
  rw [call, spec_ok] at full
  exact full.2 i inside

theorem same_word {other : U64} (k : Applied cell source rates other) : result = other :=
  h.value.trans k.value.symm

theorem finite : exponent result < 2047 ↔
    valid cell source rates ∧ |target cell source rates| < overflow := by
  rw [h.value, finite_iff]

theorem error (ok : exponent result < 2047) :
    |realValue result - target cell source rates| ≤ cost (target cell source rates) := by
  have ready := (h.finite.mp ok).1
  rw [h.value] at ok ⊢
  exact (correct cell source rates ready).cost_bound ok

/-- If the fast path was unavailable, the exact accumulator
returns the very same word on every scratch buffer. -/
theorem accumulated (slow : rates.all isZero = false) (ready : valid cell source rates)
    (buf : Storage) : report (serial (cell :: source :: rates)).run buf = ok result := by
  have count : rates.length ≤ 4 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, len, _, _, _, rfl, _⟩ := h
    rw [List.length_cons]
    omega
  rw [h.value, word, if_neg (by simp [slow])]
  exact exact_sum cell source rates ready count buf

end Applied
end BinaryInjection

/-- info: 'Navier.StaggeredCapture.BinaryInjection.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryInjection.map

/-- info: 'Navier.StaggeredCapture.BinaryInjection.Applied.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryInjection.Applied.value

/-- info: 'Navier.StaggeredCapture.BinaryInjection.Applied.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryInjection.Applied.error

/-- info: 'Navier.StaggeredCapture.BinaryInjection.Applied.accumulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryInjection.Applied.accumulated

end
end Navier.StaggeredCapture
