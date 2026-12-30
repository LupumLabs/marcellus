import Navier.StaggeredCapture.BinaryFlux

/-! Bound both injection paths relative to the same real sum of incident rates. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture
open Navier.ExactSumCapture (realValue FiniteInputs)
open Navier.ExactRoundCapture (cost overflow)
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
noncomputable section

namespace BinaryInjection

/-- Moving the last-axis slot to the front does not affect
the zero test, the exact sum or the sign on cancellation. -/
theorem permute (x q : U64) {xs ys : List U64} (h : xs.Perm ys) :
    word x q xs = word x q ys := by
  have zero : xs.all isZero = ys.all isZero := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, h.mem_iff]
  have ready : valid x q xs ↔ valid x q ys := by
    simp only [valid, FiniteInputs, h.mem_iff]
  by_cases v : valid x q xs
  · simp only [word, zero, wide, if_pos v, if_pos (ready.mp v), target, (h.map realValue).sum_eq]
  · simp only [word, zero, wide, if_neg v, if_neg (mt ready.mpr v)]

end BinaryInjection

namespace BinaryFlux

open BinaryInjection (target valid word)

variable (x : Rounded) (q : U64) (slots : Slots)

/-- The spare last-axis slot in the shared array stays zero. -/
def packed := 0#u64 :: slots.map fun s => (rate s).bits

def total := (slots.map fun r => (rate r).target).sum
def charges := (slots.map fun r => (rate r).radius).sum

theorem finite_slots : FiniteInputs (packed slots) ↔ ∀ s ∈ slots, (rate s).safe := by
  constructor
  · exact fun f s hs => (rate s).finite_iff.mp
      (f _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hs, rfl⟩)))
  · intro h w hw
    rcases List.mem_cons.mp hw with rfl | rest
    · decide
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp rest
    exact (rate s).finite_iff.mpr (h s hs)

private theorem wall_error (finite : FiniteInputs (packed slots)) :
    |((packed slots).map realValue).sum - total slots| ≤ charges slots := by
  have each := (finite_slots slots).mp finite
  clear finite
  have zero : realValue 0#u64 = 0 := Rounded.zero_target
  simp only [packed, List.map_cons, List.sum_cons, zero, zero_add]
  induction slots with
  | nil => simp [total, charges]
  | cons s xs ih =>
    simp only [List.map_cons, List.sum_cons, total, charges, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add
      ((rate s).error ((rate s).finite_iff.mpr (each s (by simp))))
      (ih (fun r hr => each r (List.mem_cons_of_mem _ hr))))

/-- Only the one final conversion is charged beyond the
transport and wall product allowances, even on the fast path. -/
def sourced : Rounded where
  bits := word x.bits q (packed slots)
  target := x.target + realValue q + total slots
  radius := cost (target x.bits q (packed slots)) + (x.radius + charges slots)
  safe := (x.safe ∧ exponent q < 2047 ∧ ∀ s ∈ slots, (rate s).safe) ∧
    |target x.bits q (packed slots)| < overflow
  finite_iff := by
    rw [BinaryInjection.finite_iff, valid, x.finite_iff, finite_slots]
  error finite := by
    have good := BinaryInjection.operands _ _ _ finite
    apply (abs_sub_le _ _ _).trans
    apply add_le_add ((BinaryInjection.correct _ _ _ good).cost_bound finite)
    rw [target, add_sub_add_comm, add_sub_add_right_eq_sub]
    exact (abs_add_le _ _).trans (add_le_add (x.error good.1) (wall_error slots good.2.2))

variable (source : Option U64)

def heating : ℝ := (source.map realValue).getD 0

def result : Rounded :=
  match source with
  | none => ordered x slots
  | some u => sourced x u slots

theorem result_target :
    (result x slots source).target = x.target + heating source + total slots := by
  cases source with
  | none => simp [result, ordered_target, heating, total]
  | some => rfl

/-- A placement supplies each selected plane in order for an
unsourced sweep, or the shared and endpoint slots for a sourced row. -/
def Applied (cell : U64) (y : U64) : Prop :=
  match source with
  | none => Sweep cell slots y
  | some u => ∃ actual, actual.Perm (packed slots) ∧ BinaryInjection.Applied cell u actual y

theorem Applied.value {x : Rounded} {slots : Slots} {source : Option U64} {y : U64}
    (h : Applied slots source x.bits y) : y = (result x slots source).bits := by
  cases source with
  | none => exact Sweep.value h x rfl
  | some u =>
    obtain ⟨actual, perm, call⟩ := h
    exact call.value.trans (BinaryInjection.permute _ _ perm)

end BinaryFlux

/-- info: 'Navier.StaggeredCapture.BinaryInjection.permute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryInjection.permute

/-- info: 'Navier.StaggeredCapture.BinaryFlux.sourced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryFlux.sourced

/-- info: 'Navier.StaggeredCapture.BinaryFlux.result_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryFlux.result_target

/-- info: 'Navier.StaggeredCapture.BinaryFlux.Applied.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryFlux.Applied.value

end
end Navier.StaggeredCapture
