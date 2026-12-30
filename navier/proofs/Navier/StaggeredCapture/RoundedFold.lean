import Navier.StaggeredCapture.Rounded
import Navier.StaggeredCapture.DivergenceRow

/-! Ordered sums with a supplied initial word and one allowance per addition. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Op addCost overflow)
open Navier.SourceProofs.Word (exponent)
open DivergenceRow (partialSum)

namespace Rounded

variable (start : Rounded) (f : ℕ → Rounded)

def fold := partialSum add start f

theorem fold_succ (n : ℕ) : fold start f (n+1) = (fold start f n).add (f n) := rfl

theorem fold_bits {g : ℕ → U64} {n : ℕ} (same : ∀ a < n, g a = (f a).bits) :
    partialSum Op.add.word start.bits g n = (fold start f n).bits := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialSum, ih (fun a ha => same a (by omega)), same n (by omega)]
    rfl

theorem fold_target (n : ℕ) :
    (fold start f n).target = start.target + ∑ a ∈ Finset.range n, (f a).target := by
  induction n with
  | zero => simp [fold, partialSum]
  | succ n ih =>
    rw [fold_succ, Finset.sum_range_succ, ← add_assoc, ← ih]
    rfl

def charge (a : ℕ) := addCost (fold start f a).value (f a).value + (f a).radius

theorem fold_radius (n : ℕ) :
    (fold start f n).radius = start.radius + ∑ a ∈ Finset.range n, charge start f a := by
  induction n with
  | zero => simp [fold, partialSum]
  | succ n ih =>
    rw [fold_succ, Finset.sum_range_succ, ← add_assoc, ← ih, charge]
    change _ + (_ + _) = _
    ac_rfl

/-- Every partial sum must fit, even if later terms have the
opposite sign. The existing push must already be finite. -/
theorem fold_safe (n : ℕ) :
    (fold start f n).safe ↔ start.safe ∧ ∀ a < n,
      (f a).safe ∧ |(fold start f a).value + (f a).value| < overflow := by
  induction n with
  | zero => simp [fold, partialSum]
  | succ n ih =>
    rw [fold_succ]
    change (fold start f n).safe ∧ _ ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨base, prev⟩, last⟩
      refine ⟨base, fun a ha => ?_⟩
      obtain rfl | lt := eq_or_lt_of_le (Nat.le_of_lt_succ ha)
      · exact last
      · exact prev a lt
    · exact fun h => ⟨⟨h.1, fun a ha => h.2 a (by omega)⟩, h.2 n (by omega)⟩

theorem term_finite {n a : ℕ} (finite : exponent (fold start f n).bits < 2047)
    (ha : a < n) : exponent (f a).bits < 2047 :=
  (f a).finite_iff.mpr (((fold_safe start f n).mp ((fold start f n).finite_iff.mp finite)).2 a ha).1

end Rounded

/-- info: 'Navier.StaggeredCapture.Rounded.fold_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounded.fold_bits

/-- info: 'Navier.StaggeredCapture.Rounded.fold_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounded.fold_target

/-- info: 'Navier.StaggeredCapture.Rounded.fold_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounded.fold_radius

/-- info: 'Navier.StaggeredCapture.Rounded.fold_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounded.fold_safe

/-- info: 'Navier.StaggeredCapture.Rounded.term_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rounded.term_finite

end
end Navier.StaggeredCapture
