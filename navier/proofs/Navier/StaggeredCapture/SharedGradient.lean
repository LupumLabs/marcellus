import Navier.StaggeredCapture.MeasuredDivergence

/-! Reusing the measured pressure row in the divergence bound. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (Op addCost)
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)
open Finset

namespace BinaryGradient

variable {g lo hi u y z : U64}

/-- With the same pressure and inverse spacing, a subtraction
from zero measures the negative rounded product exactly. -/
theorem Applied.from_zero (probe : Applied g lo hi 0#u64 z) (finite : exponent z < 2047) :
    realValue z = -realValue (gradient g lo hi) := by
  have zero : realValue 0#u64 = 0 := by
    rw [ExactRoundCapture.value_eq, show Navier.SourceProofs.Word.magnitude 0#u64 = 0 by decide]
    simp [ExactRoundCapture.signedBy]
  rw [probe.value] at finite ⊢
  have le := sub_error finite
  have small := le.trans ((min_le_left _ _).trans (min_le_left _ _))
  rw [zero, abs_zero, zero_sub, abs_nonpos_iff, sub_eq_zero] at small
  exact small

/-- The two rows share both roundings of the gradient. Only the
subtraction from the prediction contributes to this discrepancy. -/
theorem Applied.shared (step : Applied g lo hi u y) (probe : Applied g lo hi 0#u64 z)
    (finite : exponent y < 2047) (observed : exponent z < 2047) :
    |realValue y - (realValue u + realValue z)| ≤ addCost (realValue u) (realValue z) := by
  rw [probe.from_zero observed, ← sub_eq_add_neg, step.value]
  rw [step.value] at finite
  exact sub_error finite

end BinaryGradient

namespace BinaryDivergence.Evaluation

variable {A C : Type} [Fintype A] {m : Mesh A C} {g : A → U64} {u : A → C → U64}
  {r : Evaluation m g u}

theorem Finite.face (f : r.Finite) (a : A) (i : C) : exponent (u a i) < 2047 := by
  obtain ⟨j, rfl⟩ := r.order.surjective a
  have inputs := (r.row i).finite_iff.mp (f i) j.val j.isLt
  simp only [Safe, incident, dif_pos j.isLt] at inputs
  exact inputs.2.2.1

end BinaryDivergence.Evaluation

namespace Mesh

variable {A C : Type} [Fintype A] (m : Mesh A C)

def divergenceCost (cost : A → C → ℝ) (i : C) :=
  ∑ a, |m.g a| * (cost a (m.next a i) + cost a i)

/-- Each cell sees two neighbouring face errors per axis. -/
theorem divergence_add (u z y cost : A → C → ℝ)
    (bound : ∀ a j, |y a j - (u a j + z a j)| ≤ cost a j) (i : C) :
    |m.divergence y i - (m.divergence u i + m.divergence z i)| ≤
      m.divergenceCost cost i := by
  rw [divergence, divergence, divergence, ← sum_add_distrib, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a _
  let j := m.next a i
  have expand :
      difference (m.g a) (y a i) (y a j) -
        (difference (m.g a) (u a i) (u a j) + difference (m.g a) (z a i) (z a j)) =
      m.g a * ((y a j - (u a j + z a j)) - (y a i - (u a i + z a i))) := by
    unfold difference
    ring
  rw [expand, abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (bound a j) (bound a i))) (abs_nonneg _)

end Mesh

/-- info: 'Navier.StaggeredCapture.BinaryGradient.Applied.from_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryGradient.Applied.from_zero

/-- info: 'Navier.StaggeredCapture.BinaryGradient.Applied.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryGradient.Applied.shared

/-- info: 'Navier.StaggeredCapture.BinaryDivergence.Evaluation.Finite.face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryDivergence.Evaluation.Finite.face

/-- info: 'Navier.StaggeredCapture.Mesh.divergence_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mesh.divergence_add

end
end Navier.StaggeredCapture
