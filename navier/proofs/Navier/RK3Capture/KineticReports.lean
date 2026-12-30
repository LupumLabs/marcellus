import Navier.RK3Capture.Kinetic
import Navier.RK3Capture.GroupSamples
import Navier.ExactSumCapture.SquareReport

/-! One rounded kinetic energy for the whole staggered grid. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset Weighted Squares

namespace Kinetic

variable {A C : Type} [Fintype A] [Fintype C]

def grid (f : A → C → Sample) : List U64 :=
  (univ : Finset (A × C)).toList.map fun j => (f j.1 j.2).bits

private theorem finite_grid (f : A → C → Sample) : FiniteInputs (grid f) := by
  intro x h
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
  exact (f j.1 j.2).finite

/-- The wall-normal zeros are stored. Ghosts have no grid index. -/
theorem grid_value (f : A → C → Sample) (u : A → C → ℝ)
    (samples : ∀ a i, (f a i).value = u a i) :
    normSq (grid f) = 2 * ∑ a, energy (u a) := by
  rw [normSq, grid, List.map_map, sum_map_toList, Fintype.sum_prod_type]
  unfold Sample.value at samples
  simp only [Function.comp_apply, samples, energy, mul_sum]
  simp_rw [show ∀ x : ℝ, 2 * (x ^ 2 / 2) = x ^ 2 by intro x; ring]

variable (u : A → C → ℝ) (volume : Sample) (word : U64)

/-- The adapter provides the finite samples, the coverage of the
slab partition and the observed conversion. No arithmetic hypothesis. -/
def Measured : Prop :=
  ∃ (f : A → C → Sample) (schedule : Schedule) (scratch : Report.Scratch),
    (∀ a i, (f a i).value = u a i) ∧ Fintype.card (A × C) < 2^64 ∧
    (grid f).Perm schedule.faces ∧
    Report.scaled schedule.run half volume.bits 1#u32 scratch = ok word

variable {u volume word}

theorem Measured.correct (h : Measured u volume word) :
    Correct (volume.value * ∑ a, energy (u a))
      (Report.productSign (2 * ∑ a, energy (u a)) half volume.bits) word := by
  obtain ⟨f, schedule, buf, cells, count, perm, call⟩ := h
  have fits : (grid f).length < 2^64 := by simpa [grid] using count
  obtain ⟨out, correct, same⟩ :=
    (Schedule.batch (grid f)).report schedule (finite_grid f) fits perm
      half volume.bits half_finite volume.finite
  change Correct (normSq (grid f) * realValue half * volume.value / ((1#u32).val : ℝ))
    (Report.productSign (normSq (grid f)) half volume.bits) out at correct
  rw [Result.ok.inj ((same buf).2.symm.trans call), grid_value f u cells, half_value,
    show (1#u32).val = 1 by rfl, Nat.cast_one, div_one,
    show ∀ x y : ℝ, 2 * x * (1 / 2) * y = y * x by intros; ring] at correct
  exact correct

theorem Measured.agree (h : Measured u volume word) {other : U64}
    (g : Measured u volume other) : word = other :=
  h.correct.unique g.correct

end Kinetic

/-- info: 'Navier.RK3Capture.Kinetic.Measured.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.Measured.correct

/-- info: 'Navier.RK3Capture.Kinetic.Measured.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.Measured.agree

end
end Navier.RK3Capture
