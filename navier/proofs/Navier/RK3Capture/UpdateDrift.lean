import Navier.RK3Capture.ScalarSlabs
import Navier.RK3Capture.Residual

/-! Stage error propagation and the finite scalar update. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset

variable {C : Type}

theorem writes_bound (x y : Stage → ℝ) (h : ∀ s, |x s| ≤ y s) :
    |writes x| ≤ writes y := by
  rw [writes, writes]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (h .Third)
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by norm_num : (0:ℝ) < 6), abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact add_le_add (div_le_div_of_nonneg_right (h .First) (by norm_num))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h .Second) (by norm_num))
      (by norm_num))

namespace Step

/-- Per-write allowances are for stored states, before propagation
through the subsequent convex combinations. -/
def Bounded (p : Step C) (dt : ℝ) (charge : Stage → C → ℝ) : Prop :=
  ∀ s i, |p.updateError dt i s| ≤ charge s i

def driftCost (charge : Stage → C → ℝ) (i : C) : ℝ :=
  writes fun s => charge s i

variable {p : Step C} {dt : ℝ} {charge : Stage → C → ℝ}

theorem Bounded.drift (h : p.Bounded dt charge) (i : C) :
    |p.updateDrift dt i| ≤ driftCost charge i :=
  writes_bound _ _ (fun s => h s i)

theorem Bounded.mass [Fintype C] (h : p.Bounded dt charge) :
    |∑ i, p.updateDrift dt i| ≤ ∑ i, driftCost charge i :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h.drift i)

theorem Bounded.linear [Fintype C] (h : p.Bounded dt charge) :
    |(∑ i, p.after i) - (∑ i, p.sample .First i) -
        integrate dt (fun s => ∑ i, p.rate s i)| ≤ ∑ i, driftCost charge i := by
  rw [p.inexact_mass dt, add_sub_cancel_left]
  exact h.mass

end Step

namespace Binary64.Field

variable {x : Field C} {dt : U64} (run : x.Scalar dt)
  (last : ∀ i, exponent (x.after i) < 2047)
include run last

/-- For the scalar no solve or other correction intervenes between
the row write and the next stage's read. -/
theorem Scalar.bounded : x.step.Bounded (realValue dt) (x.charge dt) := by
  intro s i
  have h := (run s i).error (run.finite i (last i) s)
  cases s <;> exact h

theorem Scalar.operands (s : Stage) (i : C) :
    exponent (x.sample s i) < 2047 ∧ exponent (x.rate s i) < 2047 := by
  obtain ⟨base, _, rate, rest⟩ := (run s i).inputs (run.finite i (last i) s)
  exact ⟨rest.elim (by rintro rfl; exact base) id, rate⟩

end Binary64.Field

namespace Binary64.Slab

/-- The three arithmetic charges bound mass drift for the entire
gathered state, independent of any decomposition into worker sums. -/
theorem mass {dt : U64} {W : Type} [Fintype C] (rows : W → Slab dt) (owner : C → W)
    (slot : ∀ i, Fin (rows (owner i)).scratch.val.length)
    (last : ∀ i, exponent ((gather rows owner slot).after i) < 2047) :
    let x := gather rows owner slot
    |(∑ i, realValue (x.after i)) - (∑ i, realValue (x.sample .First i)) -
      integrate (realValue dt) (fun s => ∑ i, realValue (x.rate s i))| ≤
        ∑ i, Step.driftCost (x.charge dt) i :=
  ((gathered rows owner slot).bounded last).linear

end Binary64.Slab

/-- info: 'Navier.RK3Capture.Step.Bounded.drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.Bounded.drift

/-- info: 'Navier.RK3Capture.Step.Bounded.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.Bounded.linear

/-- info: 'Navier.RK3Capture.Binary64.Field.Scalar.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Field.Scalar.bounded

/-- info: 'Navier.RK3Capture.Binary64.Slab.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Slab.mass

end
end Navier.RK3Capture
