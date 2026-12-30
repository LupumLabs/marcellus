import Navier.RK3Capture.Projection
import Navier.RK3Capture.RateOwners
import Navier.RK3Capture.KineticReports
import Navier.RK3Capture.SampleWord

/-! A finite kinetic measurement admits each assembled face and all active stage inputs. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted

variable {A C : Type}

theorem Kinetic.Measured.finite [Fintype A] [Fintype C] {u : A → C → U64}
    {volume : Sample} {word : U64}
    (h : Measured (fun a i => realValue (u a i)) volume word) (a : A) (i : C) :
    exponent (u a i) < 2047 := by
  obtain ⟨f, _, _, observed, _⟩ := h
  exact Sample.finite_of_value (s := f a i) (observed a i)

namespace Binary64.Projection

variable {x : Projection A C} {m : Mesh A C} {w : Walls m} {dt : Sample}

theorem Run.finite_potential [Nonempty A] (h : x.Run w dt)
    (last : x.Finite) (walls : Viscous.Isolated w) (s : Stage) (i : C) :
    exponent (x.potential s i) < 2047 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  by_cases cut : w.cut a i
  · have moving : ¬w.cut a (m.next a i) := by
      intro pinned
      have free := walls a _ pinned
      simp only [Mesh.prev, Equiv.symm_apply_apply] at free
      exact free cut
    have lo := ((h.subtract s a _ moving).inputs (h.finite_next last s a _)).2.2.1
    simpa only [Mesh.prev, Equiv.symm_apply_apply] using lo
  · exact ((h.subtract s a i cut).inputs (h.finite_next last s a i)).2.2.2

end Binary64.Projection

/-- info: 'Navier.RK3Capture.Kinetic.Measured.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.Measured.finite

/-- info: 'Navier.RK3Capture.Binary64.Projection.Run.finite_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Run.finite_potential

end
end Navier.RK3Capture
