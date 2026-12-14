import Navier.CyclicTail.Lattice
import Navier.CyclicTail.Recovery

/-! Invertibility of the identity-extended cyclic tail on the real Hilbert lattice. -/

namespace Navier.CyclicTail.Lattice

open Aeneas Aeneas.Std NavierCyclicTailCapture

theorem inverse :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = operator ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ 5000 / 2451 := by
  obtain ⟨H, hH, bound⟩ := AccretiveSchurReturn.inverse_of_floor operator
    (by norm_num : (0 : ℝ) < 4902 / 10000) floor
  exact ⟨H, hH, bound.trans (by norm_num)⟩

theorem inverse_of_capture (p : U16)
    (run : hom_poly.cyclic.check_cyclic_tail_floor p = Result.ok hom_poly.kernel.HomStatus.Ok) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = operator ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ 10000 / (p.val : ℝ) := by
  have hp := (check_cyclic_tail_floor_sound p run).1
  have admissible := Admissible.of_capture p run le_rfl
  simpa only [inv_div] using AccretiveSchurReturn.inverse_of_floor operator
    (by positivity : (0 : ℝ) < p.val / 10000) (realization.coercive admissible)

private def accepts (p : U16) : Bool :=
  match hom_poly.cyclic.check_cyclic_tail_floor p with
  | .ok .Ok => true
  | _ => false

/-- info: (true, false) -/
#guard_msgs in
#eval (accepts 4902#u16, accepts 4903#u16)

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.inverse

/-- info: 'Navier.CyclicTail.Lattice.inverse_of_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.inverse_of_capture
