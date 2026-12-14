import Navier.FreeSurface.PiecewiseCharge.Charges

/-! The direct transverse flux carries the single physical derivative jump.
The continuous dual correction introduces no additional interface term. -/

namespace Navier.FreeSurface.PiecewiseCharge.Interfaces

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 300000

noncomputable section

/-- Right trace minus left trace at an adjacent T9 interface. -/
def jump (p : Pieces) (e f : Fin 9) : ℚ := (p f).eval 0-(p e).eval 1

theorem fluxA_jump (b : BlockData) (i : Fin 3) (e f : Fin 9)
    (adjacent : f.val=e.val+1) :
    jump (b.fluxA i) e f=
      -(b.physical.mu/b.physical.h)*b.physical.q2*jump (derivativePieces (b.rotation i)) e f := by
  have hz : (b.ZB i e).eval 1=(b.ZB i f).eval 0 :=
    dual_join _ e f adjacent
  simp only [jump,BlockData.fluxA,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_smul,constants,Polynomial.eval_C]
  rw [hz]
  ring

theorem primal_value_jump_zero (a : Primal) (e f : Fin 9) (adjacent : f.val=e.val+1) :
    jump (primalLocal a) e f=0 := by
  exact sub_eq_zero.mpr (primal_join a e f adjacent).symm

theorem dual_value_jump_zero (a : Dual) (e f : Fin 9) (adjacent : f.val=e.val+1) :
    jump (dualLocal a) e f=0 := by
  exact sub_eq_zero.mpr (dual_join a e f adjacent).symm

end
end Navier.FreeSurface.PiecewiseCharge.Interfaces
