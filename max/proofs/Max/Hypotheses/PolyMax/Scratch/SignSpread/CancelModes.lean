import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelTests
import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelCost

/-! # Forcing slope and cubic failures together on the true kernel

The comparison uses the physical background mass with the moving
source omitted. Both failures use the same tracked kernel. The
required charge is identified only at an actual equilibrium and the
derivatives in the numerators keep that charge fixed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelModes

open Electrostatics Challenge Folds StableTip CancelTests CancelJet Resolution.SplitScale

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open EventModel EventPhysical FoldRebase FoldControl EventBarrier

variable {n K : ℕ} [NeZero n] {A : P n} {y : Tip} {i j : Fin n}

omit [NeZero n] in
theorem lower (ne : j ≠ i) (A : P n) (z : Space) :
    |A.2 j| * CancelTests.weight (A.1 i) (A.1 j) z ≤
      massAt A.1 (reset A.2 i 0) i z := by
  unfold massAt mass
  apply le_trans _ (Finset.single_le_sum (a := j) (s := Finset.univ)
    (fun k _ => by unfold massTerm r2 exactInput; positivity) (Finset.mem_univ _))
  rw [reset,if_neg ne,CancelTests.weight,← mul_assoc]
  exact le_rfl

theorem both (ne : j ≠ i) (small : Small K i j A y) (good : StableTip.Good i A y) :
    FoldModes.Failed A.1 A.2 i K y.2.1 1 ∧ FoldModes.Failed A.1 A.2 i K y.2.1 2 := by
  have crit := good.2.2.1
  have root := crit.root
  rw [Prepared.path] at root
  have value := (Polar.level.mp root).2
  have witness : Critical (FoldSection.height A.1 A.2 i y.2.1) y.2.1 y.2.2 := by
    rwa [FoldSection.height,value]
  have demand : adjusted A.1 A.2 i y.2.1 = Transport.move A.2 i y.1 := by
    rw [adjusted,value,Prepared.path]
  let m := tol K * massAt A.1 (reset A.2 i 0) i y.2.1
  have h : total i A y < m := small.trans_le
    (mul_le_mul_of_nonneg_left (lower ne A y.2.1) (by unfold tol; positivity))
  let d := dist y.2.1 (A.1 i)
  have dp : 0 ≤ d := dist_nonneg
  have le : gap A.1 y.2.1 ≤ d := nearest ..
  have first : gap A.1 y.2.1 * d * ‖CancelJet.slope i A y‖ < m := by
    apply lt_of_le_of_lt _ h
    calc
      _ ≤ d * d * ‖CancelJet.slope i A y‖ := by gcongr
      _ ≤ total i A y := by rw [← sq,total]; exact le_add_of_nonneg_right (by positivity)
  have last : gap A.1 y.2.1 * d^2 * |bend i A y| < m := by
    apply lt_of_le_of_lt _ h
    calc
      _ ≤ d * d^2 * |bend i A y| := by gcongr
      _ ≤ total i A y := by
        rw [show d*d^2=d^3 by ring,total]
        exact le_add_of_nonneg_left (by positivity)
  constructor
  · refine ⟨y.2.2,witness,?_⟩
    simp only [demand,Matrix.cons_val_one]
    exact first
  refine ⟨y.2.2,witness,?_⟩
  simp only [demand,Matrix.cons_val_two]
  exact last

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelModes
