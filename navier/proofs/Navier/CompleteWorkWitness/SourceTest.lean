import Navier.CompleteWorkWitness.SourceEntry
import Navier.CompleteWorkWitness.TimeRows
import Navier.CompleteWorkWitness.SourceControl

/-! Both actual source passes produce the entire admitted twice-strain tensor.
No coefficient is discarded because it has a zero phase sample or small value. -/
namespace Navier.CompleteWorkWitness.SourceTest
open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation Navier.CompleteWork.Kernel
open Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem zero_fits : (0:ℤ).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
  norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]

private theorem value_fits (test : SourceInput.SourceTest) (m : Fin 6) (i j : Fin 3) (t : Fin 3) (d : Fin 5) :
    (TestPolynomial.polynomial (SourceInput.view test) m i j t d).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
  (SourceInput.coefficient_bound test m i j t d).trans (by
    norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])

theorem time_encoded (p : FreeSurfaceTriadScaling.Polynomial) (test : SourceInput.SourceTest)
    (m : Fin 6) (i j : Fin 3) (t : Fin 2) (empty : ∀ d,p t.castSucc d=0) :
    free_surface.complete_work.paired_witness.test_time (MomentLeaves.encodePolynomial p) test
      (ModeLeaves.wordOfFin 6#usize m) (ModeLeaves.wordOfFin 3#usize i)
      (ModeLeaves.wordOfFin 3#usize j) (ModeLeaves.wordOfFin 2#usize t)=
      ok (.Ok (),MomentLeaves.encodePolynomial (TimeRows.update p (SourceInput.view test) m i j t.castSucc)) := by
  let polynomial:=TestPolynomial.polynomial (SourceInput.view test) m i j
  have first := SourceEntry.entry_encoded p test m i j t.castSucc 0
    (by rw [empty]; exact zero_fits)
    (by rw [empty,zero_add]; exact value_fits test m i j t.castSucc 0)
  have middle := SourceEntry.entry_encoded p test m i j t.castSucc 1
    (by rw [empty]; exact zero_fits)
    (by rw [empty,zero_add]; exact value_fits test m i j t.castSucc 1)
  have last := SourceEntry.entry_encoded (TensorLeaves.inserted p t.castSucc 0 (polynomial t.castSucc 0))
    test m i j t.castSucc 2
    (by simpa [TensorLeaves.inserted,empty] using zero_fits)
    (by simpa [TensorLeaves.inserted,empty] using value_fits test m i j t.castSucc 2)
  have same_time : ModeLeaves.wordOfFin 2#usize t=ModeLeaves.wordOfFin 3#usize t.castSucc := by
    apply UScalar.eq_of_val_eq
    rw [ModeLeaves.wordOfFin_val,ModeLeaves.wordOfFin_val]
    rfl
  rw [SourceControl.time_control]
  rw [SourceInput.mode_index,bind_tc_ok,SourceInput.coefficient_exact,bind_tc_ok,
    SourceInput.coefficient_exact,bind_tc_ok,same_time]
  change (if (i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2) then
      SourceControl.writeTwo (MomentLeaves.encodePolynomial p)
        (encodeSigned (TestPolynomial.affineCoefficient (SourceInput.view test m).transverse t.castSucc))
        (encodeSigned (TestPolynomial.affineCoefficient (SourceInput.view test m).poloidal t.castSucc))
        (ModeLeaves.wordOfFin 6#usize m) (ModeLeaves.wordOfFin 3#usize i)
        (ModeLeaves.wordOfFin 3#usize j) (ModeLeaves.wordOfFin 3#usize t.castSucc)
    else SourceControl.writeOne (MomentLeaves.encodePolynomial p)
        (encodeSigned (TestPolynomial.affineCoefficient (SourceInput.view test m).transverse t.castSucc))
        (encodeSigned (TestPolynomial.affineCoefficient (SourceInput.view test m).poloidal t.castSucc))
        (ModeLeaves.wordOfFin 6#usize m) (ModeLeaves.wordOfFin 3#usize i)
        (ModeLeaves.wordOfFin 3#usize j) (ModeLeaves.wordOfFin 3#usize t.castSucc) 1#usize)=_
  by_cases cross : (i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2)
  · rw [if_pos cross,TimeRows.update,if_pos cross,SourceControl.writeTwo]
    rw (config:={transparency:=.default}) [first,bind_tc_ok]
    change SourceControl.writeOne
      (MomentLeaves.encodePolynomial (TensorLeaves.inserted p t.castSucc 0 (polynomial t.castSucc 0)))
      (encodeSigned (TestPolynomial.affineCoefficient (SourceInput.view test m).transverse t.castSucc))
      (encodeSigned (TestPolynomial.affineCoefficient (SourceInput.view test m).poloidal t.castSucc))
      (ModeLeaves.wordOfFin 6#usize m) (ModeLeaves.wordOfFin 3#usize i)
      (ModeLeaves.wordOfFin 3#usize j) (ModeLeaves.wordOfFin 3#usize t.castSucc) 2#usize=_
    rw [SourceControl.writeOne]
    rw (config:={transparency:=.default}) [last,bind_tc_ok]
    rfl
  · rw [if_neg cross,TimeRows.update,if_neg cross,SourceControl.writeOne]
    rw (config:={transparency:=.default}) [middle,bind_tc_ok]
    rfl

theorem component_encoded (test : SourceInput.SourceTest) (m : Fin 6) (i j : Fin 3) :
    free_surface.complete_work.paired_witness.test_component test (ModeLeaves.wordOfFin 6#usize m)
      (ModeLeaves.wordOfFin 3#usize i) (ModeLeaves.wordOfFin 3#usize j)=
      ok (.Ok (MomentLeaves.encodePolynomial (TestPolynomial.polynomial (SourceInput.view test) m i j))) := by
  have first:=time_encoded (fun _ _ => 0) test m i j 0 (by intro; rfl)
  have second:=time_encoded (TimeRows.afterZero (SourceInput.view test) m i j) test m i j 1
    (TimeRows.afterZero_one_empty (SourceInput.view test) m i j)
  unfold free_surface.complete_work.paired_witness.test_component
  rw [TensorLeaves.zero_encoded,bind_tc_ok]
  rw (config:={transparency:=.default}) [first,bind_tc_ok]
  change (do
    let (reply,out) ← free_surface.complete_work.paired_witness.test_time
      (MomentLeaves.encodePolynomial (TimeRows.afterZero (SourceInput.view test) m i j)) test
      (ModeLeaves.wordOfFin 6#usize m) (ModeLeaves.wordOfFin 3#usize i) (ModeLeaves.wordOfFin 3#usize j) 1#usize
    let control ← core.result.Result.Insts.CoreOpsTry.branch reply
    match control with
    | .Continue _ => ok (core.result.Result.Ok out)
    | .Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        free_surface.complete_work.TensorPolynomial (core.convert.FromSame free_surface.complete_work.Refusal) residual)=_
  rw (config:={transparency:=.default}) [second,bind_tc_ok]
  change ok (core.result.Result.Ok (MomentLeaves.encodePolynomial
    (TimeRows.afterOne (SourceInput.view test) m i j)) :
      core.result.Result free_surface.complete_work.TensorPolynomial free_surface.complete_work.Refusal)=_
  rw [TimeRows.afterOne_complete]

end
end Navier.CompleteWorkWitness.SourceTest
