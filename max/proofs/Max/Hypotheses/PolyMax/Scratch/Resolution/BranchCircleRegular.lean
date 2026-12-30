import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleScalar

/-! # Regularity of the five-variable adjustment

In the kernel of the derivative, the two scalar equations give
δq = δx and 432·δX = 2·δx. The field equation gives 54·δX = δx
and kills the other two coordinates. Thus the five constraints can
be met near the balanced array by an edit of the first label.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRegular

open Electrostatics BranchCircleData BranchCircleApproach BranchCircleInverse
open BranchCircleEdit BranchCircleSystem BranchCircleScalar BranchCircleMove
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

theorem projection (w : Unknown)
    (zero : HasDerivAt (fun t : ℝ => system reference (0+t • w)) 0 0)
    (z : Space) : ⟪z,fderiv ℝ (field p (q 0)) 0 (observer w)⟫ +
      motion p (q 0) 0 z (edit w.1) = 0 := by
  have path : HasDerivAt (fun t : ℝ => t • observer w) (observer w) 0 := by
    simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const (observer w)
  have explicit := BranchCircleMove.derivative (root 0).1 (zero_smul ℝ (observer w))
    path (q 0) z (edit w.1)
  have df : HasDerivAt (fun t : ℝ => (system reference (0+t • w)).1) 0 0 :=
    zero.hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp)
  have h := (hasDerivAt_const (0:ℝ) z).inner ℝ df
  simp only [inner_zero_right,inner_zero_left,add_zero,system,zero_add,Prod.smul_fst,
    map_smul] at h
  exact explicit.unique h

theorem field_eq (w : Unknown)
    (zero : HasDerivAt (fun t : ℝ => system reference (0+t • w)) 0 0) :
    -54*w.2.1+2*w.1 0-w.1 1 = 0 ∧ 54*w.2.2 = 0 ∧ w.1 2 = 0 := by
  have step (i : Fin 3) := projection w zero (EuclideanSpace.single i 1)
  have force (i : Fin 3) :
      motion p (q 0) 0 (EuclideanSpace.single i 1) (edit w.1) =
        (2*w.1 0-w.1 1)*(u i) - w.1 2*(e i) := by
    rw [show edit w.1 = change w.1 from rfl]
    have p0 : p 0 = u := by ext j; fin_cases j <;> rfl
    simp only [BranchCircleMove.motion,atom,distance]
    norm_num [Fin.sum_univ_four,r,q,p0,change,real_inner_smul_right,inner_add_right,
      EuclideanSpace.inner_single_left,frame.orth,frame.horiz,real_inner_comm e u,
      show (2:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 0 by decide]
    ring
  have a := step 0
  have b := step 1
  have c := step 2
  simp only [EuclideanSpace.inner_single_left,BranchCircleChart.derivative,force,
    show observer w = w.2.1 • u + w.2.2 • axis from rfl] at a b c
  norm_num [diag,u,e,axis,PiLp.single_apply,Matrix.cons_val_two,
    show (1:Fin 3) ≠ 2 by decide,show (0:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide] at a b c
  exact ⟨by linarith,by linarith,by linarith⟩

theorem kernel : BranchCircleSolve.Trivial system reference 0 := by
  intro w zero
  obtain ⟨a,b,c⟩ := field_eq w zero
  have l : HasDerivAt (fun t : ℝ => (system reference (0+t • w)).2.1) 0 0 :=
    zero.hasFDerivAt.snd.fst.hasDerivAt.congr_deriv (by simp)
  have h : HasDerivAt (fun t : ℝ => (system reference (0+t • w)).2.2) 0 0 :=
    zero.hasFDerivAt.snd.snd.hasDerivAt.congr_deriv (by simp)
  simp only [system,zero_add,Prod.smul_fst,map_smul] at l h
  have u := (BranchCircleScalar.derivative 3 (observer w) (edit w.1)).unique l
  have v := (BranchCircleScalar.derivative 1 (observer w) (edit w.1)).unique h
  rw [(values w).1] at u
  rw [(values w).2] at v
  apply Prod.ext
  · ext i
    fin_cases i <;> simp <;> linarith!
  exact Prod.ext (by change w.2.1 = 0; linarith) (by change w.2.2 = 0; linarith)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRegular
