import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds.Moments

/-! The five selected gradient tests annihilate every permitted stream curl. -/

open MeasureTheory Set
namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds
open FrozenTrace (Square dot gradient verticalIntegral horizontalIntegral)
open Reflection (square Stream rot)
open OldOptimum (Side)
noncomputable section

def rotatedTest (K : Square) (j : Test) (z : ℂ) : ℂ :=
  ⟨(gradTest K j z).im,-(gradTest K j z).re⟩

private theorem dd (p : Shape) (x : ℝ) : ∃ d, HasDerivAt p.d d x :=
  ⟨_,(p.smooth_d.differentiable one_ne_zero x).hasDerivAt⟩

private theorem test_smooth (K : Square) (j : Test) : ContDiff ℝ 1 (rotatedTest K j) := by
  have hx : ContDiff ℝ 1 (X K) := by
    have : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
    unfold X; fun_prop
  have hy : ContDiff ℝ 1 (Y K) := by
    have : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
    unfold Y; fun_prop
  change ContDiff ℝ 1 (fun z => Complex.equivRealProdCLM.symm (_, _))
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((((sx j).smooth_v.comp hx).mul ((sy j).smooth_d.comp hy)).prodMk
      (((sx j).smooth_d.comp hx).mul ((sy j).smooth_v.comp hy)).neg)

private theorem test_div (K : Square) (j : Test) (z : ℂ) : planarDivergence (rotatedTest K j) z = 0 := by
  have dx := ((Complex.reCLM.hasFDerivAt (x := z)).sub_const K.left).mul_const K.side⁻¹
  have dy := ((Complex.imCLM.hasFDerivAt (x := z)).sub_const K.bottom).mul_const K.side⁻¹
  change HasFDerivAt (X K) _ z at dx
  change HasFDerivAt (Y K) _ z at dy
  obtain ⟨a,ha⟩ := dd (sx j) (X K z)
  obtain ⟨b,hb⟩ := dd (sy j) (Y K z)
  have hr := (((sx j).deriv _).comp_hasFDerivAt z dx).mul (hb.comp_hasFDerivAt z dy)
  have hi := ((ha.comp_hasFDerivAt z dx).mul (((sy j).deriv _).comp_hasFDerivAt z dy)).neg
  have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z (hr.prodMk hi)
  change HasFDerivAt (rotatedTest K j) _ z at h
  simp [planarDivergence,h.fderiv,smul_apply,ContinuousLinearMap.comp_apply]
  ring

private theorem test_admitted (K : Square) (j : Test) :
    FrozenTrace.Admitted (fun _ : Unit => K) (fun _ => rotatedTest K j) where
  smooth _ := ⟨univ,isOpen_univ,subset_univ _,(test_smooth K j).contDiffOn⟩
  div_zero _ z _ := test_div K j z
  vertical _ _ h := by have he := h.1; unfold Square.right at he; linarith [K.side_pos]
  horizontal _ _ h := by have he := h.1; unfold Square.top at he; linarith [K.side_pos]

def component : Side → ℂ → ℝ
  | .west | .east => Complex.re
  | .south | .north => Complex.im

private theorem off (K : Square) {s : Side} {j : Test} (h : j ≠ some s) (t : ℝ) :
    component s (rotatedTest K j (point K s t)) = 0 := by
  cases j with
  | none => cases s <;> simp [component,rotatedTest,gradTest,point,X,Y,sx,sy,Shape.v,Shape.d,
      Square.right,Square.top,K.side_pos.ne']
  | some r =>
    cases s <;> cases r <;> first | contradiction | simp [component,rotatedTest,gradTest,point,X,Y,
      sx,sy,Shape.v,Shape.d,Square.right,Square.top,K.side_pos.ne']

def active (i : Cell) (j : Test) : Prop := ∀ s, j = some s → fixed i s

private theorem line_zero (f : ℝ → ℝ) (l h : ℝ) (hz : ∀ t ∈ Icc (0:ℝ) 1, f (l+h*t) = 0) :
    (∫ x in l..l+h, f x) = 0 := by
  have he : (∫ t in (0:ℝ)..1, f (h*t+l)) = 0 := by
    calc
      _ = ∫ _ : ℝ in (0:ℝ)..1, (0:ℝ) := ?_
      _ = 0 := intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr
    intro x hx
    simpa [add_comm l] using hz x (by simpa [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hx)
  have tr := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) f h l
  simpa [he,add_comm h l] using tr.symm

theorem annihilates {i : Cell} {j : Test} (hj : active i j) {w : Stream} (hw : ZeroEdges i w) :
    (∫ z in (square i).cell, dot (gradTest (square i) j z) (rot w z)) = 0 := by
  let K := square i
  let F := rotatedTest K j
  have hz (s : Side) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      w.val (point K s t)*component s (F (point K s t)) = 0 := by
    by_cases hs : fixed i s
    · exact mul_eq_zero_of_left (hw s hs t ht) _
    · exact mul_eq_zero_of_right _ (off K (fun e => hs (hj s e)) t)
  have hl : verticalIntegral w.val F K.left K.bottom K.top = 0 :=
    line_zero _ K.bottom K.side (hz .west)
  have hr : verticalIntegral w.val F K.right K.bottom K.top = 0 :=
    line_zero _ K.bottom K.side (hz .east)
  have hb : horizontalIntegral w.val F K.bottom K.left K.right = 0 :=
    line_zero _ K.left K.side (hz .south)
  have ht : horizontalIntegral w.val F K.top K.left K.right = 0 :=
    line_zero _ K.left K.side (hz .north)
  have g := (test_admitted K j).test_cell () (Reflection.stream_smooth w)
  change (∫ z in K.cell, dot (gradient w.val z) (F z)) = _ at g
  rw [hr,hl,ht,hb] at g
  have e (z : ℂ) : dot (gradTest K j z) (rot w z) = -dot (gradient w.val z) (F z) := by
    dsimp [dot,rotatedTest,rot,gradient,F]; ring
  change (∫ z in K.cell, dot (gradTest K j z) (rot w z)) = 0
  simp_rw [e,integral_neg,g]
  norm_num

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Bounds
