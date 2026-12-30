import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleInverse

/-! # Joint elimination of the transverse field equations

All nearby equilibria for nearby input data lie on one analytic
two-parameter family of paths. At the balanced reference input the
central path is the exact circle.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCirclePath

open Electrostatics BranchCircleInverse BranchCircleFrame Filter Topology
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e u : Space} {C : BranchChartLine.Param p q x e L M} (H : Chart C)

def path (w : Data n × ℝ) := (H.P.symm (w.1,w.2 • e)).2
def response (w : Data n × ℝ) := ⟪e,field w.1.1 w.1.2 (path H w)⟫

theorem recover {A : Data n} {y : Space} (src : (A,y) ∈ H.P.source)
    (root : field A.1 A.2 y = 0) :
    path H (A,BranchChart.height x e y) = y ∧
      response H (A,BranchChart.height x e y) = 0 := by
  have eq : H.P (A,y) = (A,BranchChart.height x e y • e) := by
    rw [H.coe,forward,BranchChartMap.coord,root,map_zero,add_zero]
  have back : path H (A,BranchChart.height x e y) = y := by
    rw [path,← eq,H.P.left_inv src]
  exact ⟨back,by rw [response,back,root,inner_zero_right]⟩

theorem center : path H ((p,q),0) = x := by
  have h := (recover H H.src C.root.2).1
  simpa only [BranchChart.height,sub_self,inner_zero_right] using h

theorem smooth : ContDiffAt ℝ ω (path H) ((p,q),0) := by
  have line : ContDiffAt ℝ ω (fun w : Data n × ℝ => (w.1,w.2 • e)) ((p,q),0) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.smul contDiffAt_const)
  have inv : ContDiffAt ℝ ω H.P.symm ((p,q),(0:ℝ) • e) := by rw [zero_smul]; exact H.inv
  exact (inv.comp (f := fun w : Data n × ℝ => (w.1,w.2 • e)) _ line).snd

theorem analytic : ContDiffAt ℝ ω (response H) ((p,q),0) :=
  contDiffAt_const.inner ℝ (BranchCircleInverse.smooth contDiffAt_fst (smooth H)
    (by rw [center]; exact C.root.1))

theorem lifted :
    ∀ᶠ w in 𝓝 ((p,q),(0:ℝ)), field w.1.1 w.1.2 (path H w) = response H w • e := by
  have base : ((p,q),(0:ℝ) • e) ∈ H.P.target := by
    rw [zero_smul,← BranchCircleInverse.center C,← H.coe]
    exact H.P.map_source H.src
  have line : Continuous (fun w : Data n × ℝ => (w.1,w.2 • e)) := by fun_prop
  filter_upwards [line.continuousAt (x := ((p,q),0)) (H.P.open_target.mem_nhds base)] with w hw
  have hit := H.P.right_inv hw
  change H.P (H.P.symm (w.1,w.2 • e)) = (w.1,w.2 • e) at hit
  rw [H.coe,forward,BranchChartMap.coord] at hit
  obtain ⟨left,right⟩ := Prod.mk.inj hit
  rw [left] at right
  change BranchChart.height x e (path H w) • e + C.B (field w.1.1 w.1.2 (path H w)) =
    w.2 • e at right
  have ht := congrArg (fun v => ⟪e,v⟫) right
  simp [inner_add_right,C.inv.ortho,real_inner_smul_right,C.axis.1] at ht
  rw [ht] at right
  have h := C.inv.right (field w.1.1 w.1.2 (path H w))
  rw [add_eq_left.mp right,map_zero,BranchCone.perp] at h
  exact sub_eq_zero.mp h.symm

theorem circle (h : Frame p x e u) (zero : BranchCircleField.value p q x = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), path H ((p,q),t) = point x e u t ∧ response H ((p,q),t) = 0 := by
  have c : Continuous (fun t => ((p,q),point x e u t)) := by
    unfold point bump
    fun_prop
  have src : ((p,q),point x e u 0) ∈ H.P.source := by
    simpa [point,bump] using H.src
  filter_upwards [c.continuousAt (x := 0) (H.P.open_source.mem_nhds src),
    eventually_lt_nhds (show (0:ℝ) < 1/8 by norm_num),
    eventually_gt_nhds (show (-1:ℝ)/8 < 0 by norm_num)] with t ht hi lo
  have near : |t| ≤ 1/8 := abs_le.mpr ⟨by linarith,hi.le⟩
  have root := (BranchCircleField.equilibrium h C.root near).mpr (.inl zero)
  simpa only [BranchCircleFrame.height h] using recover H ht root.2

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCirclePath
