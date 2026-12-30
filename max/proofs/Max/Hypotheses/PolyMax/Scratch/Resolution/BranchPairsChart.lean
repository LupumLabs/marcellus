import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsFrame
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRise

/-! # One real inverse chart on an entire family of packets

The chart is fixed at the reference circle. On the explicit
deformations its path is exactly the axis. On all sufficiently
nearby data each reduced zero gives a pole-free equilibrium.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsChart

open Electrostatics BranchArcSystem BranchPairsMoments BranchPairsData BranchPairsDirections
open BranchCircleInverse BranchCirclePath BranchChart BranchPairsScale Filter Topology
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space}

abbrev Model (u : Idx m → Space) (L : ℕ) :=
  BranchChartLine.Param (p u 0) (q 0 0) 0 Z L L

variable {C : Model u L} (D : Chart C)

structure Patch (a : Data (N m)) (z : ℝ) : Prop where
  smooth : ContDiffAt ℝ ω (response D) (a,z)
  continuous : ContinuousAt (path D) (a,z)
  inside : (a,z • Z) ∈ D.P.source
  physical : response D (a,z) = 0 → Equilibrium a.1 a.2 (path D (a,z))

theorem near : ∀ᶠ w : Data (N m) × ℝ in 𝓝 (base u,0), Patch D w.1 w.2 := by
  have off : ∀ᶠ w in 𝓝 (base u,(0:ℝ)), ∀ i, path D w ≠ w.1.1 i := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun w : Data (N m) × ℝ => w.1.1 i) := by fun_prop
    exact ((BranchCirclePath.smooth D).continuousAt.ne_iff_eventually_ne c.continuousAt).mp
      (by rw [BranchCirclePath.center]; exact C.root.1 i)
  have line : Continuous (fun w : Data (N m) × ℝ => (w.1,w.2 • Z)) := by fun_prop
  have src : ∀ᶠ w : Data (N m) × ℝ in 𝓝 (base u,0), (w.1,w.2 • Z) ∈ D.P.source := by
    apply line.continuousAt.eventually
    apply D.P.open_source.mem_nhds
    change (base u,(0:ℝ) • Z) ∈ D.P.source
    rw [zero_smul]
    exact D.src
  filter_upwards [off,src,lifted D,(analytic D).eventually (by simp),
    (BranchCirclePath.smooth D).eventually (by simp)] with w far srcw he sm c
  refine ⟨sm,c.continuousAt,srcw,?_⟩
  intro zero
  exact ⟨far,he.trans (by rw [show response D w = 0 from zero,zero_smul])⟩

theorem explicit (good : Good u) {t h z : ℝ} (tp : 0 ≤ t)
    (patch : Patch D (data u (t,h)) z) :
    path D (data u (t,h),z) = z • Z ∧ response D (data u (t,h),z) = axial m t h z := by
  have f : field (data u (t,h)).1 (data u (t,h)).2 (z • Z) = axial m t h z • Z :=
    BranchPairsAxis.actual good tp h z
  have lev : height 0 Z (z • Z) = z := by
    rw [height,sub_zero,real_inner_smul_right,real_inner_self_eq_norm_sq,BranchSixData.norm_Z]
    ring
  have eq : D.P (data u (t,h),z • Z) = (data u (t,h),z • Z) := by
    rw [D.coe,forward,BranchChartMap.coord,f,map_smul,C.inv.zero,smul_zero,add_zero,lev]
  have back : path D (data u (t,h),z) = z • Z := by rw [path,← eq,D.P.left_inv patch.inside]
  refine ⟨back,?_⟩
  rw [response,back,f,real_inner_smul_right,real_inner_self_eq_norm_sq,BranchSixData.norm_Z]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsChart
