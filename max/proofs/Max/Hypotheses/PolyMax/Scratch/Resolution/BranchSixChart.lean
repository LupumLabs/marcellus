import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixAxis

/-! # A single real inverse chart on the six-site family

Every member of the explicit family lies on the same reduced chart
at all small heights. For arbitrary nearby data, every zero of the
reduced equation in that window recovers an actual equilibrium with
the stated height inside the requested ball and away from every site.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixChart

open Electrostatics BranchArcSystem BranchSixData BranchSixPattern
open BranchCircleInverse BranchCirclePath BranchCircleCone BranchChart Filter Metric Set Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Model (L : ℕ) := BranchChartLine.Param (p 0) (q 0 0) 0 Z L L

variable {L : ℕ} {C : Model L} (D : Chart C)

structure Good (ρ : ℝ) (a : Data 6) (z : ℝ) : Prop where
  smooth : ContinuousAt (response D) (a,z)
  inside : (a,z • Z) ∈ D.P.source
  physical : response D (a,z) = 0 →
    path D (a,z) ∈ roots a 0 ρ ∧ height 0 Z (path D (a,z)) = z

theorem near {ρ : ℝ} (pos : 0 < ρ) :
    ∀ᶠ w : Data 6 × ℝ in 𝓝 (base,0), Good D ρ w.1 w.2 := by
  have c := (BranchCirclePath.smooth D).continuousAt
  have close : ∀ᶠ w in 𝓝 (base,(0:ℝ)), dist 0 (path D w) < ρ :=
    (continuousAt_const.dist c).eventually (gt_mem_nhds (by
       rwa [BranchCirclePath.center,dist_self]))
  have off : ∀ᶠ w in 𝓝 (base,(0:ℝ)), ∀ i, path D w ≠ w.1.1 i := by
    refine eventually_all.mpr fun i => ?_
    have cont : Continuous (fun w : Data 6 × ℝ => w.1.1 i) := by fun_prop
    exact (c.ne_iff_eventually_ne cont.continuousAt).mp (by
      rw [BranchCirclePath.center]; exact C.root.1 i)
  have line : Continuous (fun w : Data 6 × ℝ => (w.1,w.2 • Z)) := by fun_prop
  have src : ∀ᶠ w : Data 6 × ℝ in 𝓝 (base,0), (w.1,w.2 • Z) ∈ D.P.source := by
    apply line.continuousAt.eventually
    apply D.P.open_source.mem_nhds
    change (base,(0:ℝ) • Z) ∈ D.P.source
    rw [zero_smul]
    exact D.src
  have tgt : ∀ᶠ w : Data 6 × ℝ in 𝓝 (base,0), (w.1,w.2 • Z) ∈ D.P.target := by
    apply line.continuousAt.eventually
    apply D.P.open_target.mem_nhds
    change (base,(0:ℝ) • Z) ∈ D.P.target
    rw [zero_smul]
    exact (show D.P (base,0) = (base,0) by
      rw [D.coe]; exact BranchCircleInverse.center C) ▸ D.P.map_source D.src
  filter_upwards [close,off,tgt,src,lifted D,(analytic D).eventually (by simp)]
    with w lo far hw srcw he sm
  refine ⟨sm.continuousAt,srcw,?_⟩
  intro zero
  rw [zero,zero_smul] at he
  refine ⟨⟨lo.le,far,he⟩,?_⟩
  have hit := D.P.right_inv hw
  rw [D.coe,forward,BranchChartMap.coord] at hit
  obtain ⟨left,right⟩ := Prod.mk.inj hit
  rw [left] at right
  change height 0 Z (path D w) • Z + C.B (field w.1.1 w.1.2 (path D w)) = w.2 • Z at right
  rw [he,map_zero,add_zero] at right
  exact smul_left_injective ℝ (norm_ne_zero_iff.mp (by rw [norm_Z]; norm_num)) right

theorem exact_value {h t z ρ : ℝ} (small : |t|<1) (good : Good D ρ (data h t) z) :
    response D (data h t,z) = sample h t z := by
  have f : field (data h t).1 (data h t).2 (z • Z) = sample h t z • Z :=
    BranchSixAxis.actual small h z
  have lev : height 0 Z (z • Z) = z := by
    rw [height,sub_zero,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_Z]
    ring
  have eq : D.P (data h t,z • Z) = (data h t,z • Z) := by
    rw [D.coe,forward,BranchChartMap.coord,f,map_smul,C.inv.zero,smul_zero,add_zero,lev]
  have back : path D (data h t,z) = z • Z := by rw [path,← eq,D.P.left_inv good.inside]
  rw [response,back,f,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_Z]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSixChart
