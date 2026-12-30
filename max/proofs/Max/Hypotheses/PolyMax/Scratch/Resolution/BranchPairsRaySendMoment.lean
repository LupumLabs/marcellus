import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendPath

/-! # The transverse change of the unsigned-coordinate formula is small

Here the signed mass is the sum of q over cubed distances. At a
fixed positive radial spacing, antipodal cancellation kills its
observer derivative even when the total mass is nonzero. This
controls the error caused by moving one label without its mate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendMoment

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open SignSpread SignSpread.Graph Diagonal Filter Topology Metric Set
open BranchPairsRaySendPath
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open scoped RealInnerProductSpace ContDiff

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {u : Idx m → Space} {t h : ℝ}

def mass (p : Fin (N m) → Space) (Q : Fin (N m) → ℝ) (y : Space) :=
  ∑ i, Q i / dist y (p i)^3

def amount (u : Idx m → Space) (t : ℝ) (w : ℝ × Space) :=
  mass (p u t) (q t w.1) w.2

theorem reflected (u : Idx m → Space) (t h : ℝ) (y : Space) :
    amount u t (h,-y) = amount u t (h,y) := by
  unfold amount mass
  rw [BranchPairsData.sum,BranchPairsData.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have flip (z : Space) : dist (-y) z = dist y (-z) := by
    simpa only [neg_neg] using (dist_neg_neg y (-z))
  simp only [charge,fst,snd,flip,neg_neg]
  exact add_comm ..

theorem start (good : Good u) (tp : 0 ≤ t) (i : Fin (N m)) : (0:Space) ≠ p u t i := by
  simpa using BranchPairsAxis.off good tp 0 i

theorem smooth (good : Good u) (tp : 0 ≤ t) :
    ContDiffAt ℝ 1 (amount u t) 0 := by
  unfold amount mass
  apply ContDiffAt.sum
  intro i _
  have top : ContDiffAt ℝ 1 (fun w : ℝ × Space => q t w.1 i) 0 := by
    unfold q BranchPairsSource.source
    fun_prop
  exact top.div ((contDiffAt_snd.dist ℝ contDiffAt_const (start good tp i)).pow 3)
    (pow_ne_zero _ (dist_ne_zero.mpr (start good tp i)))

theorem zero (good : Good u) (tp : 0 ≤ t) (y : Space) :
    fderiv ℝ (amount u t) 0 (0,y) = 0 := by
  have deriv (z : Space) :
      HasDerivAt (fun s : ℝ => amount u t (0,s • z))
        (fderiv ℝ (amount u t) 0 (0,z)) 0 := by
    have d : HasDerivAt (fun s : ℝ => ((0:ℝ),s • z)) (0,z) 0 :=
      (hasDerivAt_const (x := 0) 0).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const z) |>.congr_deriv
        (by simp)
    have first : HasFDerivAt (amount u t) (fderiv ℝ (amount u t) 0) ((0:ℝ),(0:ℝ) • z) := by
      rw [zero_smul]
      exact ((smooth good tp).differentiableAt one_ne_zero).hasFDerivAt
    exact first.comp_hasDerivAt 0 d
  have e := deriv (-y)
  simp only [smul_neg,reflected,show ((0:ℝ),-y) = -((0:ℝ),y) by simp,map_neg] at e
  linarith only [e.unique (deriv y)]

theorem small (good : Good u) (tp : 0 ≤ t) {η : ℝ} (ep : 0 < η) :
    ∀ᶠ w : ℝ × Space in 𝓝 0,
      |amount u t w - amount u t (w.1,axial w.2 • Z)| ≤ η * ‖side w.2‖ := by
  let snap := fun w : ℝ × Space => (w.1,axial w.2 • Z)
  have ct : Continuous snap := by unfold snap axial; fun_prop
  have lim : Tendsto (fun w => (w,snap w)) (𝓝 0) (𝓝 ((0:ℝ × Space),0)) := by
    have e : snap 0 = 0 := Prod.ext rfl (by simp [snap,axial])
    have q := ct.tendsto 0
    rw [e] at q
    exact tendsto_id.prodMk_nhds q
  have low := ((smooth good tp).hasStrictFDerivAt one_ne_zero).isLittleO.def ep
  filter_upwards [lim.eventually low] with w bound
  have eq : w-snap w = ((0:ℝ),side w.2) := Prod.ext (sub_self _) rfl
  rw [eq,zero good tp,sub_zero,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
    Real.norm_eq_abs] at bound
  exact bound

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendMoment
