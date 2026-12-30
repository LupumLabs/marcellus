import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayRegion
import Max.Hypotheses.PolyMax.Diagonal.RayTrace
import Max.Hypotheses.PolyMax.Diagonal.RayAngle

/-! # Trapping an entire regular component and its closure

The same spatial estimate applies to every positive multiple of
every ray in a fixed strip of the open angular square. The field
norm, the transverse displacement, and the spatial radius are
bounded at all visited points and at all limiting contacts.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayRoute

open BranchArcSystem BranchCircleInverse BranchPairsData BranchPairsRayJet BranchPairsRayCone
open BranchPairsRayRegion Diagonal Diagonal.RaySurface Diagonal.RayAngle
open Diagonal.RayTrace Diagonal.RayTube Diagonal.RayChart
open Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {h r δ : ℝ} {a : Data (N m)} {x y c : Space} {v : unitInterval}

def strip : Set Plane := Ioo (0:ℝ) 1 ×ˢ Ioo (1/2:ℝ) 1

theorem cone {d : Plane} (hd : d ∈ strip) : Up (dir d) := by
  have small (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : x^2 ≤ 1 := by
    nlinarith [hx.1,hx.2]
  have v : ‖dir d‖^2 ≤ 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dir,Fin.sum_univ_succ,sq_abs]
    linarith [small _ hd.1,small d.2 ⟨by linarith [hd.2.1],hd.2.2⟩]
  have eq : axial (dir d) = d.2 := by
    simp [axial,Z,BranchCircleData.e,EuclideanSpace.inner_single_left,dir]
  unfold Up
  rw [eq]
  nlinarith [hd.2.1]

theorem dilate (hc : Up c) {s : ℝ} (hs : 0 ≤ s) : Up (s • c) := by
  rw [Up,axial,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,real_inner_smul_right,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc hs

structure Size (a : Data (N m)) (h δ : ℝ) (y : Space) : Prop where
  off : ∀ i, y ≠ a.1 i
  force : ‖evaluate a y‖ ≤ δ
  planar : ‖side y‖ ≤ δ
  distance : ‖y‖ ≤ (2*(m:ℝ)+2)*h

theorem capture (wall : Wall a h r δ) (start : x ∈ region m h r) (hc : Up c)
    (hit : (v,y) ∈ closure (route a.1 a.2 x c)) : Size a h δ y := by
  let T := route a.1 a.2 x c
  have conn : IsPreconnected T := isPreconnected_connectedComponentIn
  have lim : y ∈ closure (Prod.snd '' T) :=
    image_closure_subset_closure_image continuous_snd (mem_image_of_mem _ hit)
  have sample : T.Nonempty := closure_nonempty_iff.mp ⟨_,hit⟩
  have root : ((0:unitInterval),x) ∈ T :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp sample)
  have all : ∀ z ∈ Prod.snd '' T, Up (evaluate a z) := by
    rintro _ ⟨⟨u,z⟩,hz,rfl⟩
    have e : evaluate a z = path c u :=
      (show Level.Regular a.1 a.2 (path c u) z from
        connectedComponentIn_subset (locus a.1 a.2 (path c)) _ hz).value
    change Up (evaluate a z)
    rw [e]
    exact dilate hc (unitInterval.nonneg u)
  obtain ⟨reg,up⟩ := confine wall (conn.image _ continuous_snd.continuousOn)
    ⟨x,mem_image_of_mem _ root,start⟩ all y lim
  obtain ⟨_,field,planar,dist⟩ := wall.shield _ reg up
  exact ⟨wall.off _ reg,field,planar,dist⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayRoute
