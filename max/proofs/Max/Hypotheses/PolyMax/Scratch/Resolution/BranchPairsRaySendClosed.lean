import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendFixture

/-! # Backward confinement of competing arrivals

A field ray satisfying the angular test can only meet the closed
region inside its interior. If a competing start shares a terminal
of an inner start, that entire competing regular route lies in the
same region and so does its origin. This statement concerns any
additional physical start, independently of the original list.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendClosed

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsGeneric BranchPairsRayBasin
open BranchPairsRayWeakWide BranchPairsRayWeakStrip BranchPairsRaySendZone
open BranchPairsRaySendPath BranchPairsRaySendLoss BranchPairsRaySendCommon
open Diagonal Level RayIntegral JointTailCensus JointWeakFloor
open scoped ENNReal Classical RealInnerProductSpace
open BranchPairsRaySendProduct BranchPairsRaySendWindow BranchPairsRaySendChoose
open BranchPairsRayWeakReplay BranchPairsRayWeakLevel BranchPairsRayWeakRoom
open RaySurface MeasureTheory JointPolynomialCrowd JointPolynomialPrice
open BranchPairsRaySendBudget BranchPairsRaySendFixture
open JointTailNamed RayAngle RayChart RayTrace RayTube
open BranchPairsRayRegion BranchPairsRayFaces BranchPairsRayWeakCage BranchPairsRayWeakJet
open BranchPairsRayJet BranchArcSystem Metric Set

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {a : Data (N m)} {x y z c : Space} {t : unitInterval}
  {h γ P r : ℝ}

theorem inner (hp : 0 < h) (room : (2*(m:ℝ)+1)*h < r) (hx : Inner m h x) :
    x ∈ region m h r := by
  refine ⟨mem_closedBall_zero_iff.mpr (hx.1.trans room.le),?_⟩
  obtain ⟨lo,hi⟩ := abs_le.mp hx.2.2
  change left m h ≤ axial x ∧ axial x ≤ right m h
  unfold left right
  constructor <;> linarith

theorem confine (wall : Cage P a h r) (hc : Wide P c)
    (meets : (Prod.snd '' route a.1 a.2 x c ∩ region m h r).Nonempty) :
    closure (Prod.snd '' route a.1 a.2 x c) ⊆ region m h r := by
  let T := route a.1 a.2 x c
  have up : ∀ z ∈ Prod.snd '' T, Wide P (evaluate a z) := by
    rintro _ ⟨⟨u,z⟩,hz,rfl⟩
    have e : evaluate a z = path c u :=
      (show Level.Regular a.1 a.2 (path c u) z from
        connectedComponentIn_subset (locus a.1 a.2 (path c)) _ hz).value
    change Wide P (evaluate a z)
    rw [e]
    exact dilate hc (unitInterval.nonneg u)
  obtain ⟨w,hit,start⟩ := meets
  have conn : IsPreconnected T := isPreconnected_connectedComponentIn
  have sub : Prod.snd '' T ⊆ interior (region m h r) := by
    refine (conn.image _ continuous_snd.continuousOn).subset_of_closure_inter_subset
      isOpen_interior ⟨w,hit,(wall w start (up w hit)).1⟩ ?_
    intro z hz
    exact (wall _ (closure_minimal interior_subset (closed m h r) hz.1) (up _ hz.2)).1
  exact closure_minimal (sub.trans interior_subset) (closed m h r)

theorem enters (wall : Cage P a h r) (start : x ∈ region m h r)
    (hc : Wide P (evaluate a y))
    (hit : (t,y) ∈ closure (route a.1 a.2 x (evaluate a y))) :
    y ∈ interior (region m h r) := by
  let T := route a.1 a.2 x (evaluate a y)
  have non : T.Nonempty := closure_nonempty_iff.mp ⟨_,hit⟩
  have seed : ((0:unitInterval),x) ∈ T :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp non)
  have meet : (Prod.snd '' T ∩ region m h r).Nonempty :=
    ⟨x,mem_image_of_mem _ seed,start⟩
  have near : y ∈ closure (Prod.snd '' T) :=
    image_closure_subset_closure_image continuous_snd (mem_image_of_mem _ hit)
  exact (wall _ (confine wall hc meet near) hc).1

theorem backward (wall : Cage P a h r) (hc : Wide P c)
    (inside : y ∈ interior (region m h r)) (hit : (t,y) ∈ closure (route a.1 a.2 z c)) :
    z ∈ region m h r := by
  let T := route a.1 a.2 z c
  have near : y ∈ closure (Prod.snd '' T) :=
    image_closure_subset_closure_image continuous_snd (mem_image_of_mem _ hit)
  obtain ⟨w,hw,vis⟩ := mem_closure_iff.mp near _ isOpen_interior inside
  have non : T.Nonempty := closure_nonempty_iff.mp ⟨_,hit⟩
  have seed : ((0:unitInterval),z) ∈ T :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp non)
  exact confine wall hc (x := z) ⟨w,vis,interior_subset hw⟩
    (subset_closure (mem_image_of_mem Prod.snd seed))

theorem angular (gp : 0 < γ) (cp : 0 < c 0) (view : angle c ∈ window γ) :
    Wide γ⁻¹ c := (recover cp.ne') ▸ dilate (cone gp view) cp.le

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendClosed
