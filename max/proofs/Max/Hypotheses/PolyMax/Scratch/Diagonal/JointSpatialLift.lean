import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallCross
import Max.Hypotheses.PolyMax.Scratch.Diagonal.FlowMark

/-! # Each named start occupies an open set of regular positions

A positive observation at nonzero time can be moved in physical
space. Change the terminal field vector while keeping that time fixed.
Persistence brings the original component back into a common local
tube. This makes the spatial sets open and pairwise disjoint without
choosing a terminal height or a measurable family of paths.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSpatialLift

open Electrostatics Level RayTube RayTrace RayChart JointLimited RayAngle
open Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x z y c : Space} {u : unitInterval}

def region (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  {y ∈ Above p q | ∃ c : Space, 0 < c 0 ∧ ∃ u, (u,y) ∈ route p q x c}

theorem unique (h : y ∈ region p q x) (k : y ∈ region p q z) : x = z := by
  obtain ⟨a,c,cp,t,ht⟩ := h
  obtain ⟨_,d,dp,v,hv⟩ := k
  exact FlowLift.unique cp dp (FlowLift.on ht cp a.2).symm (FlowLift.on hv dp a.2).symm ht hv

theorem regular (h : Regular p q c y) :
    ∀ᶠ w in 𝓝 y, Regular p q (field p q w) w := by
  obtain ⟨E,e,hy,ok⟩ := RayTube.inverse h
  have ct : Tendsto (field p q) (𝓝 y) (𝓝 c) :=
    h.value ▸ (analyticAt_field h.off q).continuousAt
  filter_upwards [E.open_source.mem_nhds hy,ct.eventually ok] with w hw r
  have eq : E.symm (field p q w) = w := by
    rw [← e]
    exact E.left_inv hw
  have k := r.2
  rwa [eq] at k

theorem opened (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    IsOpen (region p q x) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨a,c,cp,u,h⟩
  have first : ((0:unitInterval),x) ∈ route p q x c :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_,h⟩)
  have root : Regular p q 0 x := by simpa [path] using FlowCrossing.regular first
  have reg := FlowCrossing.regular h
  have up : (u:ℝ) ≠ 0 := by
    intro e
    have pos := a.2
    rw [FlowLift.signed h,e,zero_smul,PiLp.zero_apply] at pos
    exact pos.false
  obtain ⟨B,hB⟩ := exists_tube (show (u,y) ∈ locus p q (path c) from reg)
  let d (w : Space) := (u:ℝ)⁻¹ • field p q w
  have dt : Tendsto d (𝓝 y) (𝓝 c) := by
    have ct : ContinuousAt d y := continuousAt_const.smul (analyticAt_field reg.off q).continuousAt
    have e : d y = c := by unfold d; rw [FlowLift.signed h,inv_smul_smul₀ up]
    exact e ▸ ct.tendsto
  have dc : ∀ᶠ b : Space in 𝓝 c, 0 < b 0 :=
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.continuousAt.eventually (lt_mem_nhds cp)
  have pair : Continuous (fun w : Space => (u,w)) := continuous_const.prodMk continuous_id
  filter_upwards [(JointThresholdDomain.above_open p q).mem_nhds a,regular reg,
    dt.eventually dc,dt.eventually (persist root h B.U (B.op.mem_nhds hB)),
    dt.eventually B.near,pair.continuousAt.eventually (B.op.mem_nhds hB)]
    with w aw rw' dp hit dv near
  obtain ⟨z,hz,inside⟩ := hit
  have sub : graph B.g (d w) '' B.T ⊆ route p q x (d w) := by
    unfold route
    rw [connectedComponentIn_eq hz]
    exact (B.connected _ dv).subset_connectedComponentIn
      (B.all _ dv ⟨inside,connectedComponentIn_subset _ _ hz⟩) (B.sub _ dv)
  refine ⟨aw,d w,dp,u,sub (B.all _ dv ⟨near,?_⟩)⟩
  change Regular p q (path (d w) u) w
  unfold path d
  rwa [smul_inv_smul₀ up]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSpatialLift
