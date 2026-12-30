import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWalk

/-! # Confinement of every walk except the two outer branches

The sample is fixed before testing the direction. For each effective
transverse chart all but two starts in the small ball keep their
entire regular walks inside the enlarged ball. This holds jointly
for every positive truncation and includes the spatial closure.
No generic-direction or nondegenerate-fold hypothesis enters.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGateExit

open Electrostatics Diagonal Diagonal.Level Diagonal.RayChart Diagonal.RayCount
open Diagonal.RayDirection Diagonal.RayFinite
open BranchPairsRayOscFrame BranchPairsRayOscLift BranchPairsRayOscGraph
open BranchPairsRayGate BranchPairsRayGateTwo BranchPairsRayWalk
open BranchChartLine (radius)
open BranchComplexChart (box)
open Metric Set

set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {x c : Space} {ρ : ℝ} {C : Frame p q x c L} (s : Sample p q 0 z)

def exits (s : Sample p q 0 z) (c x : Space) (ρ : ℝ) :=
  {j | dist (z j) x ≤ ρ ∧ ∃ R : ℝ, 0 < R ∧ ∃ y ∈ walk s c R j, 8*ρ ≤ dist y x}

theorem stay {j : Fin m} (near : dist (z j) x ≤ ρ) (safe : j ∉ exits s c x ρ)
    {R : ℝ} (pos : 0 < R) :
    closure (walk s c R j) ⊆ closedBall x (8*ρ) := by
  apply closure_minimal _ isClosed_closedBall
  exact fun _ h => mem_closedBall.mpr
    (le_of_not_gt fun e => safe ⟨near,R,pos,_,h,e.le⟩)

theorem common (x c : Space) (ρ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ j ∈ exits s c x ρ, ∃ y ∈ walk s c R j, 8*ρ ≤ dist y x := by
  classical
  let U := exits s c x ρ
  have test (j : U) : ∃ R : ℝ, 0 < R ∧ ∃ y ∈ walk s c R j, 8*ρ ≤ dist y x :=
    j.property.2
  choose A pos y visits far using test
  obtain ⟨b,high⟩ := (finite_range A).bddAbove
  refine ⟨max 1 b,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro j hj
  let k : U := ⟨j,hj⟩
  have le : A k ≤ max 1 b := (high (mem_range_self k)).trans (le_max_right _ _)
  exact ⟨y k,enlarge s c j (pos k) le (visits k),far k⟩

variable [NeZero n] (D : Lift C)
include D

theorem two (base : ∃ b : ℝ, field p q x = b • c) (rp : 0 < ρ) (fit : ρ ≤ radius p x L) :
    (exits s c x ρ).encard ≤ 2 := by
  obtain ⟨R,pos,all⟩ := common s x c ρ
  refine capacity s D base pos (ρ := ρ) _ ?_
  intro j
  obtain ⟨y,visit,far⟩ := all j j.property
  have low : gauge C (z j) ≤ 2*ρ := (small _ _).trans (j.property.1.trans (by linarith))
  have high : 2*ρ ≤ gauge C y := le_max_of_le_right (by linarith)
  obtain ⟨_,⟨w,hw,rfl⟩,eq⟩ := (conn s c R j).intermediate_value (first s c R j) visit
    (BranchPairsRayGate.continuous C).continuousOn ⟨low,high⟩
  obtain ⟨b,hb⟩ := base
  have line' : OnLine p q x c (point w) := by
    refine ⟨(time w : ℝ)*R-b,?_⟩
    rw [(reg w).value,hb,path,sub_smul]
  exact ⟨w,hw,slice D line' rp fit eq⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGateExit
