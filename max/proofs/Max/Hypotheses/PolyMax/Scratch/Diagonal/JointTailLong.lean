import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailDebit

/-! # An actual part of the unpaid integral with no angle restriction

Count every unpaid position reached from at least one source-band
start whose derivative has not collapsed and whose regular motion
passes the stated distance. This includes a strict excursion first
certified at a limit. Each counted position lies in one of the two
paid parts, even if it has several distinct arriving labels.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailLong

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral RayAtlas
open Resolution Resolution.SplitScale Resolution.BranchEigen Resolution.BranchCone
open JointTailNamed JointTailPlane JointTailChord JointTailMass JointTailSweep
open JointTailSlice JointTailTrace JointTailGrid JointWeakFloor RayShiftMixedRate
open JointTailDebit Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m d b L K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {j : Fin m} {y v : Space} {C τ : ℝ}

def long (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :=
  {y ∈ core s τ d | ∃ j, arrives s j y ∧ band p q (bits L K) (z j) ∧
    ¬BranchSpectrum.Flat p q (z j) L ∧ field p q y ∈
      JointTailVisit.travels p q (z j) (z j) (reach p (z j) (bits L K))}

omit [NeZero n] in
theorem start (s : Sample p q 0 z) (j : Fin m) (y : Space) :
    ((0:unitInterval),z j) ∈ route p q (z j) (field p q y) := by
  apply mem_connectedComponentIn
  change Regular p q (RayTube.path (field p q y) 0) (z j)
  simpa [RayTube.path] using s.reg j

theorem test (s : Sample p q 0 z) (mem : y ∈ core s τ d)
    (arr : arrives s j y) (loc : band p q (bits L K) (z j))
    (strong : ¬BranchSpectrum.Flat p q (z j) L)
    (vis : v ∈ path p q (z j) (field p q y))
    (high : 4 * reach p (z j) (bits L K) < dist (z j) v) : y ∈ long s τ d L K := by
  have zero : dist (z j) (z j) < reach p (z j) (bits L K) / 64 := by
    rw [dist_self]
    exact div_pos (reach_pos (s.reg j).off _) (by norm_num)
  exact ⟨mem,j,arr,loc,strong,⟨_,start s j y,zero⟩,
    JointTailPivot.far (continuous_const.dist continuous_id) vis high⟩

theorem measured (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) : MeasurableSet (long s τ d L K) := by
  obtain ⟨A⟩ := JointTailSlice.charts hp hq s τ d
  have mc : MeasurableSet (core s τ d) := A.cover ▸ MeasurableSet.iUnion A.measurable
  let T (j : Fin m) := JointTailVisit.travels p q (z j) (z j) (reach p (z j) (bits L K))
  let P (j : Fin m) := band p q (bits L K) (z j) ∧ ¬BranchSpectrum.Flat p q (z j) L
  have eq : long s τ d L K = core s τ d ∩
      ⋃ j, {y | arrives s j y} ∩ {y | P j} ∩ field p q ⁻¹' T j := by
    ext x
    simp only [long,P,T,mem_setOf_eq,mem_inter_iff,mem_iUnion,mem_preimage,and_assoc]
  rw [eq]
  exact mc.inter (MeasurableSet.iUnion fun j =>
    ((JointTailNamed.measurable s j).inter (MeasurableSet.const _)).inter
      ((JointTailVisit.opened (s.reg j) _ _).measurableSet.preimage
        (RayReached.field_measurable p q)))

theorem short (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2 * bits L K+b+38 ≤ d) (s : Sample p q 0 z) (mem : y ∈ residue s τ d L K)
    (arr : arrives s j y) (loc : band p q (bits L K) (z j))
    (strong : ¬BranchSpectrum.Flat p q (z j) L) :
    ∀ v ∈ path p q (z j) (field p q y), dist (z j) v ≤ 4 * reach p (z j) (bits L K) := by
  have safe := skip s (hidden s L K) mem arr
  by_contra! out
  obtain ⟨v,vis,high⟩ := out
  apply safe
  refine ⟨mem.1.1.1.2.1,strong,?_⟩
  intro e axis tr
  by_contra tilt
  exact high.not_ge (confined hp hq h bounds fee hd s mem.1 arr (start s _ _) loc
    axis tr tilt v vis)

theorem sub (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2 * bits L K+b+38 ≤ d) (s : Sample p q 0 z) :
    long s τ d L K ⊆ core s τ d \ residue s τ d L K := by
  rintro y ⟨mem,j,arr,loc,strong,_,w,hw,far⟩
  exact ⟨mem,fun bad => far.not_ge (short hp hq h bounds fee hd s bad arr loc strong _
    ⟨w,subset_closure hw,rfl⟩)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailLong
