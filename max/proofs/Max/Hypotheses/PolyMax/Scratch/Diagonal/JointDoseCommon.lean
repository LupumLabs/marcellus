import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseRatio
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBridgeUnique

/-! # Two signed arcs at exactly the same spatial coordinate

The first arc covers its entire actual physical component. The second
is unrestricted. At every parameter both positions are in a single
comparison ball with both time columns visible at its centre.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseCommon

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set
open JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteSpine JointWeakDeleteMerge
open JointMixedMate JointMixedLocus JointMixedSliceMap JointOrderCoord JointOrderSection
open JointOrderScale JointOrderPhysical JointOrderCurve JointOrderStar JointBridgeSection
open JointBridgeDeparture JointBridgeEnd JointDoseTube
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q Q R : Fin n → ℝ} {i l j : Fin n}
  {T : Finset Space} {x y : Space} {k : Axis} {f h : ℝ → Point}

theorem actual (r : Ready p q) (d : Directed q i j) (pair : Paired p q i j x y)
    (arc : Arc p q i j x y k m f) :
    (∀ u ∈ Icc (0:ℝ) 1, (f u).1 < 1) ∧ f '' Icc (0:ℝ) 1 = component p q i j x := by
  have low (u) (hu : u ∈ Icc (0:ℝ) 1) : (f u).1 ≤ 1 := by
    by_contra! above
    obtain ⟨_,_,_,g,_⟩ := cross arc (ends r d pair).1
      (ends r d (JointMixedMate.reverse pair)).1 hu above
    exact g.not_paired r d y pair
  have sub : f '' Icc (0:ℝ) 1 ⊆ component p q i j x := by
    rintro _ ⟨u,hu,rfl⟩
    exact JointBridgeEnd.along arc Subset.rfl isPreconnected_Icc low
      (left_mem_Icc.mpr zero_le_one) hu arc.first
  obtain ⟨_,_,_,_,cp,cn,hx,hy⟩ := JointBridgeUnique.full arc
  exact ⟨(JointBridgeSwitch.connected r d d pair arc low).2,
    Subset.antisymm sub ((minimal r d pair).least _ sub cp cn.2 hx hy)⟩

theorem common {K : Set Space} {w v : Point}
    (act : ∃ i, q i ≠ 0) (sr : ∃ i, (R-q) i ≠ 0)
    (cp : IsCompact K) (pc : IsPreconnected K) (hx : x ∈ K) (root : Equilibrium p q x)
    (a : K ⊆ zone p q Q k m) (b : K ⊆ zone p q R k m)
    (hw : w ∈ curve p q Q k m K) (hv : v ∈ curve p q R k m K)
    (eq : height k w = height k v) :
    ∃ z ∈ zone p q Q k m, z ∈ zone p q R k m ∧ w.2 ∈ disk p z m ∧ v.2 ∈ disk p z m := by
  obtain ⟨z,hz,u,hu,rfl⟩ := hw
  obtain ⟨g,_,hg⟩ := section_exists act sr cp pc b hx root
  have hg' := (hg ⟨z,hz⟩ (g ⟨z,hz⟩)).mpr rfl
  let v' := atPoint k (base p q R z) (g ⟨z,hz⟩)
  have vmem : v' ∈ curve p q R k m K := ⟨z,hz,_,hg',rfl⟩
  have same : height k v' = height k v := by
    rw [← eq,measured]
    exact (measured ..).symm
  rw [← (lifted act sr cp pc b hx root).2.2 vmem hv same]
  exact ⟨z,a hz,b hz,in_disk hu.1 k,in_disk hg'.1 k⟩

theorem sections (r : Ready p q) (di : Directed q i j) (dl : Directed q l j)
    (pair : Paired p q i j x y) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (same : Agree p q i l j x k m) :
    ∃ f h, Arc p q i j x y k m f ∧ f '' Icc (0:ℝ) 1 = component p q i j x ∧
      Arc p q l j x y k m h ∧ ∀ u ∈ Icc (0:ℝ) 1,
        height k (f u) = height k (h u) ∧
        ∃ z ∈ zone p q (merge q i j) k m, z ∈ zone p q (merge q l j) k m ∧
          (f u).2 ∈ disk p z m ∧ (h u).2 ∈ disk p z m := by
  obtain ⟨K,cp,pc,hx,a,b,ci,h,arc,cl⟩ := comparison r di dl pair tx out same
  have nz := left_ne_zero_of_mul (ne_of_gt same.2.2)
  obtain ⟨f,first⟩ := build r di di pair tx out ⟨same.1,same.1,mul_self_pos.mpr nz⟩
  have full := (actual r di pair first).2
  have ne := JointBridgeDeparture.distinct (JointOrderMates.single r di pair tx out same.1).2
  refine ⟨f,h,first,full,arc,fun u hu => ?_⟩
  have eq := JointBridgeDeparture.recover ne ((first.ordered _ hu).trans (arc.ordered _ hu).symm)
  have mem := ci (full ▸ mem_image_of_mem f hu)
  exact ⟨eq,common ⟨i,r.prepared.active i⟩ (live r dl) cp pc hx
    (ends r di pair).1 a b mem (cl u hu) eq⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseCommon
