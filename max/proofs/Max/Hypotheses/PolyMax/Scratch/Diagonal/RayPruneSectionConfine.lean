import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionBypass

/-! # Geometry of every nonflat start still reaching the angular remainder

Every such path lies either in the original short ball or in one
explicit closed annulus. In the annular case the same prefix, bearing
and exterior derivative bounds hold across the full closure, even on
the two bounding spheres. Neither alternative asserts an upper bound
on the occupancy of the region.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionConfine

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral
open Resolution Resolution.SplitScale Resolution.BranchEigen Resolution.BranchCone
open JointTailNamed JointTailPlane JointTailChord JointTailMass JointTailSweep JointTailSlice
open JointTailTrace JointTailGrid JointWeakFloor RayShiftMixedRate RayLengths
open RayPruneSectionInterval RayPruneSectionDebit RayPruneSectionWide Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m d b L K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {j : Fin m} {y : Space} {C τ : ℝ}

theorem orientation (s : Sample p q 0 z) (hy : y ∈ rest s τ d L K)
    (arr : arrives s j y) (strong : ¬ BranchSpectrum.Flat p q (z j) L) :
    ∃ e, Axis p q (z j) e ∧ Transverse p q (z j) e L ∧ ¬ prone e (bearing p q y) K := by
  have safe := skip s (JointTailDebit.hidden s L K) hy.1 arr
  by_contra! none
  exact safe ⟨hy.1.1.1.1.2.1,strong,none⟩

def Annulus (p : Fin n → Space) (q : Fin n → ℝ) (x y : Space) (L K : ℕ) :=
  ∃ (i l : Fin n) (e : Space), gap p x = dist x (p i) ∧
    RaySplit.Layout p x (p i) (group p i l) ∧ Active p q i l ∧
    Chart p q x e (bearing p q y) L K ∧
    (∀ v ∈ path p q x (field p q y),
      dist v (p i) ∈ Icc (left p q i l (bits L K)) (right p i l (bits L K)) ∧
      Wide p q (p i) (group p i l) (bits L K) (dist v (p i)))

theorem annular (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2 * bits L K+b+38 ≤ d) (s : Sample p q 0 z)
    (hy : y ∈ rest s τ d L K) (arr : arrives s j y)
    (strong : ¬ BranchSpectrum.Flat p q (z j) L) (out : ¬ band p q (bits L K) (z j)) :
    Annulus p q (z j) y L K := by
  obtain ⟨e,axis,tr,tilt⟩ := orientation s hy arr strong
  have ht := lt_of_not_ge tilt
  have obs := JointTailLong.start s j y
  have test := JointTailPivot.active hp hq h bounds fee hd s hy.1.1.1 arr obs axis tr ht.le
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => dist (z j) (p i))
  change gap p (z j) = dist (z j) (p i) at hi
  obtain ⟨l,lay⟩ := layout ((s.reg j).off i) (fun k => hi ▸ nearest p (z j) k)
  obtain ⟨act,closed⟩ := RayPruneSectionBypass.visit hp hq h bounds fee hd s hy arr
    ⟨_,subset_closure obs,rfl⟩ out hi lay strong test ht
  refine ⟨i,l,e,hi,lay,act,test,?_⟩
  intro v hv
  have here := closed v hv
  exact ⟨here,wide act here.1 here.2⟩

theorem alternative (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2 * bits L K+b+38 ≤ d) (s : Sample p q 0 z)
    (hy : y ∈ rest s τ d L K) (arr : arrives s j y)
    (strong : ¬ BranchSpectrum.Flat p q (z j) L) :
    (band p q (bits L K) (z j) ∧
      ∀ v ∈ path p q (z j) (field p q y), dist (z j) v ≤ 4 * reach p (z j) (bits L K)) ∨
    Annulus p q (z j) y L K := by
  by_cases loc : band p q (bits L K) (z j)
  · exact .inl ⟨loc,JointTailLong.short hp hq h bounds fee hd s hy.1 arr loc strong⟩
  exact .inr (annular hp hq h bounds fee hd s hy arr strong loc)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionConfine
