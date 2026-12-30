import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDebit

/-! # No remaining path can cross either face of a tilted wide annulus

The witness may be any regular visit of any one arrival. The interval
controls the whole spatial closure, including the initial and final
positions. It applies to every tied nearest label and every compatible
prefix. In particular, neither face incurs a number-of-scales fee.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionBypass

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral
open Resolution Resolution.SplitScale JointTailNamed JointTailPlane JointTailChord
open JointTailTrace JointTailGrid JointWeakFloor RayShiftMixedRate RayLengths
open RayPruneSectionInterval RayPruneSectionHits RayPruneSectionDebit Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m d b L K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {j : Fin m} {x y e : Space} {i l : Fin n} {C τ : ℝ}

theorem faces (s : Sample p q 0 z) (hy : y ∈ rest s τ d L K) (arr : arrives s j y)
    (vis : x ∈ path p q (z j) (field p q y))
    (lay : RaySplit.Layout p x (p i) (group p i l)) (act : Active p q i l)
    (lo : left p q i l (bits L K) < dist x (p i)) (hi : dist x (p i) < right p i l (bits L K))
    (test : Chart p q x e (bearing p q y) L K)
    (tilt : 1 < (2:ℝ)^K * |⟪e,dir (bearing p q y)⟫|) :
    ∀ v ∈ path p q (z j) (field p q y),
      dist v (p i) ∈ Icc (left p q i l (bits L K)) (right p i l (bits L K)) := by
  have here := wide act lo.le hi.le
  have inFace := wide act le_rfl (lo.trans hi).le
  have outFace := wide act (lo.trans hi).le le_rfl
  intro v hv
  constructor
  · by_contra! bad
    exact hy.2 ⟨hy.1,mem_iUnion.mpr ⟨(i,l,false),
      ⟨x,e,_,lay,here,inFace,test,tilt⟩,j,arr,crosses hv vis bad lo⟩⟩
  · by_contra! bad
    exact hy.2 ⟨hy.1,mem_iUnion.mpr ⟨(i,l,true),
      ⟨x,e,_,lay,here,outFace,test,tilt⟩,j,arr,crosses vis hv hi bad⟩⟩

theorem visit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2 * bits L K+b+38 ≤ d) (s : Sample p q 0 z)
    (hy : y ∈ rest s τ d L K) (arr : arrives s j y)
    (vis : x ∈ path p q (z j) (field p q y))
    (out : ¬ band p q (bits L K) x) (near : gap p x = dist x (p i))
    (lay : RaySplit.Layout p x (p i) (group p i l))
    (strong : ¬ BranchSpectrum.Flat p q x L)
    (test : Chart p q x e (bearing p q y) L K)
    (tilt : 1 < (2:ℝ)^K * |⟪e,dir (bearing p q y)⟫|) :
    Active p q i l ∧ ∀ v ∈ path p q (z j) (field p q y),
      dist v (p i) ∈ Icc (left p q i l (bits L K)) (right p i l (bits L K)) := by
  have fine : ¬ BranchSpectrum.Flat p q x (bits L K) := by
    intro low
    exact strong ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (show L ≤ bits L K by unfold bits; omega)) (norm_nonneg _)).trans low)
  have dom := RayPruneSectionOffband.dominates hp hq h bounds fee hd s hy.1.1.1 arr vis
    out near lay fine
  obtain ⟨act,lo,hi⟩ := RayPruneSectionDeep.start (hq i) out near lay dom
  exact ⟨act,faces s hy arr vis lay act lo hi test tilt⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionBypass
