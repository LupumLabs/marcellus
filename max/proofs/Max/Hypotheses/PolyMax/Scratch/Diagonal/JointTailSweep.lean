import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailPivot

/-! # What a long unpaid lift must avoid

A regular observation in a source band, with a transverse Jacobian
and a tilted bearing, pays for its terminal whenever any part of the
same lift travels far enough. The far visit can be a singular limit.
The absence of full inverse gain is needed only at the observation.
All incoming starts remain in the statement about the remainder.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSweep

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral RayAtlas
open Resolution Resolution.SplitScale Resolution.BranchEigen Resolution.BranchCone
open Resolution.BranchCuspImplicit JointTailNamed JointTailPlane JointTailChord
open JointTailSlice JointTailTrace JointTailGrid JointWeakFloor RayShiftMixedRate
open JointTailPivot Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m d b L K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {j : Fin m} {x y e v : Space}
  {u : unitInterval} {C τ : ℝ}

def prone (e : Space) (a : Plane) (K : ℕ) := (2:ℝ)^K * |⟪e,dir a⟫| ≤ 1

theorem charged (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2 * bits L K+b+38 ≤ d) (s : Sample p q 0 z) (mem : y ∈ core s τ d)
    (arr : arrives s j y) (obs : (u,x) ∈ route p q (z j) (field p q y))
    (loc : band p q (bits L K) x) (axis : Axis p q x e) (trans : Transverse p q x e L)
    (tilt : ¬prone e (bearing p q y) K)
    (vis : v ∈ path p q (z j) (field p q y)) (high : 4 * reach p x (bits L K) < dist x v) :
    y ∈ JointTailGrid.paid s τ d L K := by
  have gt := lt_of_not_ge tilt
  have ch := active hp hq h bounds fee hd s mem arr obs axis trans gt.le
  obtain ⟨i,hit⟩ := JointTailGrid.cover ch.off loc
  have close : dist x x < reach p x (bits L K) / 64 := by
    rw [dist_self]
    exact div_pos (reach_pos ch.off _) (by norm_num)
  have final := JointTailPivot.far (continuous_const.dist continuous_id) vis high
  exact ⟨mem,mem_iUnion.mpr ⟨i,j,arr,x,hit,e,ch,gt,⟨(u,x),obs,close⟩,final⟩⟩

theorem confined (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2 * bits L K+b+38 ≤ d) (s : Sample p q 0 z) (mem : y ∈ bypass s τ d L K)
    (arr : arrives s j y) (obs : (u,x) ∈ route p q (z j) (field p q y))
    (loc : band p q (bits L K) x) (axis : Axis p q x e) (trans : Transverse p q x e L)
    (tilt : ¬prone e (bearing p q y) K) :
    ∀ v ∈ path p q (z j) (field p q y), dist x v ≤ 4 * reach p x (bits L K) := by
  intro v hv
  exact le_of_not_gt fun far => mem.2 (charged hp hq h bounds fee hd s mem.1
    arr obs loc axis trans tilt hv far)

theorem necessary (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (hd : 2 * bits L K+b+38 ≤ d) (s : Sample p q 0 z) (mem : y ∈ bypass s τ d L K)
    (arr : arrives s j y) (obs : (u,x) ∈ route p q (z j) (field p q y))
    (loc : band p q (bits L K) x) (vis : v ∈ path p q (z j) (field p q y))
    (high : 4 * reach p x (bits L K) < dist x v) :
    BranchSpectrum.Flat p q x L ∨ ∃ e, Axis p q x e ∧ Transverse p q x e L ∧
      prone e (bearing p q y) K := by
  rcases BranchSpectrum.alternative (FlowCrossing.regular obs).off q L with flat|⟨e,axis,tr⟩
  · exact Or.inl flat
  exact Or.inr ⟨e,axis,tr,by
    by_contra tilt
    exact high.not_ge (confined hp hq h bounds fee hd s mem arr obs loc axis tr tilt v vis)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSweep
