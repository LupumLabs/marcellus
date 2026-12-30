import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailBend

/-! # A charge for nonflat starts with visible curvature

A displacement that exceeds the pane radius carries an actual terminal
position into the measurable paid set, regardless of the initial distance
to the nearest site or the choice of an arriving index.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailMotionClass

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral RayAtlas
open Resolution Resolution.SplitScale Resolution.BranchEigen Resolution.BranchCone
open Resolution.BranchCuspImplicit JointTailNamed JointTailPlane JointTailChord
open JointTailSlice JointTailTrace JointTailGrid JointWeakFloor RayShiftMixedRate
open RayClusterHessian RaySplit RayCrossover RayLengths JointTailLong JointTailDebit
open Conditioned (slope slope_pos)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m d b L K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {y v : Space} {j : Fin m} {τ C B : ℝ}

theorem enters (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b) (cap : Cap B) (bp : 0 < B)
    (hd : 2 * bits L K+b+38 ≤ d) (s : Sample p q 0 z) (mem : y ∈ core s τ d)
    (arr : arrives s j y) (strong : ¬BranchSpectrum.Flat p q (z j) L)
    (curve : JointTailBend.bent p q (bits L K) B (z j))
    (vis : v ∈ path p q (z j) (field p q y))
    (high : 4 * reach p (z j) (bits L K) < dist (z j) v) : y ∈ long s τ d L K := by
  apply test s mem arr _ strong vis high
  exact JointTailBend.locate hp hq h bounds fee cap bp hd s mem arr
    ⟨_,subset_closure (start s _ _),rfl⟩ (s.reg j).off strong (by unfold bits; omega) curve

theorem limit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b) (cap : Cap B) (bp : 0 < B)
    (hd : 2 * bits L K+b+38 ≤ d) (s : Sample p q 0 z) (mem : y ∈ residue s τ d L K)
    (arr : arrives s j y) (strong : ¬BranchSpectrum.Flat p q (z j) L)
    (curve : JointTailBend.bent p q (bits L K) B (z j)) :
    ∀ v ∈ path p q (z j) (field p q y), dist (z j) v ≤ 4 * reach p (z j) (bits L K) := by
  intro v vis
  by_contra! high
  have hit := enters hp hq h bounds fee cap bp hd s mem.1.1 arr strong curve vis high
  exact (JointTailLong.sub hp hq h bounds fee hd s hit).2 mem

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailMotionClass
