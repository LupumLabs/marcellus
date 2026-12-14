import Navier.HangingFaceFlux.RepairContract.OldOptimum.Ring

/-! The oriented face transfers evaluated as normal components at physical points. -/

namespace Navier.HangingFaceFlux.RepairContract.OldOptimum

open PhysicalRT0
open TargetGap (lo)
noncomputable section

/-- Ordinary tangential coordinate starts at the first endpoint of the selected half
edge. The normal coordinate increases from the parent into its fine neighbor. -/
def Side.point (s : Side) (i : Fin 2) (n t : ℝ) : ℂ := match s with
  | .west => ⟨-n,lo i+t⟩ | .east => ⟨1+n,lo i+t⟩
  | .south => ⟨lo i+t,-n⟩ | .north => ⟨lo i+t,1+n⟩

def Side.localVector (s : Side) (v : ℂ) : ℂ := match s with
  | .west => ⟨-v.re,v.im⟩ | .east => v
  | .south => ⟨-v.im,v.re⟩ | .north => ⟨v.im,v.re⟩

def Side.value (s : Side) (i : Fin 2) (b : Faces) (n t : ℝ) : ℂ :=
  s.localVector ((s.globalFaces b).onSquare (s.square i) (s.point i n t))

theorem Side.value_eq (s : Side) (i : Fin 2) (b : Faces) (n t : ℝ) :
    s.value i b n t = b.parent.eval ⟨2*n,2*t⟩ := by
  cases s <;> apply Complex.ext <;> dsimp [Side.value,Side.localVector,Side.point,Side.globalFaces,
    Side.square,Faces.onSquare,Faces.parent,ParentRT0.eval] <;> ring

/-- The two descriptions of every point on the shared tangential edge coincide. -/
theorem Side.shared_edge (s : Side) (n : ℝ) : s.point 0 n (1/2) = s.point 1 n 0 := by
  cases s <;> norm_num [Side.point,lo]

namespace NeighborPair

def physicalOuter (p : NeighborPair) (s : Side) : Fin 4 → ℝ → ℝ :=
  ![fun t => (s.value 0 p.lower (1/2) t).re,fun t => (s.value 1 p.upper (1/2) t).re,
    fun n => (s.value 0 p.lower n 0).im,fun n => (s.value 1 p.upper n (1/2)).im]

theorem physicalOuter_eq (p : NeighborPair) (s : Side) : p.physicalOuter s = p.outer := by
  funext i r
  fin_cases i <;> norm_num [physicalOuter,outer,Side.value_eq,Faces.parent,ParentRT0.eval]

theorem physical_outer_subsegment (p : NeighborPair) (s : Side) (i : Fin 4) (a b : ℝ) :
    Set.EqOn (p.project.physicalOuter s i) (p.physicalOuter s i) (Set.Icc a b) := by
  simp only [physicalOuter_eq,preserves_outer]
  exact Set.eqOn_refl _ _

theorem physical_divergence (p : NeighborPair) (s : Side) (z : ℂ) :
    planarDivergence ((s.globalFaces p.project.lower).onSquare (s.square 0)) z =
      planarDivergence ((s.globalFaces p.lower).onSquare (s.square 0)) z ∧
    planarDivergence ((s.globalFaces p.project.upper).onSquare (s.square 1)) z =
      planarDivergence ((s.globalFaces p.upper).onSquare (s.square 1)) z := by
  simp only [Faces.onSquare_divergence,s.net_global,p.preserves_net.1,p.preserves_net.2,and_self]

theorem physical_shared {p : NeighborPair} (h : p.shared) (s : Side) (n : ℝ) :
    (s.value 0 p.project.lower n (1/2)).im = (s.value 1 p.project.upper n 0).im := by
  have hh := preserves_shared h
  simpa [Side.value_eq,Faces.parent,ParentRT0.eval,shared] using hh

end NeighborPair

/-- Orthogonal projection of two equal-length half-face constants onto the restriction
image of full-face constants, in their Euclidean coefficient coordinates. -/
def halfProjection : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun a := fun _ => halfMean a
  map_add' a b := by funext i; dsimp [halfMean]; ring
  map_smul' c a := by funext i; dsimp [halfMean,smul_eq_mul]; ring

theorem halfProjection_spec (a : Fin 2 → ℝ) :
    halfProjection (halfProjection a) = halfProjection a ∧
    halfProjection a 0 = halfProjection a 1 ∧
    halfMean (halfProjection a) = halfMean a ∧
    (∀ c : ℝ, ((a 0-halfProjection a 0)*c + (a 1-halfProjection a 1)*c)/2 = 0) := by
  refine ⟨?_,rfl,?_,?_⟩
  · funext i; dsimp [halfProjection,halfMean]; ring
  · dsimp [halfProjection,halfMean]; ring
  · intro c; dsimp [halfProjection,halfMean]; ring

theorem OldRing.restrict_admissible {fine : Set Side} (r : OldRing fine)
    (hi : ∀ s (hs : s ∈ fine), (r.neighbors s hs).lower.west = s.normal (parentFaces r.parent) ∧
      (r.neighbors s hs).upper.west = s.normal (parentFaces r.parent))
    (hi' : ∀ s (hs : s ∈ fine), (r.neighbors s hs).shared) :
    r.restrict.Admissible (r.parent.xSlope+r.parent.ySlope) := by
  refine ⟨r.parent.restriction_admits ?_,fun _ => rfl,?_,?_,hi'⟩
  · constructor <;> intros <;> rfl
  · intro s hs
    change s.halfNormal ((parentFaces r.parent).data _) 0 = s.halfNormal ((parentFaces r.parent).data _) 1
    rw [s.normal_data,s.normal_data]
  · intro s hs
    simpa only [restrict,Side.normal_data] using hi s hs

end
end Navier.HangingFaceFlux.RepairContract.OldOptimum
