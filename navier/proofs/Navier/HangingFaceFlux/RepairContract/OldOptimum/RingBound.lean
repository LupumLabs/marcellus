import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingEnergy

/-! The physical cost of the one-ring coarsener is bounded by its cost on P alone. -/

open MeasureTheory
namespace Navier.HangingFaceFlux.RepairContract.OldOptimum

open PhysicalRT0
open FrozenTrace (Square)
open TargetGap (Child box)
open FiniteComparison.SplitRT0 (horizontalComponent verticalComponent)

noncomputable section
open Classical

def childFaces (u : Coeff) (c : Child) : Faces :=
  ⟨horizontalComponent u c.1 c.2 (-1),horizontalComponent u c.1 c.2 1,
   verticalComponent u c.1 c.2 (-1),verticalComponent u c.1 c.2 1⟩

theorem childFaces_eval (u : Coeff) (c : Child) (z : ℂ) :
    (childFaces u c).onSquare (box c) z = fluxPiece u c z := by
  apply Complex.ext <;> dsimp [childFaces,Faces.onSquare,Faces.parent,ParentRT0.eval,
    fluxPiece,box,horizontalComponent,verticalComponent,centeredCoordinate,referenceCoordinate] <;> ring

theorem patch_difference_mass (u v : Coeff) :
    ‖fluxField u-fluxField v‖^2 =
      ∑ c, (1/4 : ℝ) * ((childFaces u c).difference (childFaces v c)).meanSq := by
  rw [physical_mismatch_sq]
  apply Finset.sum_congr rfl
  intro c _
  have h := (childFaces u c).difference_integral (childFaces v c) (box c)
  rw [show (box c).side^2 = 1/4 by norm_num [box]] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [TargetGap.field_ae (fluxPiece u) (fun c => (fluxPiece_smooth u c).continuous) c,
    TargetGap.field_ae (fluxPiece v) (fun c => (fluxPiece_smooth v c).continuous) c] with z hu hv
  change (fluxField u c) z = fluxPiece u c z at hu
  change (fluxField v c) z = fluxPiece v c z at hv
  rw [hu,hv,childFaces_eval,childFaces_eval]

/-- The two exterior-face components of a child, one in each coordinate direction. -/
def cornerSq (c : Child) (a : Faces) : ℝ :=
  (if c.1 = 0 then a.west else a.east)^2 + (if c.2 = 0 then a.south else a.north)^2

private theorem corner_bound (c : Child) (a : Faces) : cornerSq c a ≤ 4*a.meanSq := by
  rcases c with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [cornerSq,Faces.meanSq] <;>
    linarith only [sq_nonneg (a.west+2*a.east),sq_nonneg (2*a.west+a.east),
      sq_nonneg (a.south+2*a.north),sq_nonneg (2*a.south+a.north)]

theorem patch_corner_bound (v u : Coeff) :
    (∑ c, cornerSq c ((childFaces v c).difference (childFaces u c))) ≤
    16 * ‖fluxField v-fluxField u‖^2 := by
  rw [patch_difference_mass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  exact (corner_bound c _).trans_eq (by ring)

namespace FreshRing
variable {fine : Set Side}

/-- Zero on a side with an unchanged equal-size neighbor. On an affected side this is
the physical L² integral of the change on both old half-size neighbors. -/
def neighborCost (r : FreshRing fine) {f : ℝ} (h : r.Admissible f) (s : Side) : ℝ :=
  if hs : s ∈ fine then (r.neighbors s hs).changeSq ((r.coarsen h).neighbors s hs) s else 0

private def halfDefect (d : Data) (s : Side) (i : Fin 2) : ℝ :=
  s.normal (averagedFaces d) - s.halfNormal d i

private theorem cost_eq {f : ℝ} {r : FreshRing fine} (h : r.Admissible f) (s : Side) :
    6*r.neighborCost h s = halfDefect r.data s 0 ^ 2 + halfDefect r.data s 1 ^ 2 := by
  unfold neighborCost halfDefect
  rw [s.normal_mean]
  by_cases hs : s ∈ fine
  · rw [dif_pos hs]
    change 6 * (r.neighbors s hs).changeSq (r.neighbors s hs).project s = _
    rw [NeighborPair.project_changeSq,NeighborPair.delta,NeighborPair.mean,
      (h.inner s hs).1,(h.inner s hs).2,halfMean]
    ring
  · rw [dif_neg hs,halfMean,h.whole s hs]
    ring

/-- Full physical squared change on P and on exactly the retained one-ring cells. -/
def changeSq (r : FreshRing fine) {f : ℝ} (h : r.Admissible f) : ℝ :=
  ‖fluxField (r.coarsen h).parent.restrict-fluxField r.patch‖^2 +
    (r.neighborCost h .west+r.neighborCost h .east+r.neighborCost h .south+r.neighborCost h .north)

/-- The two changes on each side are opposite. On a side with an unchanged neighbor
the half-face discrepancy is zero, so the same energy formula holds for every layout. -/
theorem changeSq_eq {f : ℝ} {r : FreshRing fine} (h : r.Admissible f) :
    r.changeSq h = ‖fluxField (r.coarsen h).parent.restrict - fluxField r.patch‖ ^ 2 +
      ((r.data.west 0 - (averagedFaces r.data).west) ^ 2 +
        (r.data.east 0 - (averagedFaces r.data).east) ^ 2 +
        (r.data.south 0 - (averagedFaces r.data).south) ^ 2 +
        (r.data.north 0 - (averagedFaces r.data).north) ^ 2) / 3 := by
  have cost (s : Side) : 3 * r.neighborCost h s =
      (s.halfNormal r.data 0 - s.normal (averagedFaces r.data)) ^ 2 := by
    have he := cost_eq h s
    simp only [halfDefect, s.normal_mean, halfMean] at he ⊢
    linear_combination he / 2
  have hw := cost .west
  have he := cost .east
  have hs := cost .south
  have hn := cost .north
  simp only [Side.halfNormal, Side.normal] at hw he hs hn
  unfold changeSq
  linear_combination (hw + he + hs + hn) / 3

/-- Uniform over all 16 neighbor templates. Six times the neighbor cost is the sum
of the eight squared boundary-trace defects. Each physical child controls its two
orthogonal outer components by 16 times its cell mass. -/
theorem changeSq_le {f : ℝ} {r : FreshRing fine} (h : r.Admissible f) :
    r.changeSq h ≤ (11/3 : ℝ) * ‖fluxField (r.coarsen h).parent.restrict-fluxField r.patch‖^2 := by
  let v := (r.coarsen h).parent.restrict
  let d := r.data
  have hc : Admits ((averagedFaces d).data f) v :=
    (r.coarsen h).parent.restriction_admits (mean_parent_admits h.patch h.source)
  have corner :
      (∑ c, cornerSq c ((childFaces v c).difference (childFaces r.patch c))) =
      (halfDefect d .west 0 ^ 2 + halfDefect d .west 1 ^ 2) +
      (halfDefect d .east 0 ^ 2 + halfDefect d .east 1 ^ 2) +
      (halfDefect d .south 0 ^ 2 + halfDefect d .south 1 ^ 2) +
      (halfDefect d .north 0 ^ 2 + halfDefect d .north 1 ^ 2) := by
    simp only [Fintype.sum_prod_type,Fin.sum_univ_two,cornerSq,childFaces,Faces.difference,
      hc.west,hc.east,hc.south,hc.north,
      h.patch.west,h.patch.east,h.patch.south,h.patch.north]
    dsimp [Faces.data,halfDefect,Side.normal,Side.halfNormal,d]
    ring
  have bounds := patch_corner_bound v r.patch
  rw [corner] at bounds
  have hw := cost_eq h .west
  have he := cost_eq h .east
  have hs := cost_eq h .south
  have hn := cost_eq h .north
  change ‖fluxField v-fluxField r.patch‖^2 + _ ≤ (11/3 : ℝ)*‖fluxField v-fluxField r.patch‖^2
  dsimp only [d] at bounds
  linarith only [bounds,hw,he,hs,hn]

end FreshRing
end
end Navier.HangingFaceFlux.RepairContract.OldOptimum
