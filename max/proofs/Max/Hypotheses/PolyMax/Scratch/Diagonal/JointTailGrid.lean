import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailBox
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterGrid

/-! # Pay for all long transverse excursions at the source scales

The grid uses only the sources, their intersite distances and three
crossover lengths per prefix. Its cost has no dependence on height,
aspect ratio or the depth of cancellation. Outside this finite menu
a route may still travel. That case stays in the remainder.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailGrid

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral RayAtlas
open Resolution.SplitScale JointTailNamed JointTailPlane JointTailChord JointTailPass
open JointTailSection JointTailTally JointTailSlice JointTailVisit RayClusterGrid RayClusterBand
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

variable {n m L K d M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ} {x y : Space}

def band (p : Fin n → Space) (q : Fin n → ℝ) (M : ℕ) (x : Space) :=
  ∃ i u, gap p x = dist x (p i) ∧
    1 ≤ (2:ℝ)^(M+33) * RayCrossover.tail (gap p x) (RayLengths.lengths p q i u)

theorem cover (off : ∀ i, x ≠ p i) (mem : band p q M x) :
    ∃ v : Cell n (M+6), x ∈ bucket p q v := by
  obtain ⟨i,u,near,h⟩ := mem
  rw [show M+33 = M+6+27 by omega] at h
  obtain ⟨j,pos,le,lt⟩ := RayClusterBand.band (gap_pos off) h
  rw [near] at lt
  obtain ⟨w,hw⟩ := Resolution.HeightMomentGrid.find (M+6) 6 pos lt
  refine ⟨((i,u,j),w),⟨pos,lt,le.trans ?_⟩,hw⟩
  linarith only [gap_pos off]

theorem close (v : Cell n (M+6)) : JointTailBox.Close p (bucket p q v) M := by
  intro c hc w hw
  have near : dist c w ≤ reach p c (M+6) := by
    rw [dist_comm]
    exact short hc hw
  refine near.trans_eq ?_
  unfold reach
  rw [pow_add]
  ring

def bill (n L K : ℕ) := cost n (bits L K+6) * 2

def paid (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :=
  JointTailBox.paid s τ d L K (bucket p q (L := bits L K+6))

def bypass (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :=
  core s τ d \ paid s τ d L K

def left (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :=
  RayApart.charge p q (bypass s τ d L K)

theorem split (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :
    unpaid s τ d = left s τ d L K + RayApart.charge p q (paid s τ d L K) ∧
      RayApart.charge p q (paid s τ d L K) ≤ (bill n L K : ℝ≥0∞) := by
  simpa only [paid,bill,left,bypass,card] using
    JointTailBox.split hp hq s τ d (L := L) (K := K) (fun v => close v)

theorem measured (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d L K : ℕ) :
    MeasurableSet (bypass s τ d L K) := by
  obtain ⟨A⟩ := JointTailSlice.charts hp hq s τ d
  have mc : MeasurableSet (core s τ d) := A.cover ▸ MeasurableSet.iUnion A.measurable
  exact mc.diff (mc.inter (MeasurableSet.iUnion fun i =>
    JointTailVisit.measured s (bucket p q i) L K))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailGrid
