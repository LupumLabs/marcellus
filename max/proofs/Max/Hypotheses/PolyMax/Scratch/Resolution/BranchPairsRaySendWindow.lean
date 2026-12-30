import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendBypass
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusArc

/-! # A single measurable aperture for all named roots

Before applying any sparse-component charge, remove both families
of measurable personal envelopes from the same window. Their
intersections with this window have zero area. Every actual arrival
within the aperture on the original sample survives the grid, the
hidden-angle removal and the two fixed spherical tests.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendWindow

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open Diagonal RaySurface RayAngle BranchPairsRayWeakWide
open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open BranchPairsRayWeakStrip BranchPairsRayWeakRoom BranchPairsRayFocusRealize
open BranchPairsRayFocusScale BranchPairsRayBasin BranchPairsRaySendCommon
open BranchPairsRaySendZone JointTailChord RayIntegral RayTrace
open PolyMax.Resolution.SplitScale
open BranchPairsRayWeakFloor JointWeakFloor BranchPairsRaySendBypass
open JointTailDebit JointTailSlice JointTailMass JointTailNamed MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section


variable {m e d L K : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space}
  {B R h δ s γ τ : ℝ} {y : Space}

def aperture (v : Level.Sample a.1 a.2 0 z) (τ : ℝ) (d L K : ℕ) (γ : ℝ) :=
  window γ \ ((⋃ j, cover (marks v τ d) j) ∪ (⋃ j, cover (hidden v L K) j))

theorem measured (v : Level.Sample a.1 a.2 0 z) (τ : ℝ) (d L K : ℕ) (γ : ℝ) :
    MeasurableSet (aperture v τ d L K γ) :=
  (BranchPairsRayFocusArc.measurable γ).diff
    ((MeasurableSet.iUnion fun _ => measurableSet_toMeasurable ..).union
      (MeasurableSet.iUnion fun _ => measurableSet_toMeasurable ..))

theorem blind (room : 2 ≤ (2:ℝ)^K * γ) (test : Replay (Fit e s d L K γ) a B R h δ)
    (b : Basin a z B R h δ) (stay : Stays a z h γ) (j : Fin (2*m)) :
    hidden b.sample L K j ∩ window γ = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro v ⟨⟨_,bright,all⟩,hv⟩
  obtain ⟨e',ax,tr⟩ := (PolyMax.Resolution.BranchSpectrum.alternative
    (b.sample.reg j).off a.2 L).resolve_left bright
  have start : ((0:unitInterval),z j) ∈ route a.1 a.2 (z j) (dir v) := by
    apply mem_connectedComponentIn
    change Level.Regular a.1 a.2 (RayTube.path (dir v) 0) (z j)
    simpa [RayTube.path] using b.sample.reg j
  have pos := stay j _ (show 0 < dir v 0 from zero_lt_one)
    (by simpa [angle,dir] using hv) _ _ (subset_closure start)
  have act := test.1.1.regular.1.active
  exact BranchPairsRaySendAxis.visible (b.sample.reg j).off ⟨0,act 0⟩
    (test.2 _ pos).signal ax tr room hv (all e' ax tr)

theorem area (sp : 0 < s) (gp : 0 < γ) (room : 2 ≤ (2:ℝ)^K * γ)
    (test : Replay (Fit e s d L K γ) a (bill (N m) s d) R h δ)
    (b : Basin a z (bill (N m) s d) R h δ)
    (stay : Stays a z h γ) (floor : Floor a.1 a.2 τ) :
    volume (aperture b.sample τ d L K γ) = ENNReal.ofReal (1-γ) := by
  have empty (j) : marks b.sample τ d j ∩ window γ = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro v ⟨inMark,hv⟩
    have le := BranchPairsRayWeakOutside.banded sp (layout_of test) floor stay j inMark
    exact hv.2.not_ge le.2.2
  have null (E : Fin (2*m) → Set Plane) (clear : ∀ j, E j ∩ window γ = ∅) :
      volume ((⋃ j, cover E j) ∩ window γ) = 0 := by
    rw [iUnion_inter]
    apply measure_iUnion_null
    intro j
    rw [cover,Measure.measure_toMeasurable_inter_of_sFinite
      (BranchPairsRayFocusArc.measurable γ),clear,measure_empty]
  unfold aperture
  refine (measure_sdiff_null' ?_).trans (BranchPairsRayFocusArc.area gp)
  rw [inter_comm,union_inter_distrib_right]
  exact measure_union_null (null _ empty) (null _ (blind room test b stay))

theorem survives (test : Replay (Fit e s d L K γ) a B R h δ)
    (b : Basin a z B R h δ) (stay : Stays a z h γ)
    (arr : y ∈ RayReached.ends b.sample)
    (view : bearing a.1 a.2 y ∈ aperture b.sample τ d L K γ) :
    y ∈ RayPruneSectionDebit.rest b.sample τ d L K := by
  obtain ⟨j,hit⟩ := ((RayReached.iff b.sample).mp arr).2
  have pt := stay j _ arr.1.2 view.1 _ _ hit
  have tail : y ∈ JointTailSlice.tail b.sample d := ⟨arr,view.1.1,(test.2 _ pt).safe.2.1.unsigned⟩
  refine ⟨⟨⟨⟨tail,?_⟩,?_⟩,?_⟩,?_⟩
  · rintro ⟨i,_,c⟩
    exact view.2 (.inl (mem_iUnion.mpr ⟨i,c⟩))
  · rintro ⟨_,seen⟩
    obtain ⟨i,mem⟩ := mem_iUnion.mp seen
    exact pane test b stay arr view.1 _ mem
  · rintro ⟨i,_,c⟩
    exact view.2 (.inr (mem_iUnion.mpr ⟨i,c⟩))
  rintro ⟨_,seen⟩
  obtain ⟨i,mem⟩ := mem_iUnion.mp seen
  exact BranchPairsRaySendBypass.sphere test b stay arr view.1 _ _ mem

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendWindow
