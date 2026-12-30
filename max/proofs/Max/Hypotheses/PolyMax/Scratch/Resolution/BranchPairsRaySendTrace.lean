import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendWindow

/-! # Area contributed by each original start

Normalize the limiting field of the same branch to time one.
The area statement counts its actual reached positions on the
residual set immediately before paying for sparse components.
A contact shared with another name is still attributed to this
original start.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendTrace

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
open RayEnd RayChart RayCount RayPartition BranchPairsRaySendWindow

set_option autoImplicit false
noncomputable section


variable {n m e d L K : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space}
  {B R h δ s γ τ : ℝ} {y : Space} {v : Plane}

def trace (p : Fin n → Space) (q : Fin n → ℝ) (S : Set Space) (x : Space) :=
  {y ∈ S | ((1:unitInterval),y) ∈ closure (route p q x (field p q y))}

def weight [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {u : Fin m → Space}
    (b : Level.Sample p q 0 u) (τ : ℝ) (d L K : ℕ) (x : Space) :=
  RayApart.charge p q (trace p q (RayPruneSectionDebit.rest b τ d L K) x)

theorem hit (test : Replay (Fit e s d L K γ) a B R h δ) (b : Basin a z B R h δ)
    (stay : Stays a z h γ) (j : Fin (2*m)) (view : v ∈ window γ) :
    ∃ y ∈ RayReached.ends b.sample, bearing a.1 a.2 y = v ∧ arrives b.sample j y := by
  have prep := test.1.1.regular.1
  have small : (1:ℝ)/2 < 1 := by norm_num
  have stop : BranchPairsRayStop.Contact a (z j) v (1/2) := by
    apply BranchPairsRayFocusArc.contact (h := h) prep.inj prep.active small (b.sample.reg j)
    intro t y lim
    have loc := stay j (dir v) zero_lt_one (by simpa [angle,dir] using view) t y lim
    exact ⟨loc,(test.2 y loc).field.le,(test.2 y loc).side.le⟩
  obtain ⟨t,y,tp,le,crit,val,lim,_⟩ := stop
  let c := RayDirection.path (dir v) 1
  let w := RayDirection.sample (dir v) 1 b.sample
  have eq : RayTube.path (dir v) = c := by funext t; simp [c,RayTube.path,RayDirection.path]
  have re : route a.1 a.2 (z j) (dir v) = arc (starts c w j) := by
    rw [route,eq]
    exact connectedComponentIn_eq_image (show ((0:unitInterval),z j) ∈ locus a.1 a.2 c from
      w.reg j)
  rw [eq] at val
  rw [re] at lim
  have endpt : Reaches (starts c w j) t y := ⟨crit,val,lim⟩
  have acc : RayDirection.Accessible (dir v) b.sample y :=
    ⟨1,zero_lt_one,j,t,⟨tp,le.trans_lt small⟩,endpt⟩
  have result := (RayReached.fiber b.sample).mpr acc
  exact ⟨y,result.1,result.2,RayScale.normalized b.sample j tp endpt⟩

theorem owner (test : Replay (Fit e s d L K γ) a B R h δ) (b : Basin a z B R h δ)
    (stay : Stays a z h γ) (j : Fin (2*m))
    (view : v ∈ aperture b.sample τ d L K γ) :
    ∃ y ∈ RayPruneSectionDebit.rest b.sample τ d L K,
      bearing a.1 a.2 y = v ∧ arrives b.sample j y := by
  obtain ⟨y,arr,eq,own⟩ := hit test b stay j view.1
  exact ⟨y,BranchPairsRaySendWindow.survives test b stay arr (eq ▸ view),eq,own⟩

theorem amount (sp : 0 < s) (gp : 0 < γ) (room : 2 ≤ (2:ℝ)^K * γ)
    (test : Replay (Fit e s d L K γ) a (bill (N m) s d) R h δ)
    (b : Basin a z (bill (N m) s d) R h δ)
    (stay : Stays a z h γ) (floor : Floor a.1 a.2 τ) (j : Fin (2*m)) :
    ENNReal.ofReal (1-γ) ≤ weight b.sample τ d L K (z j) := by
  let V := aperture b.sample τ d L K γ
  have sub : ∀ v ∈ V, 1 ≤ number
      (trace a.1 a.2 (RayPruneSectionDebit.rest b.sample τ d L K) (z j))
      (bearing a.1 a.2) v := by
    intro v hv
    obtain ⟨y,h,eq,own⟩ := owner test b stay j hv
    have le : {y} ⊆ trace a.1 a.2 (RayPruneSectionDebit.rest b.sample τ d L K)
        (z j) ∩ bearing a.1 a.2 ⁻¹' {v} :=
      singleton_subset_iff.mpr ⟨⟨h,own⟩,eq⟩
    simpa [number] using ENat.toENNReal_mono (encard_mono le)
  have compare : (∫⁻ v, V.indicator (fun _ => (1:ℝ≥0∞)) v) ≤ weight b.sample τ d L K (z j) := by
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ V
    · simpa [RayBudget.window,hv,hv.1.1] using sub v hv
    simp [hv]
  rw [lintegral_indicator (BranchPairsRaySendWindow.measured ..),setLIntegral_const,one_mul,
    BranchPairsRaySendWindow.area sp gp room test b stay floor] at compare
  exact compare

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendTrace
