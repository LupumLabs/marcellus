import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscReached

/-! # Two regular entrances to a transverse chart

On a fixed positive ray the polar curve in this chart is a graph over
one real coordinate. Any incoming branch from distance at least 8ρ
that terminates within ρ meets the slice at either +2ρ or −2ρ before
its terminal time. The comparison uses a continuous cut on all of
space, so no global trapping or compactness of the branch is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGate

open Electrostatics Diagonal Diagonal.Level Diagonal.RayChart Diagonal.RayCount
open Diagonal.RayDirection Diagonal.RayEnd Diagonal.RayFinite
open BranchPairsRayOscFrame BranchPairsRayOscLift BranchPairsRayOscGraph
open BranchPairsRayOscCount
open BranchChartLine (radius)
open BranchComplexChart (box)
open Metric Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {s : Sample p q 0 z} {x y c : Space} {ρ R : ℝ}
  {t : unitInterval} {j : Fin m} {C : Frame p q x c L}

def gauge (C : Frame p q x c L) (w : Space) :=
  max |position C w| (dist w x / 4)

theorem continuous (C : Frame p q x c L) : Continuous (gauge C) := by
  unfold gauge position
  fun_prop

theorem small (C : Frame p q x c L) (y : Space) : gauge C y ≤ dist y x := by
  refine max_le ?_ (div_le_self dist_nonneg (by norm_num))
  simpa using lower C y

variable [NeZero n] (D : Lift C)

include D
theorem slice (line : OnLine p q x c y) (rp : 0 < ρ) (fit : ρ ≤ radius p x L)
    (eq : gauge C y = 2*ρ) :
    dist y x < box p x L ∧ |position C y| = 2*ρ := by
  have room' := (room rp fit).2
  have dist' : dist y x / 4 ≤ 2*ρ := (le_max_right _ _).trans_eq eq
  have near : dist y x < box p x L := by linarith
  have ht : ‖param C y‖ ≤ 2*ρ := by
    rw [param,Complex.norm_real,Real.norm_eq_abs]
    exact (le_max_left _ _).trans_eq eq
  have le := bound D (ht.trans (by linarith))
  rw [graph D line near] at le
  have ds : dist y x ≤ 7/4 * (2*(2*ρ)) := by
    rw [dist_eq_norm]
    exact (BranchPairsRayOscPlot.norm _).trans
      (mul_le_mul_of_nonneg_left (le.trans (by linarith)) (by norm_num))
  refine ⟨near,?_⟩
  unfold gauge at eq
  rcases le_total (dist y x / 4) |position C y| with h|h
  · rwa [max_eq_left h] at eq
  rw [max_eq_right h] at eq
  linarith

omit D [NeZero n] in
theorem cut {S : Set (unitInterval × Space)} {w : Space}
    (conn : IsPreconnected S) (lim : (t,y) ∈ closure S) (start : (0,w) ∈ S)
    (rp : 0 < ρ) (far : 8*ρ ≤ dist w x) (near : dist y x ≤ ρ) :
    ∃ u ∈ S, gauge C u.2 = 2*ρ := by
  let f : unitInterval × Space → ℝ := fun u => gauge C u.2
  have cont : Continuous f := (continuous C).comp continuous_snd
  have hy : f (t,y) < 2*ρ := by change gauge C y < _; linarith [small C y]
  obtain ⟨u,hu,low⟩ := ((mem_closure_iff_frequently.mp lim).and_eventually
    (cont.continuousAt.eventually (gt_mem_nhds hy))).exists
  have high : 2*ρ ≤ f (0,w) := by
    change 2*ρ ≤ max |position C w| (dist w x / 4)
    exact le_max_of_le_right (by linarith)
  exact conn.intermediate_value hu start cont.continuousOn ⟨le_of_lt low,high⟩

theorem enter (base : ∃ b : ℝ, field p q x = b • c)
    (rp : 0 < ρ) (fit : ρ ≤ radius p x L) (far : 8*ρ ≤ dist (z j) x)
    (start : hit c s j R t y) (near : dist y x ≤ ρ) :
    ∃ w ∈ connectedComponent (starts (path c R) (sample c R s) j),
      dist (point w) x < box p x L ∧ |position C (point w)| = 2*ρ := by
  let v := starts (path c R) (sample c R s) j
  have conn : IsPreconnected (arc v) :=
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have ini : (0,z j) ∈ arc v := ⟨v,mem_connectedComponent,rfl⟩
  obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := cut (C := C) conn start.2.2 ini rp far near
  obtain ⟨b,eq⟩ := base
  have line : OnLine p q x c (point u) := by
    refine ⟨(time u : ℝ) * R - b,?_⟩
    rw [(reg u).value,eq,path,sub_smul]
  exact ⟨u,hu,slice D line rp fit he⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGate
