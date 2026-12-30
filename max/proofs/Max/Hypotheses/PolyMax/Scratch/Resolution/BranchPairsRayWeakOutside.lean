import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakLast
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakRealize
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakBand

/-! # One band covers all exposure and every unpaid terminal

The initial, personal and union budgets are for the full open square.
No price for the number of labels or starts enters the union. The
remaining terminal area is bounded by the number of starts times
the width of this same band.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakOutside

open Electrostatics BranchPairsData BranchCircleInverse BranchPairsRayWeakRoom
open BranchPairsRayWeakStrip BranchPairsRayBasin BranchPairsRayRoute
open BranchPairsRayWeakFloor BranchPairsRayWeakFlows
open BranchPairsRayWeakWide BranchPairsRayWeakBand
open PolyMax.Diagonal RayTrace RayAngle RayIntegral RaySurface
open PolyMax.Diagonal JointWeak JointWeakFloor JointWeakUse JointWeakDebit
open MeasureTheory Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {m e d L : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {x : Space}
  {s R h δ τ ε B γ : ℝ} {M : Menu (N m)}

theorem banded (sp : 0 < s)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (floor : Floor a.1 a.2 τ) (stay : Stays a z h γ) (j : Fin (2*m)) :
    JointWeakEntry.exposed a.1 a.2 τ d (z j) ⊆ band γ := by
  rintro _ ⟨sq,c,cp,rfl,t,y,hit,loss⟩
  apply small sq
  intro view
  have hy := stay j c cp view t y (subset_closure hit)
  exact BranchPairsRayWeakFloor.clear sp test hy floor loss

theorem shared (sp : 0 < s)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (floor : Floor a.1 a.2 τ) (stay : Stays a z h γ) :
    volume (omitted a.1 a.2 τ d (rows z)) ≤ ENNReal.ofReal γ := by
  apply BranchPairsRayWeakBand.union
  intro y hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  exact banded sp test floor stay j

theorem personal (sp : 0 < s)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (floor : Floor a.1 a.2 τ) (stay : Stays a z h γ) (j : Fin (2*m)) :
    volume (JointWeakEntry.exposed a.1 a.2 τ d (z j)) ≤ ENNReal.ofReal γ :=
  (measure_mono (banded sp test floor stay j)).trans_eq (measure γ)

theorem total (sp : 0 < s)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (floor : Floor a.1 a.2 τ) (stay : Stays a z h γ) :
    ∑ j, volume (JointWeakEntry.exposed a.1 a.2 τ d (z j)) ≤
      ((2*m:ℕ):ℝ≥0∞) * ENNReal.ofReal γ := by
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => personal sp test floor stay j)

theorem retain (sp : 0 < s) (hp : 0 < h)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (b : Basin a z (bill (N m) s d) R h δ) (floor : Floor a.1 a.2 τ)
    (stay : Stays a z h γ) (pay : 2^L * ENNReal.ofReal γ ≤ 1) :
    keep a.1 a.2 τ d L (rows z) = rows z := by
  unfold keep starts
  rw [Finset.filter_filter]
  refine Finset.filter_true_of_mem ?_
  intro y hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  have loc := BranchPairsRayCell.starts test.1.1 hp (b.marked j)
  exact ⟨BranchPairsRayWeakFloor.clear sp test loc floor,
    (mul_le_mul_right (personal sp test floor stay j) _).trans pay⟩

theorem certified (sp : 0 < s)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (floor : Floor a.1 a.2 τ) (stay : Stays a z h γ) (models : Valid a.1 a.2 d M)
    {v : Plane} (inside : v ∈ window γ) (j : Fin (2*m)) :
    Protected a.1 a.2 τ d M v (z j) := by
  have out : v ∉ JointWeakEntry.exposed a.1 a.2 τ d (z j) :=
    fun hit => inside.2.not_ge (banded sp test floor stay j hit).2.2
  exact protect test.1.1.regular.1.inj test.1.1.regular.1.active floor.pos models inside.1 out

def remaining (b : Basin a z B R h δ) (τ : ℝ) (d : ℕ) (M : Menu (N m)) :=
  {y ∈ RayReached.ends b.sample | ¬ ∃ k, Checked a.1 a.2 τ d M k y}

theorem left (sp : 0 < s)
    (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (b : Basin a z (bill (N m) s d) R h δ) (floor : Floor a.1 a.2 τ)
    (stay : Stays a z h γ) (models : Valid a.1 a.2 d M) :
    charge a.1 a.2 (remaining b τ d M) ≤ ((2*m:ℕ):ℝ≥0∞) * ENNReal.ofReal γ := by
  apply upper test.1.1.regular.1.inj test.1.1.regular.1.active b.sample (fun _ h => h.1)
  rintro y ⟨endpt,miss⟩ inside
  obtain ⟨dom,j,hit⟩ := (RayReached.iff b.sample).mp endpt
  have use := certified sp test floor stay models inside j
  exact miss ((use _ dom.2 rfl 1 y).2 hit)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakOutside
