import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakFlows

/-! # Exact unpaid terminal sets for the two prices

Count distinct singular positions reached from the same starts over
the open half-square strip. Every such position fails every model at
the large tolerance. The smaller common floor pays the entire set.
The count is on actual terminal points, without multiplicity for
several starts approaching one terminal.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakLast

open Electrostatics BranchPairsData BranchCircleInverse BranchPairsRayWeakRoom
open BranchPairsRayWeakStrip BranchPairsRayBasin BranchPairsRayRoute BranchPairsRayArea
open BranchPairsRayWeakFloor BranchPairsRayWeakUpper BranchPairsRayWeakFlows
open PolyMax.Diagonal RayTrace RayAngle RayIntegral RaySurface RayPartition
open PolyMax.Diagonal JointWeak JointWeakFloor JointWeakUse RayShiftPivot
open MeasureTheory Set
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {m e d : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {x : Space}
  {s R h δ τ ε B : ℝ} {M : Menu (N m)}

def last (b : Basin a z B R h δ) :=
  RayReached.ends b.sample ∩ bearing a.1 a.2 ⁻¹' strip

def unpaid (b : Basin a z B R h δ) (τ : ℝ) (d : ℕ) (M : Menu (N m)) :=
  {y ∈ last b | ¬ ∃ k, Checked a.1 a.2 τ d M k y}

def mass (a : Data (N m)) (S : Set Space) :=
  ∫⁻ v in strip, number S (bearing a.1 a.2) v

theorem contact (b : Basin a z B R h δ) (hit : x ∈ last b) :
    ∃ j, ((1:unitInterval),x) ∈ closure (route a.1 a.2 (z j) (field a.1 a.2 x)) :=
  ((RayReached.iff b.sample).mp hit.1).2

theorem actual (b : Basin a z B R h δ) : last b ⊆ captured b := by
  intro y hit
  obtain ⟨j,tip⟩ := contact b hit
  exact ⟨hit.1,b.lift j _ hit.1.1.2 hit.2 _ _ tip⟩

theorem many (b : Basin a z B R h δ) {v : Plane} (inside : v ∈ strip) :
    (m : ℝ≥0∞) ≤ number (last b) (bearing a.1 a.2) v := by
  apply (count b inside).trans
  apply ENat.toENNReal_mono
  apply encard_mono
  rintro y ⟨hy,hv⟩
  exact ⟨⟨hy.1,show bearing a.1 a.2 y ∈ strip from (show bearing a.1 a.2 y = v from hv) ▸
    inside⟩,hv⟩

theorem charge (b : Basin a z B R h δ) : (m : ℝ≥0∞) / 2 ≤ mass a (last b) := by
  have le := setLIntegral_mono' (μ := volume) (s := strip)
    (f := fun _ => (m:ℝ≥0∞)) (g := number (last b) (bearing a.1 a.2))
    (measurableSet_Ioo.prod measurableSet_Ioo) (fun _ h => many b h)
  rw [setLIntegral_const,BranchPairsRayArea.mass] at le
  simpa [mass,div_eq_mul_inv] using le

theorem refuse (size : 250 ≤ 2^e * ε) (test : Replay (layout e s) a B R h δ)
    (b : Basin a z B R h δ) (d : ℕ) (M : Menu (N m)) : unpaid b ε d M = last b := by
  refine Subset.antisymm (fun _ h => h.1) ?_
  intro y hy
  refine ⟨hy,?_⟩
  rintro ⟨k,ok⟩
  have ready := ok.usable.1
  have cut := ok.usable.2
  have inside := (actual b hy).2.1
  have strict := BranchPairsRayWeakUpper.all (test.2 y inside).1 size ready.cone
    (RayShiftGrid.small k.2.1) k.2.2.1
  rw [max_eq ready] at cut
  exact strict.not_ge ((le_add_of_nonneg_right
    (mul_nonneg (pow_nonneg (by norm_num) d) hy.1.1.2.le)).trans cut)

theorem paid (sp : 0 < s) (test : Replay (layout e s) a (bill (N m) s d) R h δ)
    (b : Basin a z (bill (N m) s d) R h δ) (floor : Floor a.1 a.2 τ)
    (models : Valid a.1 a.2 d M) : unpaid b τ d M = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro y ⟨hy,miss⟩
  obtain ⟨j,tip⟩ := contact b hy
  have use := path sp test b floor models hy.2 j
  exact miss ((use _ hy.1.1.2 rfl 1 y).2 tip)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayWeakLast
