import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusAlign
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusFrame

/-! # A common nearest site along every trapped ray

A single array, list of regular equilibria and source label work
simultaneously on a window of area 1−γ. The nearest-site inequality
is strict on the full regular routes and their closures. On each
bearing the first singular obstruction occurs at positive height
for each start. At least half as many distinct positions are reached.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusRoutes

open Electrostatics BranchCircleInverse BranchPairsData BranchPairsMoments BranchPairsGeneric
open BranchPairsRayBasin BranchPairsRayJet BranchPairsRayFocusGap BranchPairsChart
open BranchPairsRayFocusAlign BranchPairsRayFocusSelect BranchPairsRayWeakStrip
open BranchPairsRayWeakWide BranchPairsRayWeakCage BranchPairsRayStop
open Diagonal RayTrace RaySurface RayAngle RayTransverse RayIntegral RayPartition Set
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {u : Idx m → Space}
  {i : Fin (N m)} {h r R δ γ B D : ℝ} {k : Fin 2} {P : Joint (N m) → Prop}

structure Routes (a : Data (N m)) (z : Fin (2*m) → Space)
    (i : Fin (N m)) (B R h δ γ : ℝ) : Prop where
  basin : Basin a z B R h δ
  rank : ∀ y ∈ zone m h, ∀ d ∈ window γ, Transverse a.1 a.2 (dir d) y
  lift : ∀ j c, 0 < c 0 → angle c ∈ window γ → ∀ v y,
    (v,y) ∈ closure (route a.1 a.2 (z j) c) → y ∈ tube a h δ ∧ Closest a i y
  first : ∀ j, ∀ d ∈ window γ, Contact a (z j) d δ

theorem stay (b : Routes a z i B R h δ γ) : Stays a z h γ :=
  fun j c cp view v y hit => (b.lift j c cp view v y hit).1.1

theorem assemble {C : Model u L} (mp : 0 < m) (gp : 0 < γ) (gs : γ ≤ 1/2)
    (hp : 0 < h) (fit : h*(2*(m:ℝ)+1) < r)
    (test : Replay P a B R h D) (sh : Tight γ⁻¹ a h r δ) (small : δ < 1)
    (all : ∀ y ∈ zone m h, ∀ d ∈ window γ, Transverse a.1 a.2 (dir d) y)
    (one : One C k a h δ) (face : Facing C k) :
    ∃ z, Routes a z (mark m k) B R h δ γ := by
  obtain ⟨_,old⟩ := test.1.2
  obtain ⟨w,sample,inRegion⟩ := BranchPairsRayLabels.select mp hp fit test.1.1
  have g := test.1.1.regular.1
  have loc (j) (c : Space) (cp : 0 < c 0) (view : angle c ∈ window γ) (v y)
      (hit : (v,y) ∈ closure (route a.1 a.2 (w j) c)) :
      y ∈ tube a h δ ∧ Closest a (mark m k) y := by
    have inside := BranchPairsRayFocusArc.inside g.inj g.active gp sh
      (inRegion j).2 cp view hit
    refine ⟨inside,one y inside ?_⟩
    rw [evaluate,(JointWeakPath.values g.inj g.active hit).2,recover cp.ne',map_smul,
      map_smul,real_inner_smul_right,real_inner_smul_right]
    exact mul_nonneg (unitInterval.nonneg _) (mul_nonneg cp.le (face _ view.1.1.1.le))
  have first (j) (d) (hd : d ∈ window γ) : Contact a (w j) d δ :=
    BranchPairsRayFocusArc.contact g.inj g.active small (sample.reg j)
      (fun t y hit => (loc j (dir d) zero_lt_one (by simpa [angle,dir] using hd) t y hit).1)
  refine ⟨w,⟨sample,fun j => (inRegion j).1,small,old.low,old.rank,?_,?_⟩,all,loc,first⟩
  · exact fun j c cp view v y hit => (loc j c cp (subset gs view) v y hit).1
  exact fun j d hd => first j d (subset gs hd)

theorem many (b : Routes a z i B R h δ γ) {d : Plane} (view : d ∈ window γ) :
    (m : ℝ≥0∞) ≤ number (RayReached.ends b.basin.sample) (bearing a.1 a.2) d := by
  obtain ⟨S,le,all⟩ := BranchPairsRayPositions.many b.basin.sample b.basin.small
    (fun j => b.first j d view) (fun j t y hit => b.rank _
      (b.lift j (dir d) zero_lt_one (by simpa [angle,dir] using view) t y hit).1.1 d view)
  have sub : (S : Set Space) ⊆
      RayReached.ends b.basin.sample ∩ bearing a.1 a.2 ⁻¹' {d} :=
    fun y hy => ⟨(all y hy).1,(all y hy).2.1⟩
  exact (Nat.cast_le.mpr le).trans (by
    simpa [number] using ENat.toENNReal_mono (encard_mono sub))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusRoutes
