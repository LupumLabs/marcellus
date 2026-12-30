import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusMass
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusFamily

/-! # Strictly over a quarter of the named starts in unpaid area

The sample has M = 2m named starts. Every one of them avoids the
regular exposure test throughout the angular window, at a single
positive whole-array floor. Every critical position reached on the
window is severe. Thus even after taking measurable envelopes the
unpaid area restricted to the window is at least (1−γ) M/2.
With γ ≤ 1/4 this is at least 3M/8, strictly larger than M/4.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusCore

open BranchCircleInverse BranchPairsData BranchPairsRayBasin BranchPairsRayWeakRoom
open BranchPairsRayFocusRealize BranchPairsRayFocusRoutes BranchPairsRayFocusMass
open BranchPairsRayWeakWide BranchPairsRayWeakFloor BranchPairsRayWeakOutside
open BranchPairsRayWeakStrip Diagonal RaySurface RayIntegral JointWeakFloor
open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {m d e : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {i : Fin (N m)}
  {s τ R h δ γ B : ℝ}

theorem layout_ok (test : Replay (Safe e s d) a B R h δ) :
    Replay (layout e s) a B R h δ :=
  ⟨test.1,fun y hy => (test.2 y hy).1⟩

theorem severe (test : Replay (Safe e s d) a B R h δ) (b : Routes a z i B R h δ γ)
    (y : Space) (hy : y ∈ RayReached.ends b.basin.sample) (view : bearing a.1 a.2 y ∈ window γ) :
    y ∈ RaySlopeResidual.severe a.1 a.2 (2^d) (RayReached.ends b.basin.sample) := by
  obtain ⟨j,hit⟩ := ((RayReached.iff b.basin.sample).mp hy).2
  have inside := (b.lift j _ hy.1.2 view _ _ hit).1.1
  exact ⟨hy,view.1,(test.2 y inside).2.1.unsigned⟩

theorem clean (sp : 0 < s) (test : Replay (Safe e s d) a (bill (N m) s d) R h δ)
    (b : Routes a z i (bill (N m) s d) R h δ γ)
    (floor : Floor a.1 a.2 τ) (j : Fin (2*m)) :
    JointWeakEntry.exposed a.1 a.2 τ d (z j) ∩ window γ = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro v ⟨mem,view⟩
  have le := banded sp (layout_ok test) floor (stay b) j mem
  exact view.2.not_ge le.2.2

theorem lower (sp : 0 < s) (test : Replay (Safe e s d) a (bill (N m) s d) R h δ)
    (b : Routes a z i (bill (N m) s d) R h δ γ)
    (floor : Floor a.1 a.2 τ) (gp : 0 < γ) :
    (m:ℝ≥0∞) * ENNReal.ofReal (1-γ) ≤
      RayApart.charge a.1 a.2 (portion b.basin.sample τ d (window γ)) := by
  rw [← BranchPairsRayFocusArc.area gp]
  exact charge b.basin.sample (BranchPairsRayFocusArc.measurable γ)
    (fun _ h => h.1) (clean sp test b floor) (severe test b) (fun _ h => many b h)

theorem compare {A : ℝ≥0∞} (gs : γ ≤ 1/4)
    (high : (m:ℝ≥0∞) * ENNReal.ofReal (1-γ) ≤ A) :
    3 * ((2*m : ℕ) : ℝ≥0∞) ≤ 8 * A := by
  have v : (3:ℝ≥0∞) ≤ 4 * ENNReal.ofReal (1-γ) := by
    rw [← ENNReal.ofReal_ofNat (n := 4),← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_ofNat (n := 3)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    _ = 2 * (m:ℝ≥0∞) * 3 := by push_cast; ring
    _ ≤ 2 * (m:ℝ≥0∞) * (4 * ENNReal.ofReal (1-γ)) := mul_le_mul_right v _
    _ = 8 * ((m:ℝ≥0∞) * ENNReal.ofReal (1-γ)) := by ring
    _ ≤ _ := mul_le_mul_right high _

theorem strict {M : ℕ} {A : ℝ≥0∞} (mp : 0 < M) (high : 3 * (M:ℝ≥0∞) ≤ 8 * A) :
    (M:ℝ≥0∞) < 4 * A := by
  by_contra! le
  have h : 3 * (M:ℝ≥0∞) ≤ 2 * (M:ℝ≥0∞) :=
    high.trans ((show 8 * A = 2 * (4 * A) by ring).le.trans (mul_le_mul_right le _))
  have bad : 3*M ≤ 2*M := by exact_mod_cast h
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusCore
