import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayBasin

/-! # One small-field component and no comparison-level crossing

At a prescribed tolerance the whole collision ball is already
strictly below threshold. This identifies a single connected
component containing all 2m+1 zeros, every tested regular route
from the chosen 2m, and every limiting contact. Equality is
excluded even if one compares to any individual distance.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayCell

open Electrostatics BranchCircleInverse BranchCircleCone BranchPairsData BranchPairsGeneric
open BranchPairsRayRoute BranchPairsRayBasin Diagonal RayAngle RayTrace Set Metric
open PolyMax.Resolution.SplitScale

set_option autoImplicit false
noncomputable section

variable {m : ℕ} {a : Data (N m)} {z : Fin (2*m) → Space} {B R h δ : ℝ}
  {x y c : Space} {v : unitInterval}

theorem relative (b : Basin a z B R h δ) (bp : 0 < B) (hy : y ∈ zone m h) :
    y ∈ smallField a.1 a.2 B⁻¹ := by
  have pass := b.low y hy
  refine ⟨pass.off,?_⟩
  rw [lt_inv_mul_iff₀ bp,Conditioned.scale_eq]
  exact pass.unsigned

theorem component (b : Basin a z B R h δ) (bp : 0 < B) (hx : x ∈ zone m h) :
    zone m h ⊆ connectedComponentIn (smallField a.1 a.2 B⁻¹) x :=
  (convex_closedBall (0:Space) ((2*(m:ℝ)+2)*h)).isPreconnected.subset_connectedComponentIn
    hx (fun _ hy => relative b bp hy)

theorem starts (packet : Packet a R h (1/2)) (hp : 0 < h) :
    roots a 0 R ⊆ zone m h := by
  rw [← packet.confined]
  intro x hx
  rw [zone,mem_closedBall,dist_comm]
  exact hx.1.trans (by linarith)

theorem same (b : Basin a z B R h δ) (packet : Packet a R h (1/2)) (hp : 0 < h)
    (bp : 0 < B) (hx : x ∈ roots a 0 R) :
    roots a 0 R ∪ tube a h δ ⊆ connectedComponentIn (smallField a.1 a.2 B⁻¹) x :=
  (union_subset (starts packet hp) (fun _ ht => ht.1)).trans
    (component b bp (starts packet hp hx))

theorem missed (b : Basin a z B R h δ) (bp : 0 < B) (j : Fin (2*m)) (cp : 0 < c 0)
    (hd : angle c ∈ strip) (hit : (v,y) ∈ closure (route a.1 a.2 (z j) c)) (i : Fin (N m)) :
    field a.1 a.2 y 0 < 1/B * dist y (a.1 i) * Conditioned.slope a.1 a.2 y := by
  have small := (relative b bp (b.lift j c cp hd v y hit).1).2
  have bound : field a.1 a.2 y 0 ≤ ‖field a.1 a.2 y‖ :=
    (Real.le_norm_self _).trans (PiLp.norm_apply_le _ _)
  rw [Conditioned.scale_eq] at small
  rw [one_div,mul_assoc]
  apply (bound.trans_lt small).trans_le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_right (nearest _ _ i)
    (Finset.sum_nonneg (fun _ _ => by positivity))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayCell
