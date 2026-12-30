import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentPhysical
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldZone

/-! # A grouped radial grid of the original cardinality

Replace the three old crossover lengths with the three dictated by
interior transfers, residual charges and the exterior. The level L+b
needs no extra radial resolution. Use the older grid with spare bands
so its entire arithmetic and the old area price remain unchanged.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentGrid

open Resolution Resolution.SplitScale Resolution.HeightMomentGrid RayGrid RayClusterBand
open RayClusterGrid RayMomentSignal RayMomentPhysical RaySignedPlan RayCrossover Metric Set

set_option autoImplicit false
noncomputable section

variable {n l L b : ℕ} [NeZero n] {p : Fin n → Space} {x y : Space}
  {q : Fin n → ℝ} {a : Plan n l} {C : ℝ}

def length (p : Fin n → Space) (q : Fin n → ℝ) (a : Plan n l)
    (u : Label n L) :=
  radius (L+27) (RayMomentLocate.slots p q a u.1 u.2.1) u.2.2

def tile (p : Fin n → Space) (q : Fin n → ℝ) (a : Plan n l) (v : Cell n L) : Set Space :=
  {x | Shell p (p v.1.1) (length p q a v.1) x ∧
    box (p v.1.1) (length p q a v.1) v.2 x}

theorem cover (hc : Budget C b) (h : eligible p q a L x) :
    ∃ v : Cell n (L+b+1), x ∈ tile p q a v := by
  obtain ⟨i,u,hi,ok⟩ := slots hc.cap hc.shift h
  have gp := gap_pos (critical h).1
  have pos := RayCrossover.nonneg gp.le (RayMomentLocate.slot_nn p q a i u)
  have up := ok.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : L+b ≤ L+b+1+27)) pos)
  obtain ⟨j,hj,le,lt⟩ := band gp up
  let z : Label n (L+b+1) := (i,u,j)
  have shell : Shell p (p i) (length p q a z) x := by
    refine ⟨hj,by rw [← hi]; exact lt,?_⟩
    exact le.trans (le_mul_of_one_le_left gp.le (by norm_num))
  obtain ⟨w,hw⟩ := HeightMomentGrid.find (L+b+1) 6 shell.1 shell.2.1
  exact ⟨(z,w),shell,hw⟩

theorem near {v : Cell n (L+1)} (off : ∀ i, x ≠ p i)
    (hx : x ∈ tile p q a v) (hy : y ∈ tile p q a v) :
    ball y (reach p y L / 4) ⊆ closedBall x (reach p x L) := by
  have le := close hx.1 hx.2 hy.2
  have half : dist x y ≤ reach p x L / 2 := by
    exact le.trans_eq (by rw [reach,reach,pow_succ,← mul_assoc,div_mul_eq_div_div])
  have rp := reach_pos off L
  have comp := gap_ratio off
    (show dist x y ≤ 2 * reach p x L by linarith) (centre off L)
  have low : reach p y L ≤ 2 * reach p x L := by
    rw [reach,reach,← mul_div_assoc]
    exact div_le_div_of_nonneg_right comp (by positivity)
  intro z hz
  rw [mem_closedBall]
  rw [mem_ball] at hz
  linarith only [hz,low,half,dist_triangle z y x,dist_comm y x]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentGrid
