import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterBand
import Mathlib.Data.Set.Card.Arithmetic

/-! # Global cost of local multiplicity at visible critical positions

The Cartesian cells are independent of the observations. Any cap on
the number of observations within one comparison radius of each of
them is multiplied by a fixed quadratic price in the number of sites,
times the spatial grid size and the number of radial bands.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterGrid

open Electrostatics Resolution Resolution.SplitScale Resolution.HeightMomentGrid
open RayGrid RayClusterScale RayClusterHessian RayClusterBand Set Metric

set_option autoImplicit false
noncomputable section

variable {n L m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {C : ℝ} {S : Set Space}

abbrev Cell (n L : ℕ) := Label n L × Cells L

def cost (n L : ℕ) := 4*n^2*(2*L+55)*2^(3*(L+29))

theorem card (n L : ℕ) : Fintype.card (Cell n L) = cost n L := by
  simp only [Cell,Label,RayLengths.Index,Cells,Grid,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,← pow_mul,cost]
  rw [Nat.mul_comm (L+6+23) 3]
  ring

def bucket (p : Fin n → Space) (q : Fin n → ℝ) (v : Cell n L) : Set Space :=
  {x | Shell p (p v.1.1) (reachAt p q v.1) x ∧
    box (p v.1.1) (reachAt p q v.1) v.2 x}

theorem short {v : Cell n L} (hx : x ∈ bucket p q v) :
    bucket p q v ⊆ closedBall x (reach p x L) := by
  intro y hy
  rw [mem_closedBall,dist_comm]
  exact close hx.1 hx.2 hy.2

theorem covered (cp : 0 < C) (cap : Cap C) (crit : Discriminant.critical p q x)
    (active : ∃ i, q i ≠ 0) (vis : Visible p q x L C) :
    ∃ v : Cell n L, x ∈ bucket p q v := by
  obtain ⟨u,h⟩ := cover cp cap crit active vis
  obtain ⟨w,hw⟩ := HeightMomentGrid.find L 6 h.1 h.2.1
  exact ⟨(u,w),h,hw⟩

theorem total {ι : Type} [Fintype ι] (V : ι → Set Space)
    (sub : S ⊆ ⋃ v, V v) (cap : ∀ v, (V v).encard ≤ m) :
    S.encard ≤ (Fintype.card ι * m : ℕ) := by
  apply (encard_mono sub).trans
  apply (encard_iUnion_le_of_fintype V).trans
  apply (Finset.sum_le_sum (fun v _ => cap v)).trans_eq
  simp

theorem count (cp : 0 < C) (cap : Cap C) (active : ∃ i, q i ≠ 0)
    (crit : ∀ x ∈ S, Discriminant.critical p q x) (vis : ∀ x ∈ S, Visible p q x L C)
    (localCap : ∀ x ∈ S, (S ∩ closedBall x (reach p x L)).encard ≤ m) :
    S.encard ≤ (cost n L * m : ℕ) := by
  let V (v : Cell n L) := S ∩ bucket p q v
  have sub : S ⊆ ⋃ v, V v := by
    intro x hx
    obtain ⟨v,hit⟩ := covered cp cap (crit x hx) active (vis x hx)
    exact mem_iUnion.mpr ⟨v,hx,hit⟩
  have cap' (v : Cell n L) : (V v).encard ≤ m := by
    rcases (V v).eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    exact (encard_mono (inter_subset_inter_right S (short hx.2))).trans (localCap x hx.1)
  rw [← card]
  exact total V sub cap'

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterGrid
