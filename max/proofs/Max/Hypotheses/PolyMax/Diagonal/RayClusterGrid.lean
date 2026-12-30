import Max.Hypotheses.PolyMax.Diagonal.RayClusterBand
import Mathlib.Data.Set.Card.Arithmetic

/-! # Cell count and local diameter on the source bands

The Cartesian cells are independent of the observations. Any cap on
the number of observations within one comparison radius of each of
them is multiplied by a fixed quadratic price in the number of sites,
times the spatial grid size and the number of radial bands.
-/

namespace Max.Hypotheses.PolyMax.Diagonal.RayClusterGrid

open Electrostatics Resolution Resolution.SplitScale Resolution.HeightMomentGrid
open RayGrid RayClusterBand Set Metric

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

end
end Max.Hypotheses.PolyMax.Diagonal.RayClusterGrid
