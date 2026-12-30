import Max.Hypotheses.PolyMax.Diagonal.JointTailTrace
import Max.Hypotheses.PolyMax.Diagonal.RayRows
import Max.Hypotheses.PolyMax.Resolution.BranchPopulation

/-! # The complete unpaid path stays in the strict small-field component

An empty transport plan is legal at every observation. Its comparison
places the full closure in one physical component of the original
array. The sample supplies regular starts. The critical endpoint
needs no regularity or conditioning estimate.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.JointTailComponent

open Electrostatics Level RaySurface RayAngle RayTrace RayIntegral RayAtlas
open Resolution Resolution.SplitScale JointWeakFloor JointTailSlice
open JointTailNamed JointTailTrace JointTailChart
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m r d : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {a : Plane} {X : Set Space} {x y : Space} {j : Fin m} {τ : ℝ}

def cell (p : Fin n → Space) (q : Fin n → ℝ) (r : ℕ) (x : Space) :=
  connectedComponentIn (smallField p q (Component.tau r)) x

theorem small (tr : Trace p q τ d a X) (sq : a ∈ RayBudget.square) (h : Floor p q τ)
    (hd : 2^r+25 ≤ d) : X ⊆ smallField p q (Component.tau r) := by
  intro x hx
  have gp := gap_pos (tr.off x hx)
  obtain ⟨eq,cost⟩ := RayShiftMixedCost.zero p q x
  have hd1 : 1 ≤ d := (show 1 ≤ 2^r+25 by exact Nat.le_add_left_of_le (by decide)).trans hd
  have low := JointTailChart.heights tr h hd1 eq hx hx (by rw [dist_self]; positivity)
  rw [RayShiftMixedTravel.signal,cost,lt_div_iff₀ (by positivity)] at low
  have cmp := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd) (tr.head _ hx)
  rw [pow_add] at cmp
  refine ⟨tr.off x hx,?_⟩
  rw [tr.line x hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (tr.head x hx),
    Component.tau,Conditioned.scale_eq,← div_eq_inv_mul,lt_div_iff₀ (by positivity)]
  change _ < gap p x * Conditioned.slope p q x
  have max := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (RayRows.narrow sq) (tr.head x hx))
    (show 0 ≤ (2:ℝ)^(2^r : ℕ) by positivity)
  linarith only [max,cmp,low]

omit [NeZero n] in
private theorem start (s : Sample p q 0 z) (j : Fin m) (y : Space) :
    ((0:unitInterval),z j) ∈ route p q (z j) (field p q y) := by
  apply mem_connectedComponentIn
  change Regular p q (RayTube.path (field p q y) 0) (z j)
  simpa [RayTube.path] using s.reg j

theorem same (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (hd : 2^r+25 ≤ d) (s : Sample p q 0 z)
    (mem : y ∈ core s τ d) (arr : arrives s j y) :
    path p q (z j) (field p q y) ⊆ cell p q r (z j) := by
  obtain ⟨M,valid⟩ := JointWeakUse.menu p q d
  have miss := JointTailMass.skip s (marks s τ d) mem arr
  have ok := JointWeakUse.protect hp hq h.pos valid mem.1.2.1 miss
  have tr := JointTailTrace.connected hp hq (RayReached.sub s mem.1.1).2 rfl ok
  exact tr.connected.subset_connectedComponentIn ⟨_,subset_closure (start s j y),rfl⟩
    (small tr mem.1.2.1 h hd)

theorem terminal (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (hd : 2^r+25 ≤ d) (s : Sample p q 0 z)
    (mem : y ∈ core s τ d) (arr : arrives s j y) :
    cell p q r (z j) = cell p q r y :=
  connectedComponentIn_eq (same hp hq h hd s mem arr ⟨(1,y),arr,rfl⟩)

end
end Max.Hypotheses.PolyMax.Diagonal.JointTailComponent
