import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirWindow
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRegion

/-! # The actual shortened array and protected original balls

The shortened array uses original labels at their exact positions
and only increases or decreases charges by positive factors. Its
total field agrees everywhere with the array of scaled columns.
Every qualifying original ball gives one degree comparison at this
same shortened array before any regular perturbation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirShort

open Electrostatics Resolution.SplitScale RayPruneReservoirMoments RayPruneReservoirCone
open RayPruneReservoirWindow JointWeakDeleteRegion Finset Metric

set_option autoImplicit false
noncomputable section

variable {n N L : ℕ} {w q : Fin n → ℝ} {p : Fin n → Space} {c x : Space} {η : ℝ}

def take {α : Type} (w : Fin n → ℝ) (p : Fin n → α) (j : Fin (live w).card) :=
  p ((live w).equivFin.symm j).val

def charges (w q : Fin n → ℝ) := take w fun i => w i * q i

theorem total {E : Type} [AddCommMonoid E] (f : Fin n → E) (absent : ∀ i ∉ live w, f i = 0) :
    ∑ j, take w f j = ∑ i, f i := by
  calc
    _ = ∑ i : live w, f i.val := Equiv.sum_comp (live w).equivFin.symm fun i => f i.val
    _ = ∑ i ∈ live w, f i := sum_attach _ _
    _ = _ := sum_subset (subset_univ _) fun i _ => absent i

theorem zero (nn : ∀ i, 0 ≤ w i) {i} (no : i ∉ live w) : w i = 0 := by
  exact le_antisymm (not_lt.mp fun pos => no (mem_filter.mpr ⟨mem_univ _,pos⟩)) (nn i)

theorem factor (w q : Fin n → ℝ) (j : Fin (live w).card) :
    ∃ t > 0, charges w q j = t * take w q j :=
  ⟨_,(mem_filter.mp ((live w).equivFin.symm j).property).2,rfl⟩

theorem phys (nn : ∀ i, 0 ≤ w i) (p : Fin n → Space) (q : Fin n → ℝ) :
    field (take w p) (charges w q) = field p (fun i => w i * q i) := by
  funext y
  exact total (w := w) (fun i => weight p (fun j => w j * q j) y i • (y-p i))
    fun i no => by simp [weight,zero nn no]

variable [NeZero n]

theorem region (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (nn : ∀ i, 0 ≤ w i) (same : Same p q (fun i => w i * q i) c (2*N+2))
    (a : Fits p q c x N L η) :
    Region p q (take w p) (charges w q) (ball x (reach p x L)) := by
  have clear : Away p (ball x (reach p x L)) := by
    intro y hy
    have close := mem_closedBall.mp (closure_ball_subset_closedBall hy)
    rw [dist_comm] at close
    exact off_near root.1 (by linarith only [close,reach_pos root.1 L] :
      dist x y ≤ 2 * reach p x L)
  refine ⟨isOpen_ball,(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall,clear,fun _ hy _ => clear _ hy _,?_⟩
  intro y hy
  have close := mem_closedBall.mp (closure_ball_subset_closedBall hy.1)
  have far := mt mem_ball.mpr (show y ∉ ball x (reach p x L) by
    simpa only [isOpen_ball.interior_eq] using hy.2)
  rw [phys nn]
  exact wall active root a same ((dist_comm x y).trans (le_antisymm close (not_lt.mp far)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirShort
