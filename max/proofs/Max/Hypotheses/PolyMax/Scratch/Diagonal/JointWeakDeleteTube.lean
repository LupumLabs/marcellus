import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteNest

/-! # Components detected by the moving field

The strict boundary test holds on every component whose closure
avoids the poles. Every remaining old root lies in one component,
because only the disappearing source can meet such a closure.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTube

open Electrostatics Set
open JointWeakDeleteMerge JointWeakDeleteEnds JointWeakDeleteAdjust JointWeakDeleteTips
open JointWeakDeleteRegion JointWeakDeleteChord JointWeakDeleteNest JointWeakDeleteBarrier

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x y : Space} {a u : ℝ}

def tube (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (a : ℝ) :=
  connectedComponentIn (sweep p q (adjust q i j a) a)

theorem sub (fit : Fits p q i j u a) (x : Space) :
    tube p q i j a x ⊆ connectedComponentIn (sweep p q (merge q i j) u) x :=
  connectedComponentIn_mono x fit.subChord

theorem keeps (fit : Fits p q i j u a) (root : Equilibrium p q x) :
    x ∈ tube p q i j a x := mem_connectedComponentIn (enters fit root)

theorem edge (fit : Fits p q i j u a) (clear : Away p (tube p q i j a x)) :
    Strict p q p (adjust q i j a) (tube p q i j a x) := by
  intro y hy
  have out : y ∉ sweep p q (adjust q i j a) a := by
    intro hit
    have op : IsOpen (tube p q i j a y) := (open_sweep _ _ _ _).connectedComponentIn
    obtain ⟨z,hz,old⟩ := mem_closure_iff.mp hy.1 _ op (mem_connectedComponentIn hit)
    have eq : tube p q i j a x = tube p q i j a y :=
      (connectedComponentIn_eq old).trans (connectedComponentIn_eq hz).symm
    exact hy.2 (by rw [eq,op.interior_eq]; exact mem_connectedComponentIn hit)
  have off := clear _ (frontier_subset_closure hy)
  have lo : (1+a) * ‖field p (adjust q i j a) y - field p q y‖ ≤
      ‖field p q y‖ + ‖field p (adjust q i j a) y‖ :=
    le_of_not_gt fun e => out ⟨off,sub_neg.mpr e⟩
  have pos := norm_pos_iff.mpr (show field p q y ≠ 0 from
    fun e => out (enters fit ⟨off,e⟩))
  have live := add_pos_of_pos_of_nonneg pos (norm_nonneg (field p (adjust q i j a) y))
  by_contra! high
  exact (lt_mul_of_one_lt_left live (lt_add_of_pos_right 1 fit.pos)).not_ge
    ((mul_le_mul_of_nonneg_left high (by linarith [fit.pos])).trans lo)

theorem valid (fit : Fits p q i j u a) (mass : (∑ k, q k) ≠ 0)
    (clear : Away p (tube p q i j a x)) :
    Barrier p q p (adjust q i j a) (tube p q i j a x) :=
  ⟨(open_sweep _ _ _ _).connectedComponentIn,
    (compact p mass (net q i j) u).of_isClosed_subset isClosed_closure
      (closure_mono ((sub fit x).trans (connectedComponentIn_subset _ _))),
    clear,clear,edge fit clear⟩

theorem pole (hp : Function.Injective p) (active : ∀ k, q k ≠ 0) (dir : Directed q i j)
    (fit : Fits p q i j u a) (bad : ¬ Away p (tube p q i j a x)) :
    p i ∈ closure (tube p q i j a x) := by
  unfold Away at bad
  push Not at bad
  obtain ⟨_,hit,k,rfl⟩ := bad
  by_cases e : k = i
  · subst k; exact hit
  exact (outside hp (tip_unique dir active fit.pos fit.small e)
    (closure_mono ((connectedComponentIn_subset _ _).trans (subzone _ _ _ _)) hit)).elim

theorem same (hp : Function.Injective p) (active : ∀ k, q k ≠ 0) (dir : Directed q i j)
    (fit : Fits p q i j u a) (bad : ¬ Away p (tube p q i j a x))
    (other : ¬ Away p (tube p q i j a y)) :
    tube p q i j a x = tube p q i j a y :=
  JointWeakDeletePuncture.same (vanishing hp (active i) (vanish q dir.ne a) fit.pos)
    (fun h => h.1 i rfl) (pole hp active dir fit bad) (pole hp active dir fit other)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTube
