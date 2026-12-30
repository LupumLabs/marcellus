import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePuncture

/-! # The components controlled by one actual merge

All original roots lie in the same open test set. Every component
avoiding the poles admits signed transfer to the shortened array.
The remaining components are at most two, and at most one when
the two chosen strengths have different absolute values.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDefect

open Electrostatics Set
open JointWeakDeleteEnds JointWeakDeleteRegion JointWeakDeletePair
open JointWeakDeleteMerge JointWeakDeleteTips

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j a : Fin n} {x y : Space}

def tube (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :=
  zone p q (merge q i j) (factor q i j)

def patch (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :=
  connectedComponentIn (tube p q i j)

def joined (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x y : Space) :=
  y ∈ patch p q i j x ∨ |q i| = |q j| ∧
    ((p i ∈ closure (patch p q i j x) ∧ p j ∈ closure (patch p q i j y)) ∨
     (p j ∈ closure (patch p q i j x) ∧ p i ∈ closure (patch p q i j y)))

theorem sub (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :
    patch p q i j x ⊆ tube p q i j := connectedComponentIn_subset _ _

theorem self (hp : Function.Injective p) (ne : i ≠ j) (hi : q i ≠ 0)
    (h : Equilibrium p q x) : x ∈ patch p q i j x :=
  mem_connectedComponentIn (root hp ne hi h)

theorem excluded (h : y ∈ frontier (patch p q i j x)) : y ∉ tube p q i j := by
  intro hy
  have op : IsOpen (patch p q i j y) := (opened _ _ _ _).connectedComponentIn
  obtain ⟨z,hz,hit⟩ := mem_closure_iff.mp h.1 (patch p q i j y)
    op (mem_connectedComponentIn hy)
  have eq : patch p q i j x = patch p q i j y :=
    (connectedComponentIn_eq hit).trans (connectedComponentIn_eq hz).symm
  exact h.2 (by rw [eq,op.interior_eq]; exact mem_connectedComponentIn hy)

theorem eligible (hp : Function.Injective p) (ne : i ≠ j) (hi : q i ≠ 0)
    (mass : (∑ a, q a) ≠ 0) (clear : Away p (patch p q i j x)) :
    Region p q p (merge q i j) (patch p q i j x) := by
  refine ⟨(opened _ _ _ _).connectedComponentIn,
    (bounded p mass (net q i j) _).of_isClosed_subset isClosed_closure
      (closure_mono (sub p q i j x)),clear,clear,?_⟩
  intro z hz
  have off := clear z (frontier_subset_closure hz)
  have lo : factor q i j * ‖field p (merge q i j) z - field p q z‖ ≤ ‖field p q z‖ :=
    le_of_not_gt fun bad => excluded hz ⟨off,sub_neg.mpr bad⟩
  exact (lt_mul_of_one_lt_left (norm_pos_iff.mpr (live hp ne hi off))
    (bounds hi j).1).trans_le lo

theorem touch (hp : Function.Injective p) (active : ∀ a, q a ≠ 0) (dir : Directed q i j)
    (hit : p a ∈ closure (patch p q i j x)) :
    (a = i ∨ a = j ∧ |q i| = |q j|) ∧ tip q (merge q i j) (factor q i j) a < 0 :=
  accessible hp active dir (closure_mono (sub p q i j x) hit)

theorem exceptional (hp : Function.Injective p) (active : ∀ a, q a ≠ 0)
    (dir : Directed q i j) (hy : Equilibrium p q y)
    (bad : ¬ Away p (patch p q i j x)) (other : ¬ Away p (patch p q i j y)) :
    joined p q i j x y := by
  unfold Away at bad other
  push Not at bad other
  obtain ⟨_,hx,a,rfl⟩ := bad
  obtain ⟨_,hz,b,rfl⟩ := other
  obtain ⟨pa,low⟩ := touch hp active dir hx
  by_cases same : a = b
  · subst b
    have eq : patch p q i j x = patch p q i j y :=
      JointWeakDeletePuncture.unique hp low hx hz
    exact Or.inl (eq.symm ▸ self hp dir.ne (active i) hy)
  right
  rcases pa with rfl | ⟨rfl,eq⟩ <;>
    rcases (touch hp active dir hz).1 with rfl | ⟨rfl,e⟩
  · exact (same rfl).elim
  · exact ⟨e,Or.inl ⟨hx,hz⟩⟩
  · exact ⟨eq,Or.inr ⟨hx,hz⟩⟩
  exact (same rfl).elim

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDefect
