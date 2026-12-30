import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedThrough
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReplacement

/-! # Each member of an actual opposite pair must lose its own continuation

The two starting positions need only be connected in the augmented
moving zero set for the specified donor. They need not have the same
first stop. Each first stop is counted on its original label.
The number of disjoint pairs controls the true count difference.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPair

open Electrostatics Challenge SignSpread Graph Set Filter Topology
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointWeakDeleteGeneric JointWeakDeleteInventory JointWeakDeleteSafe
open JointWeakDeletePolynomialContact JointMixedReached JointWeakDeletePairs
open JointWeakDeleteContact JointMixedThrough JointWeakDeletePolynomialStep
open JointMixedStar JointWeakDeleteIndex
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {x y : Space} {K : Set (ℝ × Space)}

theorem stops (r : Ready p q) (d : Directed q i j) (root : Equilibrium p q x)
    (ne : x ≠ y) (sub : K ⊆ surface p q (merge q i j)) (con : IsConnected K)
    (left : ((0:ℝ),x) ∈ K) (right : ((0:ℝ),y) ∈ K) : stopsAt p q i j x := by
  by_contra miss
  have keep : x ∈ through r d := Finset.mem_sdiff.mpr
    ⟨(JointWeakDeletePartition.member r.prepared.initial).mpr root,mt (listed r d).mp miss⟩
  obtain ⟨h,z,endpt⟩ := (continued r d).mp keep
  exact ne (no_other (h := h) endpt sub con left right)

theorem both (r : Ready p q) (d : Directed q i j) (h : Link p q i j x y) :
    stopsAt p q i j x ∧ stopsAt p q i j y := by
  obtain ⟨rx,ry,px,ny,K,sub,_,con,l,rgt⟩ := h
  have ne : x ≠ y := fun eq => ny.not_ge (eq ▸ px.le)
  exact ⟨stops r d rx ne sub con l rgt,stops r d ry ne.symm sub con rgt l⟩

theorem price (hn : 2 ≤ n) (r : Ready p q) (f : DeleteStart.Full p q)
    (d : Directed q i j) : change n ≤ 2 * capacity p q i j + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    have receipt : Paid (m+1) (2 * capacity p q i j + 1) :=
      ⟨p,q,i,j,r,f,d,JointWeakDeletePolynomialContact.actual (by omega) r d le_rfl⟩
    exact Nat.sub_le_iff_le_add.mpr ((step hn receipt).trans_eq (Nat.add_comm ..))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPair
