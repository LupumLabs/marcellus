import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteInventory
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePolynomialStep

/-! # One exact merge retains all regularly continued starts

The witness identifies the destination of each retained old label.
All of its observations use the same shortened field. Any first
loss at the removed pole costs one observation, and every distinct
reached fold costs at most two. New roots need not be counted.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCarry

open Electrostatics Challenge SignSpread
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips
open JointWeakDeleteFirst JointWeakDeleteGeneric JointWeakDeleteStops
open JointWeakDeleteInventory JointWeakDeleteFamily JointWeakDeleteIndex
open JointWeakDeletePolynomialStep

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {p : Fin (m+1) → Space} {q : Fin (m+1) → ℝ} {i j : Fin (m+1)}

theorem retained (r : Ready p q) (d : Directed q i j) :
    let B := drop p (merge q i j) i
    ∃ f : through r d → Space, Function.Injective f ∧ ∀ a,
      Nondegenerate B.1 B.2 (f a) ∧
        ∃ h : Nondegenerate p q a.val, (1,f a) ∈ arc h (merge q i j) := by
  choose h f ok using fun a : through r d => (continued r d).mp a.property
  refine ⟨f,?_,?_⟩
  · intro a b eq
    exact Subtype.ext (separate (ok a) (g := h b) (by rw [eq]; exact ok b))
  intro a
  have reg : Nondegenerate p (w q (merge q i j) 1) (f a) :=
    JointWeakDeleteRoute.regular (ok a)
  rw [last] at reg
  exact ⟨JointWeakDeleteCount.remove (zero q d.ne) reg,h a,ok a⟩

theorem pay (r : Ready p q) (d : Directed q i j)
    (allow : (all p q).card ≤ (through r d).card + L) : Survives p q i j L := by
  have good := JointWeakDeleteActual.legal r.prepared.inj r.prepared.active r.net
    d.ne (r.active i j) (r.endpoint i j)
  obtain ⟨f,inj,ok⟩ := retained r d
  have enough : (all p q).card - L ≤ (through r d).card := by omega
  let g := (through r d).equivFin.symm
  let e := Fin.castLEEmb enough
  exact ⟨good,fun a => f (g (e a)),inj.comp (g.injective.comp e.injective),
    fun a => (ok _).1⟩

theorem bill (r : Ready p q) (d : Directed q i j)
    (cost : 2 * (events r d).card + 1 ≤ L) : Survives p q i j L :=
  pay r d (by have := price r d; omega)

theorem necessary (hn : 4 ≤ m+1) (r : Ready p q) (full : DeleteStart.Full p q)
    (d : Directed q i j) :
    5 ≤ (lost r d).card ∧ 2 ≤ (events r d).card ∧
      maxCount (m+1) ≤ maxCount m + 2 * (events r d).card + 1 := by
  have low : Paid (m+1) (lost r d).card := by
    refine ⟨p,q,i,j,r,full,d,pay r d ?_⟩
    exact Finset.card_le_card_sdiff_add_card
  have high : Paid (m+1) (2 * (events r d).card + 1) :=
    ⟨p,q,i,j,r,full,d,bill r d le_rfl⟩
  have many := JointWeakDeletePolynomialStep.necessary hn high
  have inc := step (by omega) high
  rw [Nat.succ_sub_one] at inc
  exact ⟨JointWeakDeletePolynomialStep.necessary hn low,by omega,by omega⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCarry
