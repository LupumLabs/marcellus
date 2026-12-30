import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoShell

/-! # A two-label core at an actual no-signal incidence

The nearest physical site must be inside the selected two.
The forces of all the other labels may still balance them.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoRemote

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointWeakDeleteGeneric JointMixedStar JointMixedNetwork JointMixedMate
open JointMixedColumns JointMixedGroup JointMixedGroupPrice JointOrderStar
open JointOrderReuse JointDoseUncovered JointDoseNet JointBatchNet JointBatchRemainder
open JointMixedRegularTest (tol)
open JointThreeExclude JointTwoCore JointTwoCount Finset
open JointSignalFocus (slopeAbs)
open JointSignalSelect (fee)
open JointSignalRank (leading)
open JointSignalGap (Far)
open JointSignalSource (share)
open JointTwoShell
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R h H A b W : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {j i : Fin n} {T U V X : Finset Space} {F : Finset (Edge n)}
  {x y : Space} {k : Axis} {l : Fin n} {ι : Fin 2 ↪ Fin n}

def Remote (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (m b : ℕ) :=
  2*tol m*slope p q x ≤ slopeAbs p q x ∧
  ¬ JointSignalHub.NearNeutral p q j x ∧ Shell p q j x b

theorem pair (r : Ready p q) (big : Hub q j) (rich : Rich p q j T 0 A R F)
    (active : i ∈ donors T x F)
    (status : JointBatchReason.test p q j (2*n^17) x i k = .noSignal)
    (shape : Remote p q j x m b) (room : Allow p q x b W) :
    Pair p q x m W := by
  have root := (JointOrderSides.quiet r big rich active).1
  have sp := slope_pos ⟨j,r.prepared.active j⟩ root.1
  obtain ⟨high,net,ι,site⟩ := shape
  have gt := above sp room
  obtain ⟨u,_,af⟩ := (JointSignalGap.necessary r big rich active status).resolve_left gt.not_ge
  have far := af.resolve_left net
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have tp := JointMixedRegularTest.pos (W+1)
  refine ⟨root,sp,high,ι,pairCharge ι q,fun _ hi => if_neg hi,?_,?_⟩
  · exact (JointTwoCount.slope_le (by positivity : 0 ≤ tol (W+1)*slope p q x/n)
      (fun l hl => small root.1 sp far (site l hl).1 (site l hl).2 room)).trans_eq
        (by field_simp)
  obtain ⟨l,_,eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun t => dist x (p t)
  have d : gap p x = dist x (p l) := eq
  have mem : l ∈ Set.range ι := by
    by_contra no
    have le := JointTwoShell.radius sp far (site l no).1
    rw [← d] at le
    exact gt.not_ge (le_of_mul_le_mul_right le (gap_pos root.1))
  obtain ⟨t,rfl⟩ := mem
  exact ⟨t,d.symm.le.trans (le_mul_of_one_le_left (gap_pos root.1).le
    (one_le_pow₀ (by norm_num)))⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoRemote
