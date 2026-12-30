import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteUnbroken

/-! # The full inventory through the earliest singular time

At the singular time all roots apart from the single fold point
belong to unbroken old trajectories. Immediately afterwards every
root does. Thus the two original starts are the entire debit. This
statement makes no assumption on births later in the transfer.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCrossing

open Electrostatics Challenge SignSpread Set Filter Topology
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSafe
open JointWeakDeleteGeneric JointWeakDeleteArrival JointWeakDeleteFoldTrace
open JointWeakDeleteEarliest JointWeakDeleteStops JointWeakDeleteIndex
open JointWeakDeleteUnbroken
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {r : Ready p q} {d : Directed q i j} {t : unitInterval} {y : Space}

theorem at_turn (f : Earliest r d t y) (full : DeleteStart.Full p q) (z : Space) :
    Equilibrium p (w q (merge q i j) t) z ↔ z = y ∨ ∃ x, At p q i j t x z := by
  have e := ((mem r d).mp f.1).1
  constructor
  · intro h
    by_cases reg : Nondegenerate p (w q (merge q i j) t) z
    · exact .inr (JointWeakDeleteContinuation.old f full reg)
    exact .inl (single r d ⟨e.1,h,reg⟩ e)
  rintro (rfl|⟨x,_,a⟩)
  · exact e.2.1
  exact (regular a).1

theorem after (f : Earliest r d t y) (full : DeleteStart.Full p q) :
    ∀ᶠ s in 𝓝[>] t, ∀ z, Equilibrium p (w q (merge q i j) s) z →
      ∃ x, At p q i j s x z := by
  obtain ⟨e,x,hit⟩ := (mem r d).mp f.1
  obtain ⟨R,pos,mode⟩ := Filter.nonempty_of_mem
    (inter_mem (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0) (count r d e hit))
  have outside : ∀ᶠ s in 𝓝 t, ∀ z, Equilibrium p (w q (merge q i j) s) z →
      z ∈ Metric.ball y R ∨ ∃ x, At p q i j s x z := by
    apply JointWeakDeleteCompact.transfer r d e.1.2 (P := fun a =>
      a.2 ∈ Metric.ball y R ∨ ∃ x, At p q i j a.1 x a.2)
    intro z hz
    rcases (at_turn f full z).mp hz with rfl|⟨x,on⟩
    · filter_upwards [continuousAt_snd.eventually (Metric.ball_mem_nhds z pos)]
        with a near _
      exact .inl near
    exact (JointWeakDeleteContinuation.nearby on).mono fun _ test root => .inr ⟨x,test root⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds outside,mem_nhdsWithin_of_mem_nhds mode,
    self_mem_nhdsWithin] with s pay form high z root
  refine (pay z root).resolve_left fun ball => ?_
  have empty : (localRoots p q i j y R s).encard = 0 := by
    have lt : t < s := high
    simpa [lt,lt.not_gt] using form
  have here : z ∈ localRoots p q i j y R s := ⟨ball,root⟩
  rw [encard_eq_zero.mp empty] at here
  exact here

theorem stock (f : Earliest r d t y) (full : DeleteStart.Full p q) :
    (list p q i j t).card + 2 = maxCount n := by
  obtain ⟨x,z,ne,pair,_⟩ := JointWeakDeleteEarliest.pair f full
  have sub : JointWeakDeleteInventory.incoming p q i j (t,y) ⊆ all p q :=
    Finset.filter_subset _ _
  have cnt := Finset.card_sdiff_add_card_eq_card sub
  rw [← JointWeakDeleteUnbroken.first f,pair,Finset.card_pair ne] at cnt
  exact cnt.trans ((ncard_eq_toFinset_card _ (isolated_equilibria_finite p q).1).symm.trans full)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCrossing
