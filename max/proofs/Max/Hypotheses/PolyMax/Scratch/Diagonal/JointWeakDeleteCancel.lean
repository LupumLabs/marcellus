import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRim
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteAlong

/-! # Two initial roots lost at the same first fold have opposite signs

The turning test gives an empty later slice in the isolating ball.
The local degree between this empty slice and the two previous
roots is zero. Transport through their regular components identifies
the two orientations back on the original array.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCancel

open Electrostatics Set Filter Topology Index
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeletePairs
open JointWeakDeleteGeneric JointWeakDeleteArrival JointWeakDeleteMultiplicity
open JointWeakDeleteRegion JointWeakDeleteBarrier JointWeakDeleteApproach

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n} {x y z : Space}
  {t : unitInterval} {U : Set Space}

theorem cancel (b : Barrier p q p Q U) (cap : {x ∈ U | Equilibrium p q x}.encard ≤ 2)
    (empty : ∀ y ∈ U, ¬ Equilibrium p Q y) (hx : x ∈ U) (hz : z ∈ U)
    (ne : x ≠ z) (a : Nondegenerate p q x) (c : Nondegenerate p q z) :
    orientation (jac p q x) + orientation (jac p q z) = 0 := by
  classical
  have sub : ({x,z} : Set Space) ⊆ {y ∈ U | Equilibrium p q y} := by
    rintro _ (rfl|rfl)
    · exact ⟨hx,a.1⟩
    · exact ⟨hz,c.1⟩
  have eq := (finite_singleton z).insert x |>.eq_of_subset_of_encard_le sub
    (by rw [encard_pair ne]; exact cap)
  have old (y : Space) : y ∈ ({x,z} : Finset Space) ↔ y ∈ U ∧ field p q y = 0 := by
    rw [show y ∈ ({x,z} : Finset Space) ↔ y ∈ ({x,z} : Set Space) by simp,eq]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,b.before y (subset_closure h.1),h.2⟩⟩
  have new (y : Space) : y ∈ (∅ : Finset Space) ↔ y ∈ U ∧ field p Q y = 0 := by
    simp only [Finset.notMem_empty,false_iff]
    exact fun h => empty y h.1 ⟨b.after y (subset_closure h.1),h.2⟩
  have regular (y) (hy : y ∈ ({x,z} : Finset Space)) : Nondegenerate p q y := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact a
    exact c
  simpa [signed,jac,ne] using degree b old new regular (by simp)

theorem local_pair (r : Ready p q) (d : Directed q i j) (e : Event p q i j t y) :
    ∃ U ∈ 𝓝 y, ∀ᶠ s in 𝓝[<] t, ∀ x ∈ U, ∀ z ∈ U, x ≠ z →
      Nondegenerate p (w q (merge q i j) s) x → Nondegenerate p (w q (merge q i j) s) z →
      orientation (jac p (w q (merge q i j) s) x) +
        orientation (jac p (w q (merge q i j) s) z) = 0 := by
  obtain ⟨V,hv,S,hs,turn⟩ := JointWeakDeleteTurn.window r d e
  obtain ⟨W,hw,bound⟩ := fiber r d e
  obtain ⟨U,hu,sub,T,ht,wall⟩ := JointWeakDeleteRim.window r d e (inter_mem hv hw)
  haveI : NeBot (𝓝[>] t) := nhdsGT_neBot_of_exists_gt ⟨1,e.1.2⟩
  obtain ⟨l,⟨ls,lt⟩,high⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hs ht))
      (self_mem_nhdsWithin : Ioi t ∈ 𝓝[>] t))
  refine ⟨U,hu,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (inter_mem hs ht),bound,self_mem_nhdsWithin]
    with s inside cap low x hx z hz ne a b
  apply cancel (wall s inside.2 l lt) _ _ hx hz ne a b
  · refine le_trans (encard_mono ?_) cap
    exact fun _ h => ⟨(sub h.1).2,h.2⟩
  · intro u hu eq
    exact ne (turn _ inside.1 _ ls low high x (sub hx).1 z (sub hz).1 u (sub hu).1 a.1 b.1 eq)

theorem opposite (r : Ready p q) (d : Directed q i j) (e : Event p q i j t y)
    (ne : x ≠ z) (a : Hits p q i j t y x) (b : Hits p q i j t y z) :
    orientation (jac p q x) + orientation (jac p q z) = 0 := by
  obtain ⟨h,left⟩ := a
  obtain ⟨g,right⟩ := b
  obtain ⟨U,hu,local_sign⟩ := local_pair r d e
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,e.1.1⟩
  obtain ⟨s,⟨⟨u,hu,lu⟩,⟨v,hv,rv⟩⟩,sign⟩ :=
    (((before r d left hu).and (before r d right hu)).and local_sign).exists
  have apart : u ≠ v :=
    fun eq => ne (JointWeakDeleteFirst.separate lu (g := g) (by rw [eq]; exact rv))
  rw [JointWeakDeleteAlong.same lu,JointWeakDeleteAlong.same rv]
  exact sign u hu v hv apart (regular lu) (regular rv)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCancel
