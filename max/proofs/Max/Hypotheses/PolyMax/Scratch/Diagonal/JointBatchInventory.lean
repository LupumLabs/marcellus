import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchLimit

/-! # The rim fee is paid once for the selected terminal array

Take an arbitrary set H of starts with strict claims. The rim
uses T, even when H is much smaller. Different starts can use
different anchor donors and different axes and probes.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchInventory

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric
open JointWeakDeleteTips JointWeakDeleteMerge JointWeakDeleteSpine JointMixedMate
open JointMixedSliceMap JointMixedStar JointMixedRegularTest JointOrderPhysical JointOrderCoord
open JointOrderScale JointOrderSign JointOrderStar JointOrderRim JointOrderCurve
open JointBridgeDeparture JointMixedLocus
open JointBatchSection JointBatchThrough
open JointBatchProbe JointBatchSign Filter Topology
open JointBatchLimit JointMixedLinear JointOrderSpread JointDosePower
open Finset JointWeakDeleteIndex
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {T H : Finset Space} {x y z : Space} {k : Axis} {h : ℝ → Point} {w : Point}

abbrev Keys (j : Fin n) := ↥(senders j) × Axis × Bool

def test (p : Fin n → Space) (q Q : Fin n → ℝ) (j : Fin n) (m : ℕ)
    (T : Finset Space) (u : Keys j) :=
  rim p q (merge q u.1.val j) Q u.2.1 m T u.2.2

def lost (p : Fin n → Space) (q Q : Fin n → ℝ) (j : Fin n) (m : ℕ)
    (T : Finset Space) := univ.biUnion (test p q Q j m T)

theorem cost :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {j : Fin n},
      Ready p q → Hub q j → (∃ l, (Q-q) l ≠ 0) → ∀ (T : Finset Space) (m : ℕ),
      (lost p q Q j m T).card ≤ K*n^2*(m+1)^3 := by
  obtain ⟨K,h⟩ := JointOrderRim.cost
  refine ⟨6*K,?_⟩
  intro n _ p q Q j r big act T m
  have live' (i : ↥(senders j)) := live r
    (show Directed q i.val j from ⟨(mem_erase.mp i.property).1,big i.val⟩)
  have cap (u : Keys j) (_ : u ∈ univ) : (test p q Q j m T u).card ≤ K*n*(m+1)^3 :=
    h ⟨j,r.prepared.active j⟩ (live' _) act _ _ _ _
  refine (card_biUnion_le_card_mul univ _ _ cap).trans ?_
  rw [card_univ]
  simp only [Keys,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Axis,
    Fintype.card_fin,JointMixedStar.count]
  calc
    _ ≤ n * (3*2) * (K*n*(m+1)^3) := by gcongr; omega
    _ = _ := by ring

theorem covers (r : Ready p q) (act : ∃ l, (Q-q) l ≠ 0)
    (reg : Regular p Q) (hx : x ∈ hits p q Q j m T) (good : x ∉ lost p q Q j m T) :
    ∃ z, Reach p q Q x z := by
  obtain ⟨tx,i,di,y,pair,k,vi,sig,w,hw,probe⟩ := mem_filter.mp hx
  have hi : i ∈ senders j := mem_erase.mpr ⟨di.ne,mem_univ _⟩
  have out : ∀ s, x ∉ rim p q (merge q i j) Q k m T s :=
    fun s h => good (mem_biUnion.mpr ⟨(⟨i,hi⟩,k,s),mem_univ _,h⟩)
  have same := agrees r act (ends r di pair).1.1 vi sig
  obtain ⟨z,_,_,g,_⟩ := protect r di act reg pair tx out same hw probe
  exact ⟨z,g⟩

theorem price :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {j : Fin n}
      {T H : Finset Space} {m : ℕ}, Ready p q → Hub q j → (∃ l, (Q-q) l ≠ 0) →
      Regular p Q → H ⊆ hits p q Q j m T →
      ∃ U : Finset Space, U ⊆ H ∧ H.card ≤ U.card + K*n^2*(m+1)^3 ∧
        ∃ f : U → Space, Function.Injective f ∧ (∀ x, Nondegenerate p Q (f x)) ∧
          ∀ x z, Reach p q Q x.val z ↔ z = f x := by
  obtain ⟨K,fee⟩ := cost
  refine ⟨K,?_⟩
  intro n _ p q Q j T H m r big act reg inc
  refine ⟨H \ lost p q Q j m T,sdiff_subset,card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left (fee r big act T m) _),JointBatchThrough.inventory r ?_⟩
  exact fun _ hx => covers r act reg (inc (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchInventory
