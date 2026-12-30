import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseReceipt
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseResidual

/-! # Remove actual donor incidences paid at either end

Keep each original edge on its original two starts, checking the
same screen budget at both ends. The resulting count can be
subtracted before either of the two reuse charges is assessed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseUncovered

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedStar JointMixedSliceMap
open JointMixedMate JointMixedLocus JointMixedNetwork JointOrderScale JointOrderStar
open JointOrderReuse JointDoseAverage JointDoseDouble JointDoseInventory JointBridgeSection
open JointDoseOutside JointDoseScreen Finset
open JointOrderCapacity (linked)
open JointDoseSides
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m H R h L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {x y z : Space} {k : Axis} {T : Finset Space} {w : Point}
  {F : Finset (Edge n)} {S V : Finset ↥(senders j)} {b : Bool}

def left (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m H : ℕ) (x y : Space) :=
  ((users p q j T F x y) ∩ paid p q j T F m H x).card

def rest (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m H : ℕ) (x y : Space) :=
  users p q j T F x y \ (paid p q j T F m H x ∪ paid p q j T F m H y)

theorem mem : l ∈ rest p q j T F m H x y ↔ l ∈ users p q j T F x y ∧
    l ∉ paid p q j T F m H x ∧ l ∉ paid p q j T F m H y := by
  simp only [rest,mem_sdiff,mem_union,not_or]

theorem reverse (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T) :
    rest p q j T F m H x y = rest p q j T F m H y x := by
  rw [rest,rest,JointOrderReuse.reverse r big sub,union_comm]

theorem missed (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (hl : l ∈ rest p q j T F m (H+1) x y)
    (h : Probe p q j T F m i x y k w V) (ok : Screen p q i j k x w.2 H) :
    ¬ Visible p q (merge q l j) k m x :=
  fun vl => (mem.mp hl).2.1 (JointDoseReceipt.user r big sub good h (mem.mp hl).1 vl ok)

theorem charge (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (m H : ℕ) (x y : Space) : (users p q j T F x y).card ≤
    (rest p q j T F m H x y).card + (left p q j T F m H x y + left p q j T F m H y x) := by
  let U := users p q j T F x y
  let A := paid p q j T F m H x
  let B := paid p q j T F m H y
  have le : U.card ≤ (U \ (A ∪ B)).card + ((U ∩ A).card + (U ∩ B).card) := by
    have h := card_sdiff_add_card_inter U (A ∪ B)
    rw [inter_union_distrib_left] at h
    exact h.ge.trans (Nat.add_le_add_left (card_union_le ..) _)
  rw [left,left,JointOrderReuse.reverse (x := y) (y := x) r big sub]
  exact le

theorem row (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (H : ℕ) (x : Space) :
    ∑ y ∈ T, left p q j T F m H x y ≤ 6*H := by
  let A := paid p q j T F m H x
  have inc : A ⊆ donors T x F := by
    intro i hi
    obtain ⟨_,_,mem⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp mem).1
  have map : Set.MapsTo (fun i => mate p q i j x) ↑A ↑T :=
    fun _ h => (used r big sub (inc h)).2.1
  apply le_trans _ (JointDoseSides.cost r big sub good H x)
  change _ ≤ A.card
  rw [card_eq_sum_card_fiberwise map]
  apply sum_le_sum
  intro y _
  exact card_le_card fun _ h => mem_filter.mpr
    ⟨(mem_inter.mp h).2,(mem_filter.mp (mem_inter.mp h).1).2⟩

theorem total (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (H : ℕ) :
    ∑ x ∈ T, ∑ y ∈ T, (left p q j T F m H x y + left p q j T F m H y x) ≤
      12*H*T.card := by
  have fee : ∑ x ∈ T, ∑ y ∈ T, left p q j T F m H x y ≤ T.card*(6*H) :=
    (sum_le_sum fun x _ => row r big sub good H x).trans_eq
      (by rw [sum_const,smul_eq_mul])
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => left p q j T F m H y x)]
  exact (Nat.add_le_add fee fee).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseUncovered
