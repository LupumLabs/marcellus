import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSides
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSender

/-! # One successful probe pays the entire corresponding direction

The anchor itself is included exactly once. No lower bound on
the size of the agreeing roster or on the number of real anchors
elsewhere at this start is needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseReceipt

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedStar JointMixedSliceMap
open JointMixedMate JointMixedLocus JointMixedNetwork JointOrderScale JointOrderStar
open JointOrderReuse JointDoseAverage JointDoseDouble JointDoseInventory JointBridgeSection
open JointDoseOutside JointDoseScreen Finset
open JointDoseSides
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m H R h L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {x y z : Space} {k : Axis} {T : Finset Space} {w : Point}
  {F : Finset (Edge n)} {S V : Finset ↥(senders j)} {b : Bool}

theorem lift {A B : ℕ} (h : Two p q j T F m S x A) (le : A ≤ B) :
    Two p q j T F m S x B := by
  obtain ⟨V,a,W,b,H,N,c,d,low⟩ := h
  exact ⟨V,a,W,b,H,N,c,d,low.trans le⟩

omit [NeZero n] in
theorem aligned {a c : ℝ} (ha : side b a) (hc : side b c) : 0 < a*c := by
  cases b
  · exact mul_pos_of_neg_of_neg ha hc
  exact mul_pos ha hc

theorem price (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Probe p q j T F m i x y k w V)
    (sign : side b (minor p q (merge q i j) k x)) (ok : Screen p q i j k x w.2 H) :
    Two p q j T F m (roster p q j m x (k,b)) x (H+1) := by
  let S := roster p q j m x (k,b)
  have dir := JointOrderSides.direction big sub (mem_filter.mp h.anchor).1
  let a : ↥(senders j) := ⟨i,mem_erase.mpr ⟨dir.ne,mem_univ _⟩⟩
  have ha : a ∈ S := mem_filter.mpr ⟨mem_univ _,h.vis,sign⟩
  have probe : Probe p q j T F m i x y k w (S.erase a) := by
    refine ⟨h.anchor,h.vis,h.point,h.later,?_⟩
    intro l hl
    obtain ⟨vl,sl⟩ := (mem_filter.mp (mem_erase.mp hl).2).2
    exact ⟨h.vis,vl,aligned sign sl⟩
  have skip : ∀ l ∈ S.erase a, l.val ≠ i :=
    fun _ hl e => (mem_erase.mp hl).1 (Subtype.ext e)
  have fee := JointDoseScreen.price r big sub good probe skip (Or.inl rfl)
    (erase_subset a S) ok
  apply lift (JointDoseDouble.single fee)
  rw [card_sdiff_of_subset (erase_subset a S),card_erase_of_mem ha]
  omega

theorem member (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Probe p q j T F m i x y k w V)
    (hl : l ∈ donors T x F) (agree : Agree p q i l j x k m) (ok : Screen p q i j k x w.2 H) :
    l ∈ JointDoseSides.paid p q j T F m (H+1) x := by
  have dir := JointOrderSides.direction big sub hl
  have mem : l ∈ senders j := mem_erase.mpr ⟨dir.ne,mem_univ _⟩
  obtain ⟨b,si,sl⟩ : ∃ b, side b (minor p q (merge q i j) k x) ∧
      side b (minor p q (merge q l j) k x) := by
    rcases mul_pos_iff.mp agree.2.2 with pos|neg
    · exact ⟨true,pos⟩
    exact ⟨false,neg⟩
  refine mem_biUnion.mpr ⟨(k,b),mem_univ _,mem_filter.mpr ⟨hl,⟨mem,?_⟩,
    price r big sub good h si ok⟩⟩
  exact mem_filter.mpr ⟨mem_univ _,agree.2.1,sl⟩

theorem user (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Probe p q j T F m i x y k w V)
    (hl : l ∈ users p q j T F x y) (vl : Visible p q (merge q l j) k m x)
    (ok : Screen p q i j k x w.2 H) : l ∈ JointDoseSides.paid p q j T F m (H+1) x :=
  member r big sub good h (mem_filter.mp hl).1
    (JointDoseSender.clear r big sub good h.anchor hl k h.vis vl).1 ok

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseReceipt
