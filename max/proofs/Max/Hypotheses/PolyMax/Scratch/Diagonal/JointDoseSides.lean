import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseDouble

/-! # Charge actual users of a screened direction, even with sparse visibility

Each of the six rosters is defined by a coordinate and a sign.
It can be small and can depend on the start. Through ends are
incompatible with every actual return from that start.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSides

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedStar JointMixedSliceMap
open JointMixedMate JointMixedLocus JointMixedNetwork JointOrderScale JointOrderStar
open JointOrderReuse JointDoseAverage JointDoseDouble JointDoseInventory JointBridgeSection
open JointDoseOutside JointDoseScreen Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m H R h L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {x y z : Space} {k : Axis} {T : Finset Space} {w : Point}
  {F : Finset (Edge n)} {S V : Finset ↥(senders j)} {b : Bool}

abbrev Key := Axis × Bool

def side (b : Bool) (c : ℝ) := if b then 0 < c else c < 0

def roster (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n)
    (m : ℕ) (x : Space) (u : Key) :=
  (univ : Finset ↥(senders j)).filter fun l =>
    Visible p q (merge q l.val j) u.1 m x ∧ side u.2 (minor p q (merge q l.val j) u.1 x)

def part (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m H : ℕ) (x : Space) (u : Key) :=
  (donors T x F).filter fun i =>
    (∃ hi : i ∈ senders j, (⟨i,hi⟩ : ↥(senders j)) ∈ roster p q j m x u) ∧
    Two p q j T F m (roster p q j m x u) x H

def paid (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m H : ℕ) (x : Space) :=
  univ.biUnion (part p q j T F m H x)

theorem missing (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (hi : i ∈ donors T x F) :
    x ∉ saved p q j T F m i := by
  intro hx
  obtain ⟨_,g,_⟩ := reach r big sub good hx
  exact g.not_paired r (JointOrderSides.direction big sub hi) _ (used r big sub hi).1

theorem one (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (H : ℕ) (x : Space) (u : Key) :
    (part p q j T F m H x u).card ≤ H := by
  let S := roster p q j m x u
  by_cases ok : Two p q j T F m S x H
  · have inc : part p q j T F m H x u ⊆
        (unpaid p q j T F m S x).image Subtype.val := by
      intro i hi
      obtain ⟨active,⟨mem,dir⟩,_⟩ := mem_filter.mp hi
      exact mem_image.mpr ⟨⟨i,mem⟩,mem_filter.mpr ⟨dir,missing r big sub good active⟩,rfl⟩
    exact (card_le_card inc).trans (card_image_le.trans (JointDoseDouble.cost r big sub good ok))
  rw [eq_empty_of_forall_notMem (s := part p q j T F m H x u) fun _ hi =>
    ok (mem_filter.mp hi).2.2,card_empty]
  exact Nat.zero_le _

theorem cost (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (H : ℕ) (x : Space) :
    (paid p q j T F m H x).card ≤ 6*H :=
  (card_biUnion_le_card_mul univ _ H (fun u _ => one r big sub good H x u)).trans_eq
    (by simp [Key,Axis])

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSides
