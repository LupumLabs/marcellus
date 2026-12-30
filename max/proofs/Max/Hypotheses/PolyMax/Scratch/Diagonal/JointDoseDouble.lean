import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseScreened

/-! # Use the two actual directions at a start on one pool

A start can be priced from two separate anchors and probes.
Overlaps are harmless. A missing direction may be left empty,
with its uncovered senders charged at their actual count.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseDouble

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedStar JointMixedSliceMap
open JointMixedMate JointMixedLocus JointMixedLinear JointOrderSpread JointOrderScale
open JointOrderStar JointBridgeSection JointDoseSecant JointDoseForce
open JointDoseSign JointDoseBalance Finset
open JointMixedNetwork JointOrderReuse JointDoseColumn JointDoseAverage
open JointDoseOutside JointDoseInventory JointDoseMargin
open JointDoseScreen
open JointDoseSlab JointDoseSelect Challenge
open JointDoseScreened
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m H L N : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {x y z : Space} {k : Axis} {T : Finset Space} {w : Point}
  {F : Finset (Edge n)} {S V W : Finset ↥(senders j)}

def Two (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (F : Finset (Edge n)) (m : ℕ) (S : Finset ↥(senders j)) (x : Space) (c : ℕ) :=
  ∃ V ⊆ S, ∃ W ⊆ S, ∃ H N, Price p q j T F m V x H ∧ Price p q j T F m W x N ∧
    (S \ (V ∪ W)).card + H + N ≤ c

theorem single {c : ℕ} (h : Price p q j T F m S x c) : Two p q j T F m S x c :=
  ⟨S,Subset.rfl,∅,empty_subset _,c,0,h,Or.inl le_rfl,by simp⟩

theorem both (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (a : V ⊆ S) (b : W ⊆ S)
    (first : Covers p q j T F m V H x) (second : Covers p q j T F m W N x) :
    Two p q j T F m S x ((S \ (V ∪ W)).card + H + N) :=
  ⟨V,a,W,b,H,N,pointwise r big sub good first,pointwise r big sub good second,le_rfl⟩

theorem cost {c : ℕ} (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (test : Two p q j T F m S x c) :
    (unpaid p q j T F m S x).card ≤ c := by
  obtain ⟨V,_,W,_,H,N,a,b,cap⟩ := test
  let U (A : Finset ↥(senders j)) := unpaid p q j T F m A x
  have inc : U S ⊆ S \ (V ∪ W) ∪ U V ∪ U W := by
    intro l hl
    obtain ⟨mem,miss⟩ := mem_filter.mp hl
    by_cases yes : l ∈ V ∪ W
    · rcases mem_union.mp yes with v|w
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨v,miss⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨w,miss⟩)
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem,yes⟩))
  refine (card_le_card inc).trans ((card_union_le ..).trans ?_)
  exact le_trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left
    (local_price r big sub good a) _)) (local_price r big sub good b)) cap

theorem select (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (ne : S.Nonempty)
    (b : ↥(senders j) → ℕ) (c : Space → ℕ) (test : ∀ x ∈ T, Two p q j T F m S x (c x))
    (budget : n*(∑ x ∈ T, c x) ≤ S.card*N + n*(2*∑ l ∈ S, b l)) :
    ∃ l ∈ S, n*(T.card - (saved p q j T F m l.val).card - 2*b l) ≤ N :=
  select_by_count ne b c (fun x hx => cost r big sub good (test x hx)) budget

theorem budget {Z : Finset Space} (fund : ∀ x ∈ T, x ∉ Z → Two p q j T F m S x L) :
    ∃ c : Space → ℕ, (∀ x ∈ T, Two p q j T F m S x (c x)) ∧
      ∑ x ∈ T, c x = (T \ Z).card*L + (T ∩ Z).card*S.card := by
  refine ⟨fun x => if x ∈ Z then S.card else L,fun x hx => ?_,?_⟩
  · dsimp
    split
    · exact single (Or.inl le_rfl)
    exact fund x hx ‹_›
  have dj : Disjoint (T \ Z) (T ∩ Z) := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  conv_lhs => rw [← sdiff_union_inter T Z,sum_union dj]
  congr 1
  · exact (sum_congr rfl fun x hx => if_neg (mem_sdiff.mp hx).2).trans (by simp)
  exact (sum_congr rfl fun x hx => if_pos (mem_inter.mp hx).2).trans (by simp)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseDouble
