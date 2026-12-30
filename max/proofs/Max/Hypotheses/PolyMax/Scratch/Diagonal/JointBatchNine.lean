import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchBalanced

/-! # Nine possible pivots suffice without vetoing any of them for price

There is at least one affordable pivot among any nine. The other
eight and every individually invisible donor can stay in the pool.
For a pool omitting only the two anchors the total label loss is four,
including the receiver and the reserved pivot.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchNine

open Electrostatics Conditioned SignSpread.EventModel JointWeakDeleteGeneric
open JointWeakDeleteMerge (merge)
open JointWeakDeleteTips JointMixedStar JointOrderScale
open JointMixedRegularTest JointDosePower
open JointDoseSign (signed orient)
open JointBatchResponse JointBatchMerge JointBatchPay
open JointBatchProbe JointBatchSign Finset
open JointMixedSliceMap
open JointMixedNetwork JointOrderStar JointOrderReuse JointMixedMate JointWeakDeleteSpine
open JointDoseOutside JointDoseScreen
open JointDoseForce (demand capacity)
open JointBatchRoster
open JointBatchChoose JointBatchAnchor JointBatchSample
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a : ↥(senders j)}

def pivots (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (k : Axis)
    (m : ℕ) (x : Space) (V : Finset ↥(senders j)) :=
  V.filter (Pivotal p q j k (m+n+2) x V)

def rest (j i u : Fin n) :=
  (univ : Finset ↥(senders j)).filter fun l => l.val ≠ i ∧ l.val ≠ u

omit [NeZero n] in
theorem most (j i u : Fin n) : n ≤ (rest j i u).card+3 := by
  have h : (univ : Finset (Fin n)) ⊆
      ((rest j i u).map (Function.Embedding.subtype (· ∈ senders j))) ∪ {j,i,u} := by
    intro l _
    by_cases mem : l ∈ ({j,i,u} : Finset (Fin n))
    · exact mem_union_right _ mem
    simp only [mem_insert,mem_singleton,not_or] at mem
    let a : ↥(senders j) := ⟨l,mem_erase.mpr ⟨mem.1,mem_univ _⟩⟩
    exact mem_union_left _ (mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,mem.2⟩,rfl⟩)
  have le := (card_le_card h).trans (card_union_le ..)
  rw [card_univ,Fintype.card_fin,card_map] at le
  have three : ({j,i,u} : Finset (Fin n)).card ≤ 3 := by
    exact (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two ..))
  exact le.trans (Nat.add_le_add_left three _)

omit [NeZero n] in
theorem affordable {α : Type*} {S R : Finset α} {c : α → ℝ} (inc : R ⊆ S)
    (nine : 9 ≤ R.card) (nn : ∀ a ∈ S, 0 ≤ c a) (low : ∑ a ∈ S, c a ≤ 2) :
    ∃ a ∈ R, c a ≤ 6/25 := by
  by_contra! no
  have h := JointBatchBalanced.trim nn low
  have none : R ⊆ S \ (S.filter fun l => c l ≤ 6/25) :=
    fun a ha => mem_sdiff.mpr ⟨inc ha,fun e => (no a ha).not_ge (mem_filter.mp e).2⟩
  have le := card_le_card none
  rw [card_sdiff_of_subset (filter_subset ..)] at le
  omega

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Probe p q j T F m i x y k w ∅)
    (g : Probe p q j T F m u x z k v ∅)
    (opp : minor p q (merge q i j) k x * minor p q (merge q u j) k x < 0)

include r big sub good h g opp

theorem frequent (large : 9*(H+1)+24 ≤ n) (many : n ≤ V.card+H)
    (low : ∑ l ∈ V, JointBatchRoster.cost p q i u j k x w v l ≤ 2)
    (nine : 9 ≤ (pivots p q j k m x V).card) :
    Frequent p q j (m+n+2) (H+1) x := by
  obtain ⟨a,ha,small⟩ := affordable (filter_subset _ _) nine
    (fun _ _ => JointBatchRoster.positive ..) low
  obtain ⟨mem,piv⟩ := mem_filter.mp ha
  exact JointBatchBalanced.toggle r big sub good h g opp large (by omega) low mem small piv

theorem all (large : 60 ≤ n)
    (sc : exposure p q i j k x w.2 ≤ capacity p q i j k w.2)
    (sd : exposure p q u j k x v.2 ≤ capacity p q u j k v.2)
    (nine : 9 ≤ (pivots p q j k m x (rest j i u)).card) :
    Frequent p q j (m+n+2) 4 x :=
  frequent r big sub good h g opp large (most j i u)
    (combined r big sub good h g (fun _ h => (mem_filter.mp h).2.1)
      (fun _ h => (mem_filter.mp h).2.2) sc sd) nine

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchNine
