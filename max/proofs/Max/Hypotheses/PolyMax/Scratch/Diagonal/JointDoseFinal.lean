import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseThrough
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseReturns

/-! # Strong visible reverse ends fund actual shortened pairs

Count the actual shortened roots in reverse chambers. Except
for extremal starts and edges outside the chosen packing, each
must lie on a credited edge. A pair pays at most twice.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseFinal

open Electrostatics Challenge JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeleteMerge
open JointWeakDeleteSpine JointMixedStar JointMixedNetwork JointOrderStar
open JointCycleEnds JointCyclePairing JointCycleComponent JointCycleInventory
open JointBridgeEnd JointDoseInventory JointDoseLong Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {a m L : ℕ} {p : Fin (a+1) → Space} {q : Fin (a+1) → ℝ}
  {i j : Fin (a+1)} {r : Ready p q} {d : Directed q i j}
  {T : Finset Space} {F : Finset (Edge (a+1))}
  {M : Matching r d} {G : Finset (Plus p q i j)} {x z : Space}

abbrev finalList (p : Fin (a+1) → Space) (q : Fin (a+1) → ℝ) (i j : Fin (a+1)) :=
  JointWeakDeleteIndex.all (reduced p q i j).1 (reduced p q i j).2

def bright (p : Fin (a+1) → Space) (q : Fin (a+1) → ℝ) (i j : Fin (a+1)) (m : ℕ) :=
  strongRoots p (merge q i j) q m (finalList p q i j)

def quiet (p : Fin (a+1) → Space) (q : Fin (a+1) → ℝ) (i j : Fin (a+1)) (m : ℕ) :=
  (bright p q i j m).filter fun z => ¬ Long p (merge q i j) q z

theorem charge (r : Ready p q) (d : Directed q i j) :
    (∃ l, merge q i j l ≠ 0) ∧ (∃ l, (q-merge q i j) l ≠ 0) := by
  refine ⟨⟨j,fun e => d.ne (JointCycleEnds.lost r d e).symm⟩,⟨i,?_⟩⟩
  rw [Pi.sub_apply,JointWeakDeleteMerge.zero q d.ne,sub_zero]
  exact r.prepared.active i

theorem separates {b : Plus p q i j} (M : Matching r d)
    (hz : z ∈ quiet p q i j m) (join : ((1:ℝ),z) ∈ edge r d b) :
    ¬ initial b.val ∧ ¬ initial (M.partner b).val := by
  obtain ⟨mem,stay⟩ := mem_filter.mp hz
  have lastEq := (finish r d).mp (((after r d).zeros _).mp (mem_filter.mp mem).1)
  have no (e : Ends p q i j) (hit : (point r d e).val ∈ edge r d b) : ¬ initial e := by
    rcases e with u|v|w
    · intro _
      have eq : edge r d b = JointMixedLocus.component p q i j u.val :=
        connectedComponentIn_eq hit
      have path : Through p q i j u.val z :=
        ⟨((before r).zeros _).mp u.property,lastEq,eq ▸ join⟩
      exact stay (JointDoseThrough.both r d path).2
    · exact id
    exact id
  exact ⟨no _ (first r d b),no _ (last M b)⟩

def positions (M : Matching r d) (b : Plus p q i j) : Finset Space :=
  {(point r d b.val).val.2,(point r d (M.partner b).val).val.2}

theorem refund (M : Matching r d) (G : Finset (Plus p q i j)) (m : ℕ) :
    (quiet p q i j m).card ≤ 2*(credit M G).card + 2*(univ \ G).card := by
  let S := credit M G ∪ (univ \ G)
  have sub : quiet p q i j m ⊆ S.biUnion (positions M) := by
    intro z hz
    let u : finalRoots p q i j := ⟨z,(mem_filter.mp (mem_filter.mp hz).1).1⟩
    let e : Ends p q i j := .inr (.inl u)
    obtain ⟨b,hb⟩ := present r d e
    have inS : b ∈ S := by
      by_cases h : b ∈ G
      · exact mem_union_left _ (mem_filter.mpr ⟨h,separates M hz hb⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    refine mem_biUnion.mpr ⟨b,inS,?_⟩
    change (point r d e).val.2 ∈ positions M b
    rcases only M b hb with eq|eq <;> simp [positions,eq]
  have two (b : Plus p q i j) (_ : b ∈ S) : (positions M b).card ≤ 2 :=
    (card_insert_le ..).trans (by simp)
  have bound := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ two)
  exact bound.trans ((Nat.mul_le_mul_right 2 (card_union_le _ _)).trans_eq (by ring))

theorem price :
    ∃ K : ℕ, ∀ {a : ℕ} {p : Fin (a+1) → Space} {q : Fin (a+1) → ℝ} {i j : Fin (a+1)}
      {r : Ready p q} {d : Directed q i j} (M : Matching r d) (G : Finset (Plus p q i j))
      (m : ℕ), (bright p q i j m).card ≤
        2*(credit M G).card + 2*(univ \ G).card + K*(a+1)*(m+1)^3 := by
  obtain ⟨K,h⟩ := JointDoseLong.count
  refine ⟨K,?_⟩
  intro a p q i j r d M G m
  obtain ⟨live,act⟩ := charge r d
  have hi := h (p := p) live act m (finalList p q i j)
  have eq := card_filter_add_card_filter_not (s := bright p q i j m) (Long p (merge q i j) q)
  exact (eq.symm.trans (Nat.add_comm ..)).le.trans (Nat.add_le_add (refund M G m) hi)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseFinal
