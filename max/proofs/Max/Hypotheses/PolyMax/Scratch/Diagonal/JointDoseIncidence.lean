import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseDouble
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseWeak

/-! # Strong senders cost a whole unpaid incidence

Off a polynomial set of starts no such sender can be saved.
Even one more strong sender than the local price puts the start
in that set. No visibility test enters the block.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseIncidence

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
open JointBridgeEnd JointDoseLong JointDoseDouble
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m H L N : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {x y z : Space} {k : Axis} {T : Finset Space} {w : Point}
  {F : Finset (Edge n)} {S V W : Finset ↥(senders j)}

def block (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (L : ℕ)
    (S : Finset ↥(senders j)) (x : Space) :=
  S.filter fun l => JointDoseStrong.Strong p q (merge q l.val j) L x

def trips (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (L : ℕ)
    (T : Finset Space) (l : ↥(senders j)) :=
  travelers p q (merge q l.val j) L T

def exceptional (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (L : ℕ)
    (T : Finset Space) (S : Finset ↥(senders j)) :=
  S.biUnion (trips p q j L T)

theorem trip {l : ↥(senders j)}
    (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (deep : m+26 ≤ L)
    (hx : l ∈ block p q j L S x) (pay : x ∈ saved p q j T F m l.val) :
    x ∈ trips p q j L T l :=
  JointDoseWeak.incidence r big sub good deep pay (mem_filter.mp hx).2

theorem pointwise {c : ℕ} (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (deep : m+26 ≤ L) (test : Two p q j T F m S x c)
    (out : x ∉ exceptional p q j L T S) : (block p q j L S x).card ≤ c := by
  refine (card_le_card ?_).trans (JointDoseDouble.cost r big sub good test)
  intro l hl
  exact mem_filter.mpr ⟨(mem_filter.mp hl).1,fun pay => out
    (mem_biUnion.mpr ⟨l,(mem_filter.mp hl).1,trip r big sub good deep hl pay⟩)⟩

theorem bound :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n},
      Ready p q → Hub q j → ∀ (L : ℕ) (T : Finset Space) (S : Finset ↥(senders j)),
        (∑ l ∈ S, (trips p q j L T l).card) ≤ S.card*(K*n*(L+1)^3) := by
  obtain ⟨K,cap⟩ := JointDoseLong.count
  refine ⟨K,?_⟩
  intro n _ p q j r big L T S
  exact sum_le_card_nsmul _ _ _ fun l _ => cap ⟨j,r.prepared.active j⟩
    (JointOrderPhysical.live r (show Directed q l.val j from
      ⟨(mem_erase.mp l.property).1,big _⟩)) L T

theorem density (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (deep : m+26 ≤ L) {c : Space → ℕ}
    (test : ∀ x ∈ T, Two p q j T F m S x (c x)) :
    (∑ x ∈ T, (block p q j L S x).card) ≤
      (∑ x ∈ T, c x) + ∑ l ∈ S, (trips p q j L T l).card := by
  let incid (x : Space) := S.filter fun l => x ∈ trips p q j L T l
  have le (x) (hx : x ∈ T) :
      (block p q j L S x).card ≤ c x + (incid x).card := by
    have inc : block p q j L S x ⊆ unpaid p q j T F m S x ∪ incid x := by
      intro l hl
      have mem := (mem_filter.mp hl).1
      by_cases h : x ∈ saved p q j T F m l.val
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,trip r big sub good deep hl h⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem,h⟩)
    exact (card_le_card inc).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (JointDoseDouble.cost r big sub good (test x hx)) _))
  refine (sum_le_sum le).trans ?_
  rw [sum_add_distrib]
  apply Nat.add_le_add_left
  simp_rw [incid,card_filter]
  rw [sum_comm]
  exact sum_le_sum fun l _ => by
    rw [← card_filter]
    exact card_le_card fun x hx => (mem_filter.mp hx).2

theorem sparse (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (deep : m+26 ≤ L) :
    (T.filter fun x => ∃ c, Two p q j T F m S x c ∧ c < (block p q j L S x).card).card ≤
      ∑ l ∈ S, (trips p q j L T l).card := by
  apply le_trans (card_le_card ?_) (card_biUnion_le (s := S) (t := trips p q j L T))
  intro x hx
  obtain ⟨_,c,test,gt⟩ := mem_filter.mp hx
  exact by_contra fun out => gt.not_ge (pointwise r big sub good deep test out)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseIncidence
