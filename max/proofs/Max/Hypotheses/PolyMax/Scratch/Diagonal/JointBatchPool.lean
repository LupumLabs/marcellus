import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSparse

/-! # All but a few donor columns must be weak on the voting rows

On two-anchor rows the estimate includes every member of the
tested pool, including individually invisible donors. With just
one anchor we first exclude at most two costly senders.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchPool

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
open JointBatchNine (rest pivots)
open JointBatchRoster
open JointBatchChoose JointBatchAnchor JointBatchSample
open JointMixedLinear Resolution.SplitScale JointDoseStrong
open JointBatchClass JointBatchSparse
open JointBatchScale (mass)
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a : ↥(senders j)}

omit [NeZero n] in
theorem trim {α : Type*} {S : Finset α} {c : α → ℝ} (nn : ∀ l ∈ S, 0 ≤ c l)
    (low : ∑ l ∈ S, c l ≤ 2) :
    S.card ≤ (S.filter fun l => c l ≤ 99/100).card + 2 := by
  let R := S.filter fun l => ¬ c l ≤ 99/100
  have le : (R.card : ℝ)*(99/100) ≤ 2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum (s := R) (g := c) (fun l hl =>
      (lt_of_not_ge (mem_filter.mp hl).2).le)).trans
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun l hl _ => nn l hl)).trans low
  have lt : (R.card : ℝ) < 3 := by linarith only [le]
  have h : R.card < 3 := by exact_mod_cast lt
  have e : (S.filter fun l => c l ≤ 99/100).card + R.card = S.card :=
    card_filter_add_card_filter_not _
  omega

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (away : x ∉ exception p q j T (m+n+2) L)
include r big sub good away

theorem single (h : Probe p q j T F m i x y k w V)
    (low : ∑ l ∈ V, toll p q i j k x w.2 l ≤ 2) :
    ∃ W ⊆ V, V.card ≤ W.card+2 ∧ mass p q j x W < tol L * (gap p x * slope p q x) := by
  obtain ⟨di,pair⟩ := real r big sub h
  have tx := (good.start (mem_filter.mp h.anchor).1).1
  have off := (ends r di pair).1.1
  let W := V.filter fun l => toll p q i j k x w.2 l ≤ 99/100
  refine ⟨W,filter_subset ..,trim (fun _ _ => nn ..) low,?_⟩
  rcases W.eq_empty_or_nonempty with empty|ne
  · have sp := slope_pos ⟨i,r.prepared.active i⟩ off
    rw [JointBatchScale.mass,empty,sum_empty]
    exact mul_pos (pos _) (mul_pos (gap_pos off) sp)
  obtain ⟨a,ha,maximal⟩ := exists_max_image W (fun l => magnitude p (delta q j l) x) ne
  obtain ⟨mem,small⟩ := mem_filter.mp ha
  have one : ∀ l ∈ ({a} : Finset ↥(senders j)), JointBridgeSection.Agree p q i l.val j x k m :=
    fun l hl => (mem_singleton.mp hl).symm ▸ h.agrees a mem
  have sig := JointBatchUnanimous.signal r big off (singleton_nonempty a) one
  have ok := claim r big sub good h sig (by rw [sum_singleton]; exact small)
  simp only [send,sum_singleton,delta,add_sub_cancel] at ok
  exact JointBatchSparse.weak r big tx away ok
    (JointBatchResponse.pivot r big off (h.agrees a mem).2.1 maximal)

theorem twin (h : Probe p q j T F m i x y k w ∅) (g : Probe p q j T F m u x z k v ∅)
    (opp : minor p q (merge q i j) k x * minor p q (merge q u j) k x < 0)
    (ha : a ∈ V) (small : JointBatchRoster.cost p q i u j k x w v a ≤ 6/25)
    (piv : Pivotal p q j k (m+n+2) x V a) :
    mass p q j x V < tol L * (gap p x * slope p q x) :=
  JointBatchSparse.weak r big (good.start (mem_filter.mp h.anchor).1).1 away
    (JointBatchSolo.singleton r big sub good h g opp ha small piv) piv

theorem weak (hx : x ∈ rows p q j T F m H) :
    ∃ W : Finset ↥(senders j), n ≤ W.card+(H+2) ∧
      mass p q j x W < tol L * (gap p x * slope p q x) := by
  rcases (mem_filter.mp hx).2 with ⟨i,y,k,w,V,h,many,low⟩|
    ⟨i,u,y,z,k,w,v,h,g,opp,V,many,_,a,ha,small,piv⟩
  · obtain ⟨W,_,le,cost⟩ := single r big sub good away h low
    exact ⟨W,by omega,cost⟩
  exact ⟨V,by omega,twin r big sub good away h g opp ha small piv⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchPool
