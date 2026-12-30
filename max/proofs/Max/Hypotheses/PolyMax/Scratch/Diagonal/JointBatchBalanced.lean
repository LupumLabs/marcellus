import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRoster

/-! # A vote even when the rosters are balanced

Pay the larger price at the two real probes. Removing prices
above 6/25 costs at most eight senders. Reserving one pivot
costs one more. No individual direction is chosen in advance.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchBalanced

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

omit [NeZero n] in
theorem trim {α : Type*} {S : Finset α} {c : α → ℝ} (nn : ∀ l ∈ S, 0 ≤ c l)
    (low : ∑ l ∈ S, c l ≤ 2) :
    S.card ≤ (S.filter fun l => c l ≤ 6/25).card + 8 := by
  let R := S.filter fun l => ¬ c l ≤ 6/25
  have le : (R.card : ℝ)*(6/25) ≤ 2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum (s := R) (g := c) (fun l hl =>
      (lt_of_not_ge (mem_filter.mp hl).2).le)).trans
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun l hl _ => nn l hl)).trans low
  have lt : (R.card : ℝ) < 9 := by linarith only [le]
  have h : R.card < 9 := by exact_mod_cast lt
  have e : (S.filter fun l => c l ≤ 6/25).card + R.card = S.card :=
    card_filter_add_card_filter_not _
  omega

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Probe p q j T F m i x y k w ∅)
    (g : Probe p q j T F m u x z k v ∅)
    (opp : minor p q (merge q i j) k x * minor p q (merge q u j) k x < 0)

include r big sub good h g opp

theorem toggle (large : 9*H+24 ≤ n) (most : n ≤ V.card-1+H)
    (low : ∑ l ∈ V, JointBatchRoster.cost p q i u j k x w v l ≤ 2)
    (ha : a ∈ V) (small : JointBatchRoster.cost p q i u j k x w v a ≤ 6/25)
    (pivot : Pivotal p q j k (m+n+2) x V a) :
    Frequent p q j (m+n+2) H x := by
  let c := JointBatchRoster.cost p q i u j k x w v
  have nn (l) : 0 ≤ c l := JointBatchRoster.positive ..
  have price : ∑ l ∈ V.erase a, c l ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun l _ _ => nn l)).trans low
  have high : n ≤ (V.erase a).card+H := by rwa [card_erase_of_mem ha]
  apply JointBatchOdds.toggle (JointBatchRoster.card j) large high
    (fun l _ => nn l) price (notMem_erase a V)
  intro b hb
  obtain ⟨mem,lt⟩ := mem_filter.mp hb
  obtain ⟨inc,_⟩ := mem_powersetCard.mp mem
  have skip : a ∉ b := fun h => notMem_erase a V (inc h)
  rcases JointBatchResponse.either (inc.trans (erase_subset _ _)) ha skip pivot with hit|hit
  · exact Or.inl (JointBatchRoster.choose r big sub good h g opp hit
      (lt.le.trans (by norm_num)))
  apply Or.inr
  apply JointBatchRoster.choose r big sub good h g opp hit
  rw [sum_insert skip]
  exact (add_le_add small lt.le).trans (by norm_num)

theorem frequent (large : 9*(H+9)+24 ≤ n) (most : n ≤ V.card+H)
    (low : ∑ l ∈ V, JointBatchRoster.cost p q i u j k x w v l ≤ 2)
    (all : ∀ l ∈ V, Visible p q (merge q l.val j) k m x) :
    Frequent p q j (m+n+2) (H+9) x := by
  let c := JointBatchRoster.cost p q i u j k x w v
  let S := V.filter fun l => c l ≤ 6/25
  have nn (l) : 0 ≤ c l := JointBatchRoster.positive ..
  have lost : V.card ≤ S.card+8 := trim (fun l _ => nn l) low
  have many : n ≤ S.card-1+(H+9) := by omega
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,maximal⟩ := exists_max_image S (fun l => magnitude p (delta q j l) x) ne
  have bound : ∑ l ∈ S, c l ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun l _ _ => nn l)).trans low
  obtain ⟨di,pair⟩ := real r big sub h
  exact toggle r big sub good h g opp large many bound ha (mem_filter.mp ha).2
    (pivot r big (ends r di pair).1.1 (all a (mem_filter.mp ha).1) maximal)

theorem screens (large : 9*(H+9)+24 ≤ n) (most : n ≤ V.card+H)
    (a : ∀ l ∈ V, l.val ≠ i) (b : ∀ l ∈ V, l.val ≠ u)
    (sc : exposure p q i j k x w.2 ≤ capacity p q i j k w.2)
    (sd : exposure p q u j k x v.2 ≤ capacity p q u j k v.2)
    (all : ∀ l ∈ V, Visible p q (merge q l.val j) k m x) :
    Frequent p q j (m+n+2) (H+9) x :=
  frequent r big sub good h g opp large most (combined r big sub good h g a b sc sd) all

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchBalanced
