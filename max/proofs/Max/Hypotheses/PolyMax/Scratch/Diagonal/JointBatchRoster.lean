import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchAnchor

/-! # Votes from one or two actual probes on the same axis

A single probe uses a nearly full agreeing roster. When two
opposite anchors exist, the separate prices cover the shared
pool without requiring all its members to point the same way.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRoster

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
open JointBatchChoose JointBatchAnchor JointBatchSample
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a : ↥(senders j)}

omit [NeZero n] in
theorem card (j : Fin n) : Fintype.card ↥(senders j) ≤ n := by
  rw [Fintype.card_coe,JointMixedStar.count]
  omega

def cost (p : Fin n → Space) (q : Fin n → ℝ) (i u j : Fin n) (k : Axis)
    (x : Space) (w v : Point) (l : ↥(senders j)) :=
  max (toll p q i j k x w.2 l) (toll p q u j k x v.2 l)

theorem positive (p : Fin n → Space) (q : Fin n → ℝ) (i u j : Fin n) (k : Axis)
    (x : Space) (w v : Point) (l : ↥(senders j)) : 0 ≤ cost p q i u j k x w v l :=
  (nn ..).trans (le_max_left ..)

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F)

include r big sub good

theorem single (h : Probe p q j T F m i x y k w V) (large : 9*H+24 ≤ n)
    (most : n ≤ V.card+H) (low : ∑ l ∈ V, toll p q i j k x w.2 l ≤ 2) :
    Frequent p q j (m+n+2) H x := by
  obtain ⟨di,pair⟩ := real r big sub h
  apply JointBatchOdds.many (card j) large most (fun _ _ => nn ..) low
  intro b hb
  obtain ⟨inV,price⟩ := mem_filter.mp hb
  obtain ⟨inc,eq⟩ := mem_powersetCard.mp inV
  have ne : b.Nonempty := card_pos.mp (by rw [eq]; unfold JointBatchOdds.count; omega)
  exact claim r big sub good h (JointBatchUnanimous.signal r big (ends r di pair).1.1 ne
    (fun l hl => h.agrees l (inc hl))) (price.le.trans (by norm_num))

theorem screened (h : Probe p q j T F m i x y k w V) (large : 9*H+24 ≤ n)
    (most : n ≤ V.card+H) (skip : ∀ l ∈ V, l.val ≠ i) (sc : Screen p q i j k x w.2 1) :
    Frequent p q j (m+n+2) H x :=
  single r big sub good h large most (JointBatchAnchor.double r big sub good h skip sc)

variable (h : Probe p q j T F m i x y k w ∅) (g : Probe p q j T F m u x z k v ∅)
    (opp : minor p q (merge q i j) k x * minor p q (merge q u j) k x < 0)

include h g

theorem combined (a : ∀ l ∈ V, l.val ≠ i) (b : ∀ l ∈ V, l.val ≠ u)
    (sc : exposure p q i j k x w.2 ≤ capacity p q i j k w.2)
    (sd : exposure p q u j k x v.2 ≤ capacity p q u j k v.2) :
    ∑ l ∈ V, cost p q i u j k x w v l ≤ 2 := by
  have le := JointBatchAnchor.loose r big sub good h a sc
  have re := JointBatchAnchor.loose r big sub good g b sd
  apply (sum_le_sum (s := V) (fun l _ => max_le
    (le_add_of_nonneg_right (nn p q u j k x v.2 l))
    (le_add_of_nonneg_left (nn p q i j k x w.2 l)))).trans
  rw [sum_add_distrib]
  linarith only [le,re]

include opp

theorem choose (hi : margin p q j (m+n+2) x B < |JointBatchResponse.value p q j k x B|)
    (low : ∑ l ∈ B, cost p q i u j k x w v l ≤ 99/100) :
    Claim p q (send q j B) j (m+n+2) x := by
  obtain ⟨di,pair⟩ := real r big sub h
  have off := (ends r di pair).1.1
  have pos := (JointBatchResponse.nonneg ..).trans_lt hi
  have pick : 0 < minor p q (merge q i j) k x * JointBatchResponse.value p q j k x B ∨
      0 < minor p q (merge q u j) k x * JointBatchResponse.value p q j k x B := by
    rcases mul_neg_iff.mp opp with o|o <;> rcases (abs_pos.mp pos).lt_or_gt with e|e
    · exact Or.inr (mul_pos_of_neg_of_neg o.2 e)
    · exact Or.inl (mul_pos o.1 e)
    · exact Or.inl (mul_pos_of_neg_of_neg o.1 e)
    exact Or.inr (mul_pos o.2 e)
  rcases pick with yes|yes
  · exact claim r big sub good h (one off hi yes)
      ((sum_le_sum fun _ _ => le_max_left ..).trans low)
  exact claim r big sub good g (one off hi yes)
    ((sum_le_sum fun _ _ => le_max_right ..).trans low)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRoster
