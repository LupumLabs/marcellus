import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchPool

/-! # The pivotal and long-travel precisions are separate

A pivot tested at P is followed on its actual singleton line.
At weakness precision L the scale cost is 48 times 2^(P-L).
Use L=P+n+6 to recover an exponentially small bound on the
whole pool with a single polynomial fee across the star.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchFine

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
open JointBatchClass JointBatchSparse JointBridgeEnd
open JointBatchScale (mass)
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a : ↥(senders j)}

def fee (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (P L : ℕ) :=
  bad p q j T P ∪ (senders j).biUnion fun l =>
    JointDoseLong.travelers p q (merge q l j) L T

theorem ratio {P : ℕ} (r : Ready p q) (big : Hub q j) (tx : x ∈ T) (le : P ≤ L)
    (away : x ∉ fee p q j T P L) (ok : Claim p q (merge q a.val j) j P x)
    (piv : Pivotal p q j k P x V a) :
    (∃ z, Through p q a.val j x z) ∧ ¬Strong p q (merge q a.val j) L x ∧
      mass p q j x V < 48*(tol L/tol P)*(gap p x*slope p q x) := by
  have out : x ∉ bad p q j T P := fun hx => away (mem_union_left _ hx)
  obtain ⟨eq,_,path⟩ := JointBatchSolo.travel r big tx out ok
  have small : ¬Strong p q (merge q a.val j) L x := fun strong =>
    away (mem_union_right _ (mem_biUnion.mpr ⟨a.val,a.property,
      JointBatchSolo.counted r big tx out ok le strong⟩))
  refine ⟨path,small,?_⟩
  have lo := lt_of_not_ge (fun hi => small (JointDoseStrong.of_field hi))
  have hi := (JointBatchScale.pivot r eq.1 piv).trans
    (mul_lt_mul_of_pos_left lo (by norm_num))
  apply lt_of_mul_lt_mul_left _ (pos P).le
  refine hi.trans_eq ?_
  have := pos P
  field_simp

theorem common :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n},
      Ready p q → Hub q j → ∀ T,
      (fee p q j T (JointBatchPay.depth n) (JointBatchPay.depth n+n+6)).card ≤ K*n^54 := by
  obtain ⟨K,bound⟩ := JointBatchSparse.cost
  refine ⟨13^3*K,?_⟩
  intro n _ p q j r big T
  have size : JointBatchPay.depth n+n+7 ≤ 13*n^17 := by
    have := Nat.le_self_pow (by decide : 17 ≠ 0) n
    have := NeZero.pos n
    unfold JointBatchPay.depth
    omega
  exact (bound r big T (JointBatchPay.depth n) n).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 3)).trans_eq (by ring))

theorem pivot (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Probe p q j T F m i x y k w ∅)
    (g : Probe p q j T F m u x z k v ∅)
    (opp : minor p q (merge q i j) k x * minor p q (merge q u j) k x < 0)
    (ha : a ∈ V) (low : JointBatchRoster.cost p q i u j k x w v a ≤ 6/25)
    (piv : Pivotal p q j k (m+n+2) x V a)
    (away : x ∉ fee p q j T (m+n+2) (m+n+2+n+6)) :
    (∃ z, Through p q a.val j x z) ∧ ¬Strong p q (merge q a.val j) (m+n+2+n+6) x ∧
      mass p q j x V < tol n*(gap p x*slope p q x) := by
  have ok := JointBatchSolo.singleton r big sub good h g opp ha low piv
  have tx := (good.start (mem_filter.mp h.anchor).1).1
  have e := ratio r big tx (by omega) away ok piv
  exact ⟨e.1,e.2.1,JointBatchSparse.weak r big tx away ok piv⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchFine
