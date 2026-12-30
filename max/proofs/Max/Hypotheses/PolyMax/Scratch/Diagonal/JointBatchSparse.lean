import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchScale
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSolo

/-! # Price every strong pivot on the original retained set

The one exception set works for all anchor choices, pools,
directions and batches. It depends only on the full array, the
receiver, the original retained starts and the two precisions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSparse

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
open JointDoseLong JointBatchScale
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a : ↥(senders j)}

def exception (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (T : Finset Space)
    (m L : ℕ) :=
  bad p q j T m ∪ (senders j).biUnion fun l =>
    travelers p q (merge q l j) (m+L+6) T

theorem cost :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n},
      Ready p q → Hub q j → ∀ (T : Finset Space) (m L : ℕ),
      (exception p q j T m L).card ≤ K*n^3*(m+L+7)^3 := by
  obtain ⟨A,first⟩ := JointOrderStar.cost
  obtain ⟨B,second⟩ := JointDoseLong.count
  refine ⟨A+B,?_⟩
  intro n _ p q j r big T m L
  have one (l) (hl : l ∈ senders j) :
      (travelers p q (merge q l j) (m+L+6) T).card ≤ B*n*(m+L+7)^3 :=
    second ⟨j,r.prepared.active j⟩ (JointOrderPhysical.live r
      (show Directed q l j from ⟨(mem_erase.mp hl).1,big _⟩)) _ _
  have num : (senders j).card ≤ n^2 := by
    rw [JointMixedStar.count]
    exact (Nat.sub_le n _).trans (Nat.le_self_pow (by decide) _)
  refine (card_union_le ..).trans ((Nat.add_le_add (first r big T m)
    (card_biUnion_le_card_mul _ _ _ one)).trans ?_)
  rw [add_mul,add_mul]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  exact (Nat.mul_le_mul_right _ num).trans_eq (by ring)

theorem weak (r : Ready p q) (big : Hub q j) (tx : x ∈ T)
    (away : x ∉ exception p q j T m L) (claim : Claim p q (merge q a.val j) j m x)
    (piv : Pivotal p q j k m x V a) :
    mass p q j x V < tol L * (gap p x * slope p q x) := by
  have out := fun hx => away (mem_union_left _ hx)
  have off := (JointBatchSolo.travel r big tx out claim).1.1
  by_contra! high
  have strong := JointBatchScale.carry r off piv high
  exact away (mem_union_right _ (mem_biUnion.mpr ⟨a.val,a.property,
    JointBatchSolo.counted r big tx out claim (by omega) strong⟩))

theorem polynomial :
    ∃ K : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n},
      Ready p q → Hub q j → ∀ T,
        (exception p q j T (JointBatchPay.depth n) (2*n^17)).card ≤ K*n^54 := by
  obtain ⟨K,h⟩ := cost
  refine ⟨14^3*K,?_⟩
  intro n _ p q j r big T
  have size : JointBatchPay.depth n+2*n^17+7 ≤ 14*n^17 := by
    have le : n ≤ n^17 := Nat.le_self_pow (by decide) _
    have pos := NeZero.pos n
    unfold JointBatchPay.depth
    omega
  exact (h r big _ _ _).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 3)).trans_eq (by ring))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSparse
