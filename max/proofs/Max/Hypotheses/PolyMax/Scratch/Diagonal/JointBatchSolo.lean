import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchRoster

/-! # A pivot is itself a physical through donor

At the batch precision test the inexpensive pivot as a singleton.
The two-anchor test covers whichever sign occurs. There is no
averaging step and no change to the original array in this test.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSolo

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
open JointDoseLong JointDoseStrong JointBridgeEnd
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m L H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i u j : Fin n}
  {x y z : Space} {w v : Point} {T : Finset Space} {F : Finset (Edge n)}
  {k : Axis} {B V W : Finset ↥(senders j)} {a : ↥(senders j)}

theorem singleton (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Probe p q j T F m i x y k w ∅)
    (g : Probe p q j T F m u x z k v ∅)
    (opp : minor p q (merge q i j) k x * minor p q (merge q u j) k x < 0)
    (mem : a ∈ V) (small : JointBatchRoster.cost p q i u j k x w v a ≤ 6/25)
    (piv : Pivotal p q j k (m+n+2) x V a) :
    Claim p q (merge q a.val j) j (m+n+2) x := by
  have hi : margin p q j (m+n+2) x {a} < |JointBatchResponse.value p q j k x {a}| := by
    rw [JointBatchResponse.value,sum_singleton]
    have le := JointBatchResponse.mono p q (m+n+2) x (singleton_subset_iff.mpr mem)
    have nn := JointBatchResponse.nonneg p q j (m+n+2) x V
    unfold Pivotal at piv
    linarith only [le,nn,piv]
  have cost : ∑ l ∈ ({a} : Finset ↥(senders j)), JointBatchRoster.cost p q i u j k x w v l ≤
      99/100 := by rw [sum_singleton]; exact small.trans (by norm_num)
  have ok := JointBatchRoster.choose r big sub good h g opp hi cost
  simpa only [send,sum_singleton,delta,add_sub_cancel] using ok

theorem travel (r : Ready p q) (big : Hub q j) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (ok : Claim p q (merge q a.val j) j m x) :
    Equilibrium p q x ∧ (∃ k, Visible p q (merge q a.val j) k m x) ∧
      ∃ z, Through p q a.val j x z := by
  obtain ⟨i,di,y,pair,k,vi,sig,w,hw,high⟩ := ok
  have dl : Directed q a.val j := ⟨(mem_erase.mp a.property).1,big _⟩
  have eq := (ends r di pair).1
  have same : JointBridgeSection.Agree p q i a.val j x k m :=
    agrees r (JointOrderPhysical.live r dl) eq.1 vi sig
  have e := JointDoseSign.magnitude r di dl pair tx out same hw
  change orient p q i j k x * projected p q (merge q a.val j-q) k w.2 =
    capacity p q a.val j k w.2 at e
  rw [e] at high
  obtain ⟨z,_,_,path,_⟩ := (JointDoseMargin.over r di dl pair tx out same ⟨w,hw,high.le⟩).2
  exact ⟨eq,⟨k,same.2.1⟩,z,path⟩

theorem counted (r : Ready p q) (big : Hub q j) (tx : x ∈ T) (out : x ∉ bad p q j T m)
    (ok : Claim p q (merge q a.val j) j m x) (le : m ≤ L)
    (strong : Strong p q (merge q a.val j) L x) :
    x ∈ travelers p q (merge q a.val j) L T := by
  obtain ⟨eq,⟨k,vi⟩,_,path⟩ := travel r big tx out ok
  have dl : Directed q a.val j := ⟨(mem_erase.mp a.property).1,big _⟩
  have vis : Visible p q (merge q a.val j) k L x :=
    (mul_le_mul_of_nonneg_right (JointOrderPivot.mono le)
      (pow_nonneg (JointMixedLinear.slope_nonneg ..) _)).trans vi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨tx,k,eq,vis,strong⟩,
    (JointDoseThrough.both r dl path).1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSolo
